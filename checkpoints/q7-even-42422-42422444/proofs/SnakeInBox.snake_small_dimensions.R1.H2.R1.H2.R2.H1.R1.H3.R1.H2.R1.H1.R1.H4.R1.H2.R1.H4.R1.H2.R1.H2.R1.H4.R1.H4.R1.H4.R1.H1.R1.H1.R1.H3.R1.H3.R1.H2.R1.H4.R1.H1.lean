import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit123555
namespace Cert123555
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert123555
namespace Q7.Orbit123555
open Cert123555
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27960 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053928081825431563) (lf 8191210140623480274976) (lf 90117)) (node (lf 11476983971) (lf 8412616101106624823320) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 8633913996089433210934) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 206716307161176) (lf 5682272789415183171592) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 95118293082253) (lf 100061598367755) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 819740900128636956) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 102260353368122) (lf 13893198023) (lf 13893198023)) (node (lf 3293463) (lf 909804095509004300) (lf 3293463) (lf 3293463))) (node (node (lf 30238650343447) (lf 9328869452) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 9150638988642703196188) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843297) (lf 9150620994035402981440) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 765694402843820052) (lf 3227975) (lf 3227975))) (node (node (lf 103364630364300) (lf 1080992560946429963) (lf 103364630364300) (lf 103364630364300)) (node (lf 105016045559979) (lf 9150593961442522431532) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630361895557480490) (lf 1117024657037197388) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 100064618266635) (lf 7305631311597431685142) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 89069703970948) (lf 94563100622859) (lf 6494019617145101828134) (lf 89069703970948)) (node (lf 12148121765) (lf 1053925882802651160) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 8486403093894271664182) (lf 56630687948871) (lf 56630687948871)) (node (lf 17181687998) (lf 6493974564656153624584) (lf 17181687998) (lf 17181687998))) (node (node (lf 1187979) (lf 864793392365174842) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 864776896133988380) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298454544) (lf 1116994970223067194) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3309861) (lf 6272586616372495335436) (lf 3309861) (lf 3309861))) (node (node (lf 18143619768341) (lf 136348770959436) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347856932) (lf 8633895976193365557292) (lf 169328347856932) (lf 169328347856932)) (node (lf 1153045214564843680) (lf 1117002666804428872) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277151) (lf 909811792090447892) (lf 3277151) (lf 3277151))) (node (node (lf 14966595743) (lf 6715389545532692463640) (lf 14966595743) (lf 14966595743)) (node (lf 12685058221) (lf 8412553066105004310580) (lf 12685058221) (lf 12685058221)) (node (lf 1080994218402152620) (lf 1080990361923141718) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 837753097467133963) (lf 7674638250666331865110) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 319495) (lf 819754097556504628) (lf 909820589123387434) (lf 319495)) (node (lf 10847144912193109417990) (lf 8855464059666025971736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101460473106039095304) (lf 1080963973643943990) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 3293443) (lf 7010555456314998652936) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 105558217064459) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 85767678951452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856315822102) (lf 8633977051981774651456) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3522861) (lf 720652912099065868) (lf 3522861) (lf 3522861))) (node (node (lf 828750302635278472) (lf 126450683035659) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015777091751) (lf 9150449846254446313516) (lf 105015777091751) (lf 105015777091751)) (node (lf 15906676901) (lf 8634112164368642523208) (lf 15906676901) (lf 15906676901)) (node (lf 3359083) (lf 765703198936973332) (lf 3359083) (lf 3359083))) (node (node (lf 87046200935750735069642768) (lf 810731501850624024) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953575607) (lf 8486403092794760036404) (lf 12953575607) (lf 12953575607)) (node (lf 16040943823) (lf 1080992560946430042) (lf 16040943823) (lf 16040943823)) (node (lf 1026904284635267083) (lf 6125039693076896153626) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 7379382255801213173892) (lf 1026919680415924276) (lf 7674737351848366751806) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 8855211860285916020764) (lf 12416491657) (lf 12416491657)) (node (lf 5167996941) (lf 9150639002936354357302) (lf 5167996941) (lf 5167996941)) (node (lf 3293453) (lf 7674755336560062316552) (lf 3293453) (lf 3293453))) (node (node (lf 14027071633) (lf 109960223211592) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 1035913683048022044) (lf 11745452199) (lf 11745452199)) (node (lf 52232909840411) (lf 1116998268757917760) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391803) (lf 891813890684928012) (lf 3391803) (lf 3391803))) (node (node (lf 18143888236565) (lf 1080987063388209163) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297241) (lf 1116987273641558060) (lf 136901614297241) (lf 136901614297241)) (node (lf 2040039) (lf 131948912263244) (lf 2040039) (lf 2040039)) (node (lf 3424627) (lf 104459510726676) (lf 3424627) (lf 3424627))) (node (node (lf 123705863905425) (lf 8412553050711841521688) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421857) (lf 1008905279020679220) (lf 106115691421857) (lf 106115691421857)) (node (lf 132507057660081) (lf 6493884492663606050824) (lf 132507057660081) (lf 132507057660081)) (node (lf 837755301926486044) (lf 7674755346455666966554) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 155659) (lf 1116978478823964700) (lf 6272640672762163413028) (lf 155659)) (node (lf 55528894275619) (lf 83568655695896) (lf 55528894275619) (lf 55528894275619)) (node (lf 1450212961049690179) (lf 864791189785149494) (lf 1450212961049690179) (lf 1450212961049690179)) (node (lf 17249018041) (lf 6493929528659879837704) (lf 17249018041) (lf 17249018041))) (node (node (lf 774698310208405636) (lf 1026920779659116598) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167038635) (lf 8633895967397272535068) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 1035930175722324026) (lf 16040714439) (lf 16040714439)) (node (lf 3162395) (lf 1071933684510261260) (lf 3162395) (lf 3162395))) (node (node (lf 47832447049751) (lf 125353386082380) (lf 47832447049751) (lf 47832447049751)) (node (lf 132504104607917) (lf 810742496698466348) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288977) (lf 1008916274136842312) (lf 6510288977) (lf 6510288977)) (node (lf 3457353) (lf 891795194289242132) (lf 3457353) (lf 3457353))) (node (node (lf 2214846487) (lf 1117024658043895920) (lf 2214846487) (lf 2214846487)) (node (lf 104466222637226) (lf 8634112148975479734316) (lf 104466222637226) (lf 104466222637226)) (node (lf 131407411765419) (lf 128649974726742) (lf 131407411765419) (lf 131407411765419)) (node (lf 136348770959367) (lf 8781370837496880168982) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 2483101701) (lf 94564040146955) (lf 101166210547750) (lf 2483101701)) (node (lf 15369412773) (lf 1026904284635807768) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177416278150) (lf 100061330112566) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105585) (lf 6272631650169745866760) (lf 2105585) (lf 2105585))) (node (node (lf 1695889) (lf 102260621656075) (lf 1695889) (lf 1695889)) (node (lf 1351104630041640972) (lf 8486367050803601473564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353681) (lf 8634103149472806371386) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260711) (lf 7305604284502109274124) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233367) (lf 123154362794070) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366442524836) (lf 837764094731173932) (lf 103366442524836) (lf 103366442524836)) (node (lf 6778806339) (lf 1053952271081750600) (lf 6778806339) (lf 6778806339)) (node (lf 3514795) (lf 747685501624123412) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 774702704831594520) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 7379562419573154644020) (lf 1564735) (lf 1564735)) (node (lf 62129856929839) (lf 1026943867054456922) (lf 62129856929839) (lf 62129856929839)) (node (lf 900803497418096664) (lf 936849887629803542) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1368199) (lf 864790088797028363) (lf 7305766433879904206896) (lf 1368199)) (node (lf 12282355879) (lf 9150638986443679940632) (lf 12282355879) (lf 12282355879)) (node (lf 1712329) (lf 1053942375477100598) (lf 1712329) (lf 1712329)) (node (lf 3514795) (lf 891813890416492552) (lf 3514795) (lf 3514795))) (node (node (lf 3288473609) (lf 1026926277217255488) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 1035913683047907356) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 105559156686912) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260721) (lf 7305658327697637818380) (lf 3260721) (lf 3260721))) (node (node (lf 828750302635278472) (lf 131948912263179) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855785096552431766) (lf 8265042159511796252716) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 13208400242012121219142) (lf 9150639012831959007304) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539307) (lf 792726996127137812) (lf 3539307) (lf 3539307))) (node (node (lf 106113677910173) (lf 8855247886883911794712) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 98962086920244) (lf 12819325103) (lf 12819325103)) (node (lf 8855513644349823500462) (lf 8855473106447699329120) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 1053925885017407512) (lf 7010483408616565243930) (lf 1053925885017407512) (lf 1053925885017407512)))) (node (node (node (lf 352267) (lf 1116991672695062580) (lf 999903577189843006) (lf 352267)) (node (lf 1515697) (lf 7379508363183486566428) (lf 1515697) (lf 1515697)) (node (lf 6376005711) (lf 864793388808405050) (lf 6376005711) (lf 6376005711)) (node (lf 3244303) (lf 999873890375893000) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 1026930672914726919) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 8412724189696705167388) (lf 16040452263) (lf 16040452263)) (node (lf 745501) (lf 1053947873035239488) (lf 745501) (lf 745501)) (node (lf 3244351) (lf 7453340366678639755276) (lf 3244351) (lf 3244351))) (node (node (lf 1946378261) (lf 1053967666190827620) (lf 1946378261) (lf 1946378261)) (node (lf 16711622837) (lf 1035922479141011500) (lf 16711622837) (lf 16711622837)) (node (lf 2040037) (lf 1053965465221333068) (lf 2040037) (lf 2040037)) (node (lf 3375481) (lf 111056580591636) (lf 3375481) (lf 3375481))) (node (node (lf 8264866511433774596240) (lf 864774697110732824) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691323553) (lf 1080962874132348980) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445818464107209818288) (lf 675614712372822024) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 85767007469579) (lf 7305676353091263610912) (lf 85767007469579) (lf 85767007469579))))) (node (node (node (node (lf 548883) (lf 819749693805658123) (lf 7010555471708161441828) (lf 548883)) (node (lf 10773132750418740527108) (lf 1035911484024651800) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15302459524) (lf 8633941017687197483062) (lf 15302459524) (lf 15302459524)) (node (lf 1941693) (lf 7674521149379438624776) (lf 1941693) (lf 1941693))) (node (node (lf 253969) (lf 1035927978913873974) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 837755298638151708) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843434569) (lf 1026922976333447226) (lf 62127843434569) (lf 62127843434569)) (node (lf 3440925) (lf 6272568601973985820684) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279781031942) (lf 126450682920971) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607889) (lf 8855247897879028072492) (lf 132504104607889) (lf 132504104607889)) (node (lf 12986944728738332016672) (lf 1080973869248512072) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3342673) (lf 1071939182068416532) (lf 3342673) (lf 3342673))) (node (node (lf 4228112411) (lf 7084252369413516525592) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 819754093999734836) (lf 104466155389082) (lf 104466155389082)) (node (lf 129758144315562) (lf 1035951066443415638) (lf 129758144315562) (lf 129758144315562)) (node (lf 774702701744422923) (lf 738672808166719510) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 9463472261) (lf 1026915282100977708) (lf 999890383050309670) (lf 9463472261)) (node (lf 125905692565637) (lf 1116976278525394968) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1035927976699068470) (lf 1646665) (lf 1646665)) (node (lf 17249018081) (lf 738665111585325064) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302663) (lf 1035930177937129530) (lf 1302663) (lf 1302663)) (node (lf 103915460059277) (lf 900805692481929244) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069898670224) (lf 8855473085556978401338) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3195179) (lf 6051252709085342334988) (lf 3195179) (lf 3195179))) (node (node (lf 48929945329673) (lf 136348502523990) (lf 48929945329673) (lf 48929945329673)) (node (lf 103366442524836) (lf 7379562415175108132908) (lf 103366442524836) (lf 103366442524836)) (node (lf 106993846205060452603936802) (lf 8486511190180933402696) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391845) (lf 855771894291628052) (lf 3391845) (lf 3391845))) (node (node (lf 35736342749209) (lf 8633850929201975492632) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 8412580087702768582708) (lf 35738356211743) (lf 35738356211743)) (node (lf 110620845065368920025317422) (lf 1117015860944044122) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 83571944112152) (lf 7674737329858134196246) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 40133852274697) (lf 98961147199499) (lf 999895880608448560) (lf 40133852274697)) (node (lf 11879637157) (lf 7379472334386467536924) (lf 11879637157) (lf 11879637157)) (node (lf 58829979623499) (lf 8486511180285328752694) (lf 58829979623499) (lf 58829979623499)) (node (lf 3211529) (lf 7305766411889671651336) (lf 3211529) (lf 3211529))) (node (node (lf 5436219409) (lf 1053947873035026443) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 85767947468828) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882073) (lf 1053947873035124800) (lf 66526426882073) (lf 66526426882073)) (node (lf 3424565) (lf 7305676342096147333132) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 136348770959450) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104465886920854) (lf 9150485875051465343020) (lf 104465886920854) (lf 104465886920854)) (node (lf 16040911015) (lf 126450683002956) (lf 16040911015) (lf 16040911015)) (node (lf 3375473) (lf 93464394285076) (lf 3375473) (lf 3375473))) (node (node (lf 123708011454623) (lf 819738701105381400) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084410014100092207262) (lf 1053941275965358132) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 202317723713584) (lf 8855491124144743727206) (lf 202317723713584) (lf 202317723713584)) (node (lf 1116976279800709144) (lf 6272631660065350516762) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 1400971) (lf 864791193073483830) (lf 999910174259609674) (lf 1400971)) (node (lf 1400875) (lf 8264952078723155656732) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 900822185156345914) (lf 7449731147) (lf 7449731147)) (node (lf 3195157) (lf 720652908340871180) (lf 3195157) (lf 3195157))) (node (node (lf 29139004497941) (lf 1035937874518523976) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 9150593952646429409308) (lf 62126769446959) (lf 62126769446959)) (node (lf 1567305452923486236) (lf 8634085138372831739968) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3375425) (lf 8191246158425383026700) (lf 3375425) (lf 3375425))) (node (node (lf 10477894764999764770828) (lf 1080989264223535204) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9150449853405433594008) (lf 1026915279752085548) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 2040009) (lf 1053967664244621388) (lf 2040009) (lf 2040009)) (node (lf 3473785) (lf 6051225692985136201750) (lf 3473785) (lf 3473785))) (node (node (lf 8265006124671490523280) (lf 8486367048604578218008) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557171361) (lf 8486529193584326639668) (lf 106115557171361) (lf 106115557171361)) (node (lf 203417570787378) (lf 792708304429285384) (lf 203417570787378) (lf 203417570787378)) (node (lf 85767946993675) (lf 7305703374689027883040) (lf 85767946993675) (lf 85767946993675))))) (node (node (node (node (lf 1138821) (lf 864785695783780396) (lf 7674737337554715590692) (lf 1138821)) (node (lf 15369281699) (lf 83568924213272) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 900819986804178998) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248805055) (lf 5903651732698609958920) (lf 17248805055) (lf 17248805055))) (node (node (lf 647179) (lf 1080963975456096310) (lf 647179) (lf 647179)) (node (lf 8633913991695749628042) (lf 8855274910680699322396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 1026922976333479994) (lf 62128917192777) (lf 62128917192777)) (node (lf 3277089) (lf 675616915825278988) (lf 3277089) (lf 3277089))) (node (node (lf 100065759912070) (lf 131948912148491) (lf 100065759912070) (lf 100065759912070)) (node (lf 3557187603) (lf 819749695953223724) (lf 3557187603) (lf 3557187603)) (node (lf 141302345375905) (lf 1026930672914841672) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391835) (lf 792718200033984532) (lf 3391835) (lf 3391835))) (node (node (lf 6375858207) (lf 8412417942723020161048) (lf 6375858207) (lf 6375858207)) (node (lf 12685107357) (lf 8855256909476329340980) (lf 12685107357) (lf 12685107357)) (node (lf 15906726061) (lf 1035953265466703958) (lf 15906726061) (lf 15906726061)) (node (lf 819738704125280280) (lf 6494019608349008805910) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1351813) (lf 1080958477897957420) (lf 792726998811541546) (lf 1351813)) (node (lf 30239724199971) (lf 8855446045267516456984) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852041) (lf 100061598629942) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248821441) (lf 6494019600652427411464) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695903) (lf 1080966174479351866) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 8412616103305648078876) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 900825484630753344) (lf 52232775720983) (lf 52232775720983)) (node (lf 3375405) (lf 7010483400919983849484) (lf 3375405) (lf 3375405))) (node (node (lf 10330573015638421438472) (lf 125353386082394) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 65424633159703) (lf 8412580083304722071596) (lf 65424633159703) (lf 65424633159703)) (node (lf 195719848542244) (lf 8486529204579442917448) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539301) (lf 765702099425329172) (lf 3539301) (lf 3539301))) (node (node (lf 35736342700049) (lf 7084360455804573614104) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732412989545260630046) (lf 900818887292551220) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16175194343) (lf 1117018059967332442) (lf 16175194343) (lf 16175194343)) (node (lf 83572212580376) (lf 936831191771381782) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 9740205143287027277830) (lf 98962086723595) (lf 111063023157322) (lf 9740205143287027277830)) (node (lf 1450151) (lf 8264916049926136627228) (lf 1450151) (lf 1450151)) (node (lf 128656686538890) (lf 8855464076158700388406) (lf 128656686538890) (lf 128656686538890)) (node (lf 3326217) (lf 7674737322161552801800) (lf 3326217) (lf 3326217))) (node (node (lf 14026940557) (lf 109960223096904) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1053928081825906716) (lf 11879702699) (lf 11879702699)) (node (lf 66526426767385) (lf 1008911876090413120) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408183) (lf 7010555458514021908492) (lf 3408183) (lf 3408183))) (node (node (lf 837756402579759242) (lf 1026943869671735392) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953526455) (lf 1026915279751970860) (lf 12953526455) (lf 12953526455)) (node (lf 16711999717) (lf 123151745499212) (lf 16711999717) (lf 16711999717)) (node (lf 3482023) (lf 96762929217556) (lf 3482023) (lf 3482023))) (node (node (lf 106113677893777) (lf 8855256894083166552088) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926223028256) (lf 1008905279020646452) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175194321) (lf 5682227753418909384712) (lf 16175194321) (lf 16175194321)) (node (lf 810733704162213916) (lf 7010528444612839030810) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 42334217805837) (lf 100064886882358) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 7084369465202851627036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 8412616119798322495546) (lf 14027448523) (lf 14027448523)) (node (lf 3162391) (lf 792710503452540940) (lf 3162391) (lf 3162391))) (node (node (lf 10182836929063844724740) (lf 1117002668079775816) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11215908654132681342992) (lf 9150611967044938924060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12913153249393488019486) (lf 8634103152771341254720) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522881) (lf 999876089399148556) (lf 3522881) (lf 3522881))) (node (node (lf 103914654638221) (lf 1053968765970890854) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414164371814629402) (lf 1116987273641672748) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61030076604459) (lf 1080990361923141708) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 6125039690877872898070) (lf 3219847) (lf 3219847))) (node (node (lf 6644080675) (lf 900803493458673688) (lf 6644080675) (lf 6644080675)) (node (lf 7121298999747529801888) (lf 7379535399074901999670) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7986798679) (lf 936823494652624904) (lf 7986798679) (lf 7986798679)) (node (lf 1026906483658555403) (lf 101165807894560) (lf 1026906483658555403) (lf 1026906483658555403)))))) (node (node (node (node (node (lf 155653) (lf 1053928084040663068) (lf 891800693055733792) (lf 155653)) (node (lf 93469629776035) (lf 8486403077401597247512) (lf 93469629776035) (lf 93469629776035)) (node (lf 9445602263833815416992) (lf 8855274924974350483510) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 25233924214) (lf 5903633718300100444168) (lf 25233924214) (lf 25233924214))) (node (node (lf 95118293049477) (lf 100064886997046) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 8264961085922410414108) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 102260621803578) (lf 14966972619) (lf 14966972619)) (node (lf 3326231) (lf 936825693675880460) (lf 3326231) (lf 3326231))) (node (node (lf 47830836387863) (lf 123151745384459) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460909) (lf 9150666010240467468316) (lf 12953460909) (lf 12953460909)) (node (lf 53332690018385) (lf 9150666030031676768320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260743) (lf 792716001010696212) (lf 3260743) (lf 3260743))) (node (node (lf 103364831715468) (lf 1080992562758418538) (lf 103364831715468) (lf 103364831715468)) (node (lf 105016045559963) (lf 8486529189186280128556) (lf 105016045559963) (lf 105016045559963)) (node (lf 13355938164155175485482) (lf 123151745499222) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 109960223064075) (lf 7674566193072293806102) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1089541) (lf 94567328743468) (lf 7453250308979743342630) (lf 1089541)) (node (lf 11611185285) (lf 1080947480969527320) (lf 11611185285) (lf 11611185285)) (node (lf 98530627489893313900199942) (lf 8633977046484216512566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140753462083774) (lf 828750301493461000) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1187975) (lf 900822184887795723) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 864776896402423836) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 8412724206189379584058) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162407) (lf 6493947545257412608012) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 9060434006) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856916) (lf 9150404810258172526636) (lf 169328347856916) (lf 169328347856916)) (node (lf 140752589553824) (lf 1008916274136957000) (lf 140752589553824) (lf 140752589553824)) (node (lf 3318163) (lf 936833390257324052) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 7379472332187444281368) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 8486340042399976734772) (lf 12685058205) (lf 12685058205)) (node (lf 1957999) (lf 1080992560946430038) (lf 1957999) (lf 1957999)) (node (lf 837753102903230488) (lf 792716003695263766) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 581639) (lf 837768495797583924) (lf 936842186887659562) (lf 581639)) (node (lf 88859811120685952352403462) (lf 8634112137980363456536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 1008906378532306998) (lf 14027399367) (lf 14027399367)) (node (lf 3318163) (lf 7305703361494888349704) (lf 3318163) (lf 3318163))) (node (node (lf 3288473613) (lf 105562445021248) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 85767947386908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104419557713690646) (lf 8855337980866691924032) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3178801) (lf 7010501415318493364236) (lf 3178801) (lf 3178801))) (node (node (lf 87971199107208) (lf 126453166162010) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015777091735) (lf 900814488574951468) (lf 105015777091735) (lf 105015777091735)) (node (lf 1892455) (lf 8855473093253559795784) (lf 1892455) (lf 1892455)) (node (lf 3391851) (lf 891803990382395412) (lf 3391851) (lf 3391851))) (node (node (lf 87046201075363972919820304) (lf 8264952076524132401176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575599) (lf 8855337974269622157364) (lf 12953575599) (lf 12953575599)) (node (lf 16040943791) (lf 1117021358502264922) (lf 16040943791) (lf 16040943791)) (node (lf 1026904287253135384) (lf 6272613645666841002010) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 1138699) (lf 1035926879402246196) (lf 891817185730150462) (lf 1138699)) (node (lf 1515685) (lf 9150359765465805717532) (lf 1515685) (lf 1515685)) (node (lf 1695823) (lf 9150666024534118629430) (lf 1695823) (lf 1695823)) (node (lf 3326221) (lf 909801897425715208) (lf 3326221) (lf 3326221))) (node (node (lf 14027202705) (lf 109957203165195) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1053928081825939484) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 1008911876090445888) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440955) (lf 936849886958714892) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 94564040491052) (lf 12953526453) (lf 12953526453)) (node (lf 1892553) (lf 136347495645260) (lf 1892553) (lf 1892553)) (node (lf 3473779) (lf 936857579513495572) (lf 3473779) (lf 3473779))) (node (node (lf 123708011454617) (lf 8633913979596758794264) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389105) (lf 1026919677798596660) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248952529) (lf 7305541231908302716936) (lf 17248952529) (lf 17248952529)) (node (lf 864776899690758172) (lf 7305658338692754096160) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 286731) (lf 810742494416699403) (lf 828755800930730020) (lf 286731)) (node (lf 55528894341157) (lf 83568924131352) (lf 55528894341157) (lf 55528894341157)) (node (lf 1876169) (lf 864791190053584950) (lf 1876169) (lf 1876169)) (node (lf 17181909176) (lf 828744803935240200) (lf 17181909176) (lf 17181909176))) (node (node (lf 774704907479523466) (lf 1026920777309929483) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816082649251) (lf 8855256896282189807644) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 1080966172667117626) (lf 16040845519) (lf 16040845519)) (node (lf 3195163) (lf 5682272791614206427148) (lf 3195163) (lf 3195163))) (node (node (lf 84022336846697872777953286) (lf 125351037075467) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833297) (lf 810742496966901804) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288929) (lf 1026930672914759752) (lf 6510288929) (lf 6510288929)) (node (lf 3490121) (lf 909809593067159572) (lf 3490121) (lf 3490121))) (node (node (lf 4228128799) (lf 1117024658312331376) (lf 4228128799) (lf 4228128799)) (node (lf 104466222637210) (lf 8855491092258906521644) (lf 104466222637210) (lf 104466222637210)) (node (lf 130857723322570) (lf 131948912263254) (lf 130857723322570) (lf 130857723322570)) (node (lf 702645113813434392) (lf 6272631657866327261206) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1409392645) (lf 94567328858156) (lf 7674737338654227218470) (lf 1409392645)) (node (lf 15369281669) (lf 1035911484024766488) (lf 15369281669) (lf 15369281669)) (node (lf 126457260597382) (lf 100061598548022) (lf 126457260597382) (lf 126457260597382)) (node (lf 2105569) (lf 6493992579054663139336) (lf 2105569) (lf 2105569))) (node (node (lf 1302667) (lf 102263910252602) (lf 1302667) (lf 1302667)) (node (lf 1351106279510409228) (lf 8633941003393546321948) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1080987069898670280) (lf 8855464078357723643962) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346057) (lf 125351037157387) (lf 48929945346057) (lf 48929945346057)) (node (lf 12617973941) (lf 8264979109117012951084) (lf 12617973941) (lf 12617973941)) (node (lf 6778806307) (lf 1080973869248626760) (lf 6778806307) (lf 6778806307)) (node (lf 3539297) (lf 765699900402040852) (lf 3539297) (lf 3539297))) (node (node (lf 14966579351) (lf 8264916047727113371672) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244535) (lf 864790089602433076) (lf 35738356244535) (lf 35738356244535)) (node (lf 62129856897103) (lf 1035951066443415642) (lf 62129856897103) (lf 62129856897103)) (node (lf 900803497686532120) (lf 101165136805910) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1630343) (lf 900818890580885556) (lf 7674737344151785357360) (lf 1630343)) (node (lf 15503646887) (lf 9150666008041444212760) (lf 15503646887) (lf 15503646887)) (node (lf 14027399305) (lf 1080963973643976758) (lf 14027399305) (lf 14027399305)) (node (lf 3547567) (lf 936849886690279432) (lf 3547567) (lf 3547567))) (node (node (lf 5435957257) (lf 1026926274868150283) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 1053928081825824796) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348761) (lf 1008911876090331200) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309873) (lf 6494019602851450667020) (lf 3309873) (lf 3309873))) (node (node (lf 101165808427144) (lf 131950724382810) (lf 101165808427144) (lf 101165808427144)) (node (lf 104465954168998) (lf 8412616112101741101100) (lf 104465954168998) (lf 104465954168998)) (node (lf 13208400242012121219110) (lf 6040502348) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3285391) (lf 101166478606356) (lf 3285391) (lf 3285391))) (node (node (lf 123705863954589) (lf 7379517368183718068248) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 1008905279020564532) (lf 12819325087) (lf 12819325087)) (node (lf 1974385) (lf 9150621011627589025888) (lf 1974385) (lf 1974385)) (node (lf 1080947482513244184) (lf 7305631313796454940698) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 614411) (lf 1116991672963498036) (lf 936857580050448454) (lf 614411)) (node (lf 1450121) (lf 810733699934355484) (lf 1450121) (lf 1450121)) (node (lf 7449747535) (lf 8486367067296275890234) (lf 7449747535) (lf 7449747535)) (node (lf 3260687) (lf 1071931485487562760) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 8486511165991677591580) (lf 16040583343) (lf 16040583343)) (node (lf 794701) (lf 1080969471202115648) (lf 794701) (lf 794701)) (node (lf 3277119) (lf 7453376395475658784780) (lf 3277119) (lf 3277119))) (node (node (lf 18143888187405) (lf 1053967664244621323) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 1053936877918928940) (lf 12953526425) (lf 12953526425)) (node (lf 1876169) (lf 1080987063388209228) (lf 1876169) (lf 1876169)) (node (lf 3408249) (lf 114355115524116) (lf 3408249) (lf 3408249))) (node (node (lf 8265006124671624773784) (lf 864774697379168280) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744817) (lf 1116991671688183860) (lf 141300197744817) (lf 141300197744817)) (node (lf 974947) (lf 693629111150739464) (lf 974947) (lf 974947)) (node (lf 85771235721244) (lf 7453250305681208459296) (lf 85771235721244) (lf 85771235721244))))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 792723700276658212) (lf 548899)) (node (lf 10773348923200854310916) (lf 1053925882802569240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 17181802684) (lf 675614716802023432) (lf 17181802684) (lf 17181802684))) (node (node (lf 647185) (lf 1053942377691824182) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 8264979100320919928860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750395977) (lf 1053944574500323386) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178785) (lf 6493929530858903093260) (lf 3178785) (lf 3178785))) (node (node (lf 100615985504407) (lf 128649974611979) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 9150395803058917769260) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 141302345490641) (lf 1117002666804346952) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359063) (lf 738675003700232212) (lf 3359063) (lf 3359063))) (node (node (lf 6375596059) (lf 7379400274593406222360) (lf 6375596059) (lf 6375596059)) (node (lf 12953559227) (lf 819754094268170292) (lf 12953559227) (lf 12953559227)) (node (lf 130857655943338) (lf 1053965465221333078) (lf 130857655943338) (lf 130857655943338)) (node (lf 774702708119928856) (lf 828753600967917590) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 1122437) (lf 1026915279751708683) (lf 828759099868315690) (lf 1122437)) (node (lf 125906229436549) (lf 8412724187497681911832) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852103) (lf 1053942375476985910) (lf 48933703852103) (lf 48933703852103)) (node (lf 17249018049) (lf 7305658325498614562824) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433735) (lf 1053944574500093963) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 900805693153017884) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906933904) (lf 9150666026733141884986) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3244331) (lf 6125039685380314759180) (lf 3244331) (lf 3244331))) (node (node (lf 48930482233353) (lf 123151745499147) (lf 48930482233353) (lf 48930482233353)) (node (lf 1499191) (lf 864785691555921964) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 8634085142770878251080) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 891800691847462932) (lf 3424613) (lf 3424613))) (node (node (lf 35736342732825) (lf 9150359763266782461976) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576148527) (lf 8486367063997741006900) (lf 34638576148527) (lf 34638576148527)) (node (lf 13503521126143398363182) (lf 1035953265466703962) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 83572212547608) (lf 891795195497594902) (lf 83572212547608) (lf 83572212547608)))) (node (node (node (lf 9739988966106397196292) (lf 98965375254580) (lf 936857586492899398) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 774704902915325980) (lf 12416508069) (lf 12416508069)) (node (lf 58829174300739) (lf 8855446061760190873654) (lf 58829174300739) (lf 58829174300739)) (node (lf 3227913) (lf 7674701293364533772296) (lf 3227913) (lf 3227913))) (node (node (lf 9731940489) (lf 1053947875249963072) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 1008892084881113116) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 1080969471202000960) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473717) (lf 7453250294686092181516) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 1026943867054456839) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 94563771973676) (lf 106115288719541) (lf 106115288719541)) (node (lf 131407143297191) (lf 128649974693964) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 855780690384781332) (lf 3408241) (lf 3408241))) (node (node (lf 88521223381137) (lf 8412535036313332006936) (lf 88521223381137) (lf 88521223381137)) (node (lf 1581121) (lf 1080962874132234292) (lf 1581121) (lf 1581121)) (node (lf 202317723467824) (lf 9150639029324633423974) (lf 202317723467824) (lf 202317723467824)) (node (lf 774704900767711243) (lf 6493992588950267789338) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1663115) (lf 900819990092513334) (lf 999913472794493008) (lf 1663115)) (node (lf 58827831877675) (lf 8412526031313100505116) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 900822185827434554) (lf 6375989319) (lf 6375989319)) (node (lf 3227925) (lf 738667307118788620) (lf 3227925) (lf 3227925))) (node (node (lf 29138736029701) (lf 1053952273028038728) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737416605713) (lf 8486529180390187106332) (lf 35737416605713) (lf 35737416605713)) (node (lf 1826911) (lf 8855446067257749012544) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 7674755338759085572108) (lf 3408193) (lf 3408193))) (node (node (lf 88521223397517) (lf 1117018060974129252) (lf 88521223397517) (lf 88521223397517)) (node (lf 1531963) (lf 1035922479141044268) (lf 1531963) (lf 1531963)) (node (lf 1117024664420122824) (lf 1080989262411497548) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3506553) (lf 6272586621870053474326) (lf 3506553) (lf 3506553))) (node (node (lf 1335331) (lf 8633941001194523066392) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 8855464075059188760628) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121147495) (lf 101164196724744) (lf 8121147495) (lf 8121147495)) (node (lf 85771235835932) (lf 792721501253402656) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 1335429) (lf 900814492534374444) (lf 891802892078989348) (lf 1335429)) (node (lf 99517413499043) (lf 1008889885857857560) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630151028807) (lf 900819987072614454) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040845503) (lf 7305604282303086018568) (lf 16040845503) (lf 16040845503))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 1035930175722438714) (lf 62127843385361) (lf 62127843385361)) (node (lf 3195173) (lf 5903651734897633214476) (lf 3195173) (lf 3195173))) (node (node (lf 819742003801809030) (lf 131950724382796) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3959873587) (lf 819749696221659180) (lf 3959873587) (lf 3959873587)) (node (lf 140752589668560) (lf 1035937872303800392) (lf 140752589668560) (lf 140752589668560)) (node (lf 3490139) (lf 101165404733460) (lf 3490139) (lf 3490139))) (node (node (lf 10805829787) (lf 8486204919017992585240) (lf 10805829787) (lf 10805829787)) (node (lf 12953559221) (lf 7379535397975390371892) (lf 12953559221) (lf 12953559221)) (node (lf 16175177957) (lf 1053967664244621398) (lf 16175177957) (lf 16175177957)) (node (lf 819738698689216523) (lf 7453250300183650320406) (lf 819738698689216523) (lf 819738698689216523)))) (node (node (node (lf 1105927) (lf 1116987274648551468) (lf 855785095679164458) (lf 1105927)) (node (lf 56628540203047) (lf 9150593950447406153752) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477229061658452038) (lf 1008906378532274230) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 3162371) (lf 7305676339897124077576) (lf 3162371) (lf 3162371))) (node (node (lf 1695919) (lf 1116994971229945914) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8486403079600620503068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 8265042170506912530496) (lf 48934106488855) (lf 48934106488855)) (node (lf 3391789) (lf 7305631306099873546252) (lf 3391789) (lf 3391789))) (node (node (lf 88520954929289) (lf 125351037190155) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503578662) (lf 8486367059599694495788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 23891583012) (lf 8634103157169387765832) (lf 23891583012) (lf 23891583012)) (node (lf 3359079) (lf 792723697592205332) (lf 3359079) (lf 3359079))) (node (node (lf 53330676293657) (lf 7379508360984463310872) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405495) (lf 900818887560986676) (lf 106115691405495) (lf 106115691405495)) (node (lf 16175194319) (lf 1053968763756265562) (lf 16175194319) (lf 16175194319)) (node (lf 1008889888475185176) (lf 999881586957287446) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 10268844169) (lf 98965375369268) (lf 114361558040656) (lf 10268844169)) (node (lf 1515687) (lf 8412490002516081475612) (lf 1515687) (lf 1515687)) (node (lf 15705137290) (lf 9150611981338590085174) (lf 15705137290) (lf 15705137290)) (node (lf 3178765) (lf 891787498916200456) (lf 3178765) (lf 3178765))) (node (node (lf 10805715081) (lf 109960491532360) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 1080949679992782876) (lf 11879702695) (lf 11879702695)) (node (lf 12691792317210438467608) (lf 1026926274868330560) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3424567) (lf 7305703363693911605260) (lf 3424567) (lf 3424567))) (node (node (lf 102265051635850) (lf 1035951068658057312) (lf 102265051635850) (lf 102265051635850)) (node (lf 106115288719513) (lf 1035922479140929580) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 125351037190220) (lf 1892581) (lf 1892581)) (node (lf 3539313) (lf 104465953177620) (lf 3539313) (lf 3539313))) (node (node (lf 123705863938193) (lf 9150404799263056248856) (lf 123705863938193) (lf 123705863938193)) (node (lf 175926222913568) (lf 1026919677798563892) (lf 175926222913568) (lf 175926222913568)) (node (lf 141303419363505) (lf 5903588682303826657288) (lf 141303419363505) (lf 141303419363505)) (node (lf 819740903148535836) (lf 7453250302382673575962) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 80999653353768227677749252) (lf 100064618528822) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 8633977048683239768122) (lf 14027448519) (lf 14027448519)) (node (lf 3211543) (lf 101164465160204) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 9060401228) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 8634112140179386712092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101321423) (lf 8855464081656258527296) (lf 15101321423) (lf 15101321423)) (node (lf 3547567) (lf 693636807732150292) (lf 3547567) (lf 3547567))) (node (node (lf 87971467575436) (lf 1080990363466727526) (lf 87971467575436) (lf 87971467575436)) (node (lf 1414164371814563866) (lf 8412724198492798189612) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1630363545429098570) (lf 1117019159478976588) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 6272613643467817746454) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 900803494129762328) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 837769591349788726) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986798647) (lf 74772696432648) (lf 7986798647) (lf 7986798647)) (node (lf 1026906486276390940) (lf 7305766425083811184672) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 286725) (lf 1080949681804935196) (lf 936836689329520672) (lf 286725)) (node (lf 1351717) (lf 8855337958876459368472) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 7379562420672666271798) (lf 5033746499) (lf 5033746499)) (node (lf 206716307161176) (lf 6051207670890045292552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6346382602072256233604) (lf 1008906381149601846) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 8412535038512355262492) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 1008908577555447866) (lf 16040714443) (lf 16040714443)) (node (lf 3408153) (lf 76971719688204) (lf 3408153) (lf 3408153))) (node (node (lf 47832447000599) (lf 123154631229516) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686289) (lf 7379508371979579588652) (lf 11879686289) (lf 11879686289)) (node (lf 53332690018337) (lf 109956934762568) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 101165136265236) (lf 3293511) (lf 3293511))) (node (node (lf 1302559) (lf 1117021359509012586) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 8634103141776224976940) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407546245323) (lf 125351037190230) (lf 131407546245323) (lf 131407546245323)) (node (lf 9328754695) (lf 720658409657204758) (lf 9328754695) (lf 9328754695)))) (node (node (node (lf 872488965) (lf 94567060389932) (lf 7010555472807673069606) (lf 872488965)) (node (lf 15369347237) (lf 1116976278525362200) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 8855337975369133785142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973728446) (lf 7305631303900850290696) (lf 15973728446) (lf 15973728446))) (node (node (lf 1302673) (lf 102260353220619) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 8265006121918684200988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353743) (lf 8855446063959214129210) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211559) (lf 828747003226963980) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346069) (lf 6040502283) (lf 48929945346069) (lf 48929945346069)) (node (lf 1387137825643986964) (lf 7379535393577343860780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6913040483) (lf 1026930672914874440) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 84668301131796) (lf 3342687) (lf 3342687))) (node (node (lf 12819095707) (lf 774702703892070424) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 8855274923874838855732) (lf 12684992669) (lf 12684992669)) (node (lf 62129856929895) (lf 1117021358502264918) (lf 62129856929895) (lf 62129856929895)) (node (lf 864774700399067160) (lf 855785094336987158) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 1122439) (lf 837768496066019380) (lf 936849889374634032) (lf 1122439)) (node (lf 12282290339) (lf 8855473066865280729112) (lf 12282290339) (lf 12282290339)) (node (lf 1646791) (lf 1026920777310224438) (lf 1646791) (lf 1646791)) (node (lf 3449251) (lf 792708307113869320) (lf 3449251) (lf 3449251))) (node (node (lf 5435957261) (lf 105559156588555) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 1008892084881031196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511432038939215052822) (lf 9150485886046581620800) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211569) (lf 738667310608580620) (lf 3211569) (lf 3211569))) (node (node (lf 101165808427158) (lf 128649974726667) (lf 101165808427158) (lf 101165808427158)) (node (lf 101717107859607) (lf 900814489246040108) (lf 101717107859607) (lf 101717107859607)) (node (lf 56631493189671) (lf 9150620998433449492552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3441003) (lf 936839987327189012) (lf 3441003) (lf 3441003))) (node (node (lf 87046201075363972919787536) (lf 8412526029114077249560) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575583) (lf 9150485879449511854132) (lf 12953575583) (lf 12953575583)) (node (lf 16040911055) (lf 1117024657037197402) (lf 16040911055) (lf 16040911055)) (node (lf 1035911486239457304) (lf 6493974574551758274586) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 106507) (lf 1053941278180196404) (lf 936853182003937342) (lf 106507)) (node (lf 1351817) (lf 6715425576528734748700) (lf 1351817) (lf 1351817)) (node (lf 5436465227) (lf 7379562422871689527354) (lf 5436465227) (lf 5436465227)) (node (lf 3162383) (lf 936823495189987336) (lf 3162383) (lf 3162383))) (node (node (lf 7674638256168252833928) (lf 109960491647048) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 1080949679992815644) (lf 16040452267) (lf 16040452267)) (node (lf 794715) (lf 1026926274868363328) (lf 794715) (lf 794715)) (node (lf 3473723) (lf 101164465717260) (lf 3473723) (lf 3473723))) (node (node (lf 2214830107) (lf 1117015862219309152) (lf 2214830107) (lf 2214830107)) (node (lf 106115288703129) (lf 1008900880974135340) (lf 106115288703129) (lf 106115288703129)) (node (lf 16712081637) (lf 1026943867054456908) (lf 16712081637) (lf 16712081637)) (node (lf 3539315) (lf 108857557303316) (lf 3539315) (lf 3539315))) (node (node (lf 123708011454609) (lf 9150422813661565763608) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389089) (lf 1035926877187555380) (lf 106115691389089) (lf 106115691389089)) (node (lf 16174948529) (lf 7453115184498247565320) (lf 16174948529) (lf 16174948529)) (node (lf 900805696441352220) (lf 747685504979615776) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548875) (lf 810742500255236140) (lf 7010528450110397169700) (lf 548875)) (node (lf 55528357404677) (lf 1008889885857775640) (lf 55528357404677) (lf 55528357404677)) (node (lf 1646725) (lf 8412580088802280210486) (lf 1646725) (lf 1646725)) (node (lf 2105581) (lf 7305586267904576503816) (lf 2105581) (lf 2105581))) (node (node (lf 774704907278172292) (lf 1026920779927552054) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129204361715875) (lf 7379535384781250838556) (lf 129204361715875) (lf 129204361715875)) (node (lf 8781650092566125297862) (lf 1116994970222952506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3244315) (lf 5903633720499123699724) (lf 3244315) (lf 3244315))) (node (node (lf 84023517438318590189256710) (lf 125353654517836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953460881) (lf 8412526040109193527340) (lf 12953460881) (lf 12953460881)) (node (lf 6510223393) (lf 1035937872303718472) (lf 6510223393) (lf 6510223393)) (node (lf 3195211) (lf 936831191234035732) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 6346382606463792283672) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 7379517383576880857140) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 130857723322538) (lf 136347495645270) (lf 130857723322538) (lf 130857723322538)) (node (lf 702645114081869848) (lf 6493992586751244533782) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 2483134469) (lf 1008900880973791243) (lf 891803991590617126) (lf 2483134469)) (node (lf 99517413499013) (lf 1053925882802683928) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035941177416278150) (lf 1008906378532192310) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2105537) (lf 7305649318299359805448) (lf 2105537) (lf 2105537))) (node (node (lf 1433739) (lf 1026922978682372154) (lf 1433739) (lf 1433739)) (node (lf 130304007577771) (lf 8855301932278463594524) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322158224) (lf 9150611983537613340730) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326247) (lf 7674539165976971395084) (lf 3326247) (lf 3326247))) (node (node (lf 18143619751945) (lf 126452897726550) (lf 18143619751945) (lf 18143619751945)) (node (lf 12349513892) (lf 8633913990591875072044) (lf 12349513892) (lf 12349513892)) (node (lf 7181492323) (lf 1117002666804461640) (lf 7181492323) (lf 7181492323)) (node (lf 3309923) (lf 792721498568917012) (lf 3309923) (lf 3309923))) (node (node (lf 14966841503) (lf 8412490000317058220056) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244527) (lf 864790090273521716) (lf 35738356244527) (lf 35738356244527)) (node (lf 61030076833871) (lf 1053965465221333082) (lf 61030076833871) (lf 61030076833871)) (node (lf 83571944030232) (lf 999900282413105174) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 1122313) (lf 900818886352863243) (lf 891809489148756016) (lf 1122313)) (node (lf 100617059360931) (lf 6715389547731715719196) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646729) (lf 1116992771199811638) (lf 1646729) (lf 1646729)) (node (lf 3383707) (lf 101164197281800) (lf 3383707) (lf 3383707))) (node (node (lf 3288604689) (lf 1035933476472012864) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1080949679992700956) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 1026926274868248640) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375413) (lf 828755799320117260) (lf 3375413) (lf 3375413))) (node (node (lf 1269787) (lf 136348502523994) (lf 1269787) (lf 1269787)) (node (lf 104465954168982) (lf 8486403088396713525292) (lf 104465954168982) (lf 104465954168982)) (node (lf 13208400238163494748198) (lf 123151745466444) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3309935) (lf 855777391849848852) (lf 3309935) (lf 3309935))) (node (node (lf 106113677910169) (lf 819738700165857304) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819292335) (lf 1026919677798481972) (lf 12819292335) (lf 12819292335)) (node (lf 62129856716849) (lf 8634112179761805312100) (lf 62129856716849) (lf 62129856716849)) (node (lf 1080947480969019403) (lf 7674566195271317061658) (lf 1080947480969019403) (lf 1080947480969019403)))) (node (node (node (lf 1155211) (lf 837769595309211702) (lf 8191291226307494019142) (lf 1155211)) (node (lf 1515657) (lf 810733700605444124) (lf 1515657) (lf 1515657)) (node (lf 5302214727) (lf 8855301948771138011194) (lf 5302214727) (lf 5302214727)) (node (lf 3293455) (lf 675616911396077580) (lf 3293455) (lf 3293455))) (node (node (lf 29138736029715) (lf 1026930672914726923) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 8634085118581622439964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 794653) (lf 1116998268757950528) (lf 794653) (lf 794653)) (node (lf 3309887) (lf 7674737324360576057356) (lf 3309887) (lf 3309887))) (node (node (lf 2214830101) (lf 1080989263955099748) (lf 2214830101) (lf 2214830101)) (node (lf 16711688377) (lf 1116987273641639980) (lf 16711688377) (lf 16711688377)) (node (lf 2040049) (lf 1117015860944044108) (lf 2040049) (lf 2040049)) (node (lf 3424633) (lf 122052099637268) (lf 3424633) (lf 3424633))) (node (node (lf 8265006124671624773776) (lf 8265006119719660945432) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744801) (lf 8412724202890844700724) (lf 141300197744801) (lf 141300197744801)) (node (lf 974899) (lf 720650709317615624) (lf 974899) (lf 974899)) (node (lf 85770967367708) (lf 765699903489130528) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764092583575563) (lf 936849888569327652) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 1080947480969445400) (lf 11611185315) (lf 11611185315)) (node (lf 47833655337027) (lf 9150449851752004452406) (lf 47833655337027) (lf 47833655337027)) (node (lf 17248936159) (lf 8191029983444245594120) (lf 17248936159) (lf 17248936159))) (node (node (lf 253963) (lf 1080963975187660854) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 8412553052910864777244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418185) (lf 1080966172667199546) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211553) (lf 7305586270103599759372) (lf 3211553) (lf 3211553))) (node (node (lf 819742003801809030) (lf 128652189450316) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691421747) (lf 7379517379178834346028) (lf 3691421747) (lf 3691421747)) (node (lf 123710025113761) (lf 109957203279944) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424599) (lf 747682203089190932) (lf 3424599) (lf 3424599))) (node (node (lf 4228112407) (lf 702645110525100056) (lf 4228112407) (lf 4228112407)) (node (lf 12685107381) (lf 8412535051706494795828) (lf 12685107381) (lf 12685107381)) (node (lf 16175177963) (lf 1080987063388209238) (lf 16175177963) (lf 16175177963)) (node (lf 810731504870522904) (lf 7305658333195195957270) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 11074117765) (lf 1035922481355735084) (lf 7010555475006696325162) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 8486511163792654336024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 1080963973643862070) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248952545) (lf 7674593206973476683784) (lf 17248952545) (lf 17248952545))) (node (node (lf 1695879) (lf 1053944576715079738) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 900805693421453340) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898621072) (lf 900825483691229248) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3260715) (lf 6272613637970259607564) (lf 3260715) (lf 3260715))) (node (node (lf 10330573015638421454868) (lf 123154631229530) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 30239992635415) (lf 864785692227010604) (lf 30239992635415) (lf 30239992635415)) (node (lf 23891583074) (lf 8855446071655795523656) (lf 23891583074) (lf 23891583074)) (node (lf 3457381) (lf 936836688792256532) (lf 3457381) (lf 3457381))) (node (node (lf 53328528777241) (lf 6715425574329711493144) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576148511) (lf 8855301945472603127860) (lf 34638576148511) (lf 34638576148511)) (node (lf 132507192090855) (lf 1053967664244621402) (lf 132507192090855) (lf 132507192090855)) (node (lf 83571944144920) (lf 8191246163922941165590) (lf 83571944144920) (lf 83571944144920)))) (node (node (node (lf 79791760533807327459983364) (lf 98965106901044) (lf 108863999901766) (lf 79791760533807327459983364)) (node (lf 1368229) (lf 774704903586414620) (lf 1368229) (lf 1368229)) (node (lf 99739700883462732043010058) (lf 8486529194683838267446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3260681) (lf 855758701897170952) (lf 3260681) (lf 3260681))) (node (node (lf 10805715085) (lf 1080969473014235200) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 1026906483659030556) (lf 7449468967) (lf 7449468967)) (node (lf 53332287234073) (lf 1116998268757835840) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522869) (lf 765688908372852748) (lf 3522869) (lf 3522869))) (node (node (lf 102815008792731) (lf 1026943869403299936) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 94564040409132) (lf 12416639157) (lf 12416639157)) (node (lf 130857387475110) (lf 131948912230476) (lf 130857387475110) (lf 130857387475110)) (node (lf 3441009) (lf 891809487940616212) (lf 3441009) (lf 3441009))) (node (node (lf 106113677893785) (lf 8486322012608304431128) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356162593) (lf 1116991671688069172) (lf 35738356162593) (lf 35738356162593)) (node (lf 132507192107217) (lf 630578715964833800) (lf 132507192107217) (lf 132507192107217)) (node (lf 774704907143184412) (lf 6272640667264605274138) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1155085) (lf 100064618446902) (lf 1071971067906162768) (lf 1155085)) (node (lf 58827831894059) (lf 8486313007608072929308) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 900822186095870010) (lf 7449731143) (lf 7449731143)) (node (lf 3277077) (lf 747674506507747340) (lf 3277077) (lf 3277077))) (node (node (lf 29139004465157) (lf 1080973870792310856) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446957) (lf 8634103132980131954716) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690034775) (lf 9150593972437638709312) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440961) (lf 909804096448970764) (lf 3440961) (lf 3440961))) (node (node (lf 103914654638235) (lf 1117018061242564708) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576050203) (lf 1053936877918961708) (lf 34638576050203) (lf 34638576050203)) (node (lf 1925227) (lf 1117018059967332428) (lf 1925227) (lf 1925227)) (node (lf 3539321) (lf 7305604289999667413014) (lf 3539321) (lf 3539321))) (node (node (lf 2617548835) (lf 8855301930079440338968) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 8855473082258443518004) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121147479) (lf 891787497707831304) (lf 8121147479) (lf 8121147479)) (node (lf 1008892084880637963) (lf 891813892027105312) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 1335431) (lf 900814492802809900) (lf 936838888352776228) (lf 1335431)) (node (lf 125905692565667) (lf 1026904284635775000) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 8265042165009354391606) (lf 56630687899719) (lf 56630687899719)) (node (lf 17181819102) (lf 7453178234893030866952) (lf 17181819102) (lf 17181819102))) (node (node (lf 647215) (lf 1116992772475125814) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 7379562406379015110684) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1053944574500356154) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227941) (lf 6051225687487578062860) (lf 3227941) (lf 3227941))) (node (node (lf 100066162565254) (lf 136348502523980) (lf 100066162565254) (lf 100066162565254)) (node (lf 1482805) (lf 8412535047308448284716) (lf 1482805) (lf 1482805)) (node (lf 123709957996704) (lf 1053952271081717832) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178845) (lf 855768595756695572) (lf 3178845) (lf 3178845))) (node (node (lf 10805829783) (lf 8633778871607937433624) (lf 10805829783) (lf 10805829783)) (node (lf 12953559213) (lf 837768491838160948) (lf 12953559213) (lf 12953559213)) (node (lf 16175177901) (lf 1080989262411497558) (lf 16175177901) (lf 16175177901)) (node (lf 819738704393715736) (lf 765694405930991638) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 101166478983210) (lf 73735)) (node (lf 10846928735012479320070) (lf 8486529178191163850776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1477224663142154248) (lf 1026920777310191670) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3187075) (lf 7453250292487068925960) (lf 3187075) (lf 3187075))) (node (node (lf 7600842271574581133446) (lf 1116994971498381370) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 8633977032190565351452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 8412616123096857378880) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440941) (lf 7453205258689818394636) (lf 3440941) (lf 3440941))) (node (node (lf 101715631349911) (lf 125353654517850) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437512784544503578646) (lf 8633941012189639344172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1941733) (lf 8855464086054305038408) (lf 1941733) (lf 1941733)) (node (lf 3408231) (lf 936838887815544852) (lf 3408231) (lf 3408231))) (node (node (lf 53330676293649) (lf 810731500911099928) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575611) (lf 8265042163909842763828) (lf 12953575611) (lf 12953575611)) (node (lf 16175194287) (lf 1080990361923141722) (lf 16175194287) (lf 16175194287)) (node (lf 1008889885857349643) (lf 1071939182068957206) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 110511187435657) (lf 1026919680147488820) (lf 122058139484248) (lf 110511187435657)) (node (lf 12416589989) (lf 8486276978811053899804) (lf 12416589989) (lf 12416589989)) (node (lf 5436448843) (lf 8634112154473037873206) (lf 5436448843) (lf 5436448843)) (node (lf 3195149) (lf 8191246156226359771144) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 109960223178824) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1008892084881145884) (lf 12819243183) (lf 12819243183)) (node (lf 6376087579) (lf 1035933474257289280) (lf 6376087579) (lf 6376087579)) (node (lf 3522871) (lf 7453277316283856453644) (lf 3522871) (lf 3522871))) (node (node (lf 102265185853578) (lf 1053965465221333003) (lf 102265185853578) (lf 102265185853578)) (node (lf 12416639129) (lf 1053936877918847020) (lf 12416639129) (lf 12416639129)) (node (lf 16712081639) (lf 126450683035724) (lf 16712081639) (lf 16712081639)) (node (lf 3359091) (lf 108863999754260) (lf 3359091) (lf 3359091))) (node (node (lf 123708011454621) (lf 837753098675372056) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421881) (lf 1035926877187522612) (lf 106115691421881) (lf 106115691421881)) (node (lf 132507191877809) (lf 6051162634893771505672) (lf 132507191877809) (lf 132507191877809)) (node (lf 819740903416971292) (lf 101165405241370) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 81000833945388945089052676) (lf 100061329932299) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 819740899189112860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 8855337977568157040698) (lf 14966989007) (lf 14966989007)) (node (lf 3227927) (lf 855760899175251980) (lf 3227927) (lf 3227927))) (node (node (lf 30238247673875) (lf 9328836684) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849709) (lf 8855473069064303984668) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101321375) (lf 9150611986836148224064) (lf 15101321375) (lf 15101321375)) (node (lf 3457347) (lf 720658405899026452) (lf 3457347) (lf 3457347))) (node (node (lf 103364831715482) (lf 1117019160485757030) (lf 103364831715482) (lf 103364831715482)) (node (lf 1414162721943142426) (lf 8486511174787770613804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1630363545429098538) (lf 1080992560946430028) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 6493974572352735019030) (lf 3383707) (lf 3383707))) (node (node (lf 3422871587) (lf 900803494398197784) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545760) (lf 8264979114614571089974) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986667575) (lf 999873890375335944) (lf 7986667575) (lf 7986667575)) (node (lf 1035913685262712860) (lf 7674701306558673305632) (lf 1035913685262712860) (lf 1035913685262712860)))))) (node (node (node (node (node (lf 548869) (lf 1116978478555529244) (lf 999887084515426336) (lf 548869)) (node (lf 29140078338083) (lf 9150485864056349065240) (lf 29140078338083) (lf 29140078338083)) (node (lf 6644359235) (lf 864791189114060854) (lf 6644359235) (lf 6644359235)) (node (lf 25233924184) (lf 6124994647185017716744) (lf 25233924184) (lf 25233924184))) (node (node (lf 702640716170477700) (lf 1008906381418037302) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204227498147) (lf 8486322014807327686684) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 1026922976333365306) (lf 14966972615) (lf 14966972615)) (node (lf 3490073) (lf 999876089398591500) (lf 3490073) (lf 3490073))) (node (node (lf 47832446984211) (lf 125351037075463) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686381) (lf 810742496027377708) (lf 16174686381) (lf 16174686381)) (node (lf 53332689952801) (lf 109957203198024) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 855766396733407252) (lf 3342663) (lf 3342663))) (node (node (lf 2214846491) (lf 1117021359777448042) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 8855464070661142249516) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407546245291) (lf 126450683035734) (lf 131407546245291) (lf 131407546245291)) (node (lf 9060401163) (lf 8191075027137100775446) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1409359877) (lf 94567328825388) (lf 936849888703545382) (lf 1409359877)) (node (lf 12148056197) (lf 1008889885857890328) (lf 12148056197) (lf 12148056197)) (node (lf 113263121064070) (lf 9150485880549023481910) (lf 113263121064070) (lf 113263121064070)) (node (lf 2105593) (lf 720650713075810312) (lf 2105593) (lf 2105593))) (node (node (lf 1433745) (lf 102263910219834) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458380) (lf 8412580074508629049372) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 123709085524113) (lf 8486529196882861523002) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227943) (lf 7010456379322219577356) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 9328869462) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347742228) (lf 837764093791649836) (lf 169328347742228) (lf 169328347742228)) (node (lf 7181475939) (lf 1035937872303833160) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 738678302235164692) (lf 3490145) (lf 3490145))) (node (node (lf 14966579355) (lf 774702704563159064) (lf 14966579355) (lf 14966579355)) (node (lf 7084401006900703232156) (lf 9150422829054728552500) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62129856929871) (lf 1117024657037197398) (lf 62129856929871) (lf 62129856929871)) (node (lf 864774695634010123) (lf 891813891356016662) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 1237127) (lf 864790093561856052) (lf 101166881636400) (lf 1237127)) (node (lf 15503515811) (lf 8855491081263790243864) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1035927976699183158) (lf 14027399367) (lf 14027399367)) (node (lf 3482023) (lf 855785093397463048) (lf 3482023) (lf 3482023))) (node (node (lf 2214731785) (lf 105562445135936) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 1026906483658948636) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 105558888251456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244337) (lf 6272640659568023879692) (lf 3244337) (lf 3244337))) (node (node (lf 101165338640520) (lf 128652189450330) (lf 101165338640520) (lf 101165338640520)) (node (lf 105015642742935) (lf 900814489514475564) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029808136231) (lf 8855491107652069310536) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 91265370996756) (lf 3457387) (lf 3457387))) (node (node (lf 88521357631641) (lf 8486313005409049673752) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819325111) (lf 98961818484788) (lf 12819325111) (lf 12819325111)) (node (lf 16040911023) (lf 8855464099248444571744) (lf 16040911023) (lf 16040911023)) (node (lf 1053925884748972056) (lf 828750302701420570) (lf 1053925884748972056) (lf 1053925884748972056)))) (node (node (node (lf 221195) (lf 1080962874132037643) (lf 8191291221909447508030) (lf 221195)) (node (lf 12416589961) (lf 7084360458003596869660) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 864793388137316410) (lf 5436465223) (lf 5436465223)) (node (lf 3211535) (lf 8191291192222633558024) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 1116978477548650524) (lf 12819226791) (lf 12819226791)) (node (lf 745549) (lf 1035933474257322048) (lf 745549) (lf 745549)) (node (lf 3506491) (lf 7305766414088694906892) (lf 3506491) (lf 3506491))) (node (node (lf 15944730714125) (lf 1035953267681312868) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1026915279752052780) (lf 12416622745) (lf 12416622745)) (node (lf 1974501) (lf 1035951066443415628) (lf 1974501) (lf 1974501)) (node (lf 3252619) (lf 999907975236206612) (lf 3252619) (lf 3252619))) (node (node (lf 7084274890716363292816) (lf 864774696439644184) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197744825) (lf 1053941275965472820) (lf 141300197744825) (lf 141300197744825)) (node (lf 141303419117745) (lf 630578720528236552) (lf 141303419117745) (lf 141303419117745)) (node (lf 900805696709787676) (lf 828755800662294560) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 286739) (lf 819749699241558060) (lf 765702102512386084) (lf 286739)) (node (lf 55528894275589) (lf 1026904284635693080) (lf 55528894275589) (lf 55528894275589)) (node (lf 1876101) (lf 8486367065097252634678) (lf 1876101) (lf 1876101)) (node (lf 2105533) (lf 7453160220494521352200) (lf 2105533) (lf 2105533))) (node (node (lf 139275) (lf 1035927976698888199) (lf 139275) (lf 139275)) (node (lf 129205167055019) (lf 837755297698627612) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 102260621885498) (lf 1712209) (lf 1712209)) (node (lf 3277083) (lf 6051207673089068548108) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279848181766) (lf 126452897726540) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16174817457) (lf 8486313016404165951532) (lf 16174817457) (lf 16174817457)) (node (lf 53332287299617) (lf 1053952271081635912) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178833) (lf 82469277843476) (lf 3178833) (lf 3178833))) (node (node (lf 2080595991) (lf 6715317487938654404632) (lf 2080595991) (lf 2080595991)) (node (lf 103366643761306) (lf 819754093328646196) (lf 103366643761306) (lf 103366643761306)) (node (lf 1071986469458493610) (lf 1026943867054456918) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 774702707851493400) (lf 7305649325995941199894) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 2483200005) (lf 1008900883859898412) (lf 936839987864404006) (lf 2483200005)) (node (lf 125906229502117) (lf 1080947480969560088) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457663250566) (lf 1026920777310109750) (lf 126457663250566) (lf 126457663250566)) (node (lf 17249018097) (lf 7674584199774221926408) (lf 17249018097) (lf 17249018097))) (node (node (lf 1695883) (lf 1026922976333217803) (lf 1695883) (lf 1695883)) (node (lf 103915460059301) (lf 9150449837458353291292) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080978823360086160) (lf 8634112156672061128762) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3162411) (lf 693631314334793740) (lf 3162411) (lf 3162411))) (node (node (lf 48930482233365) (lf 131950455947350) (lf 48930482233365) (lf 48930482233365)) (node (lf 12617949348) (lf 9150422824656682041388) (lf 12617949348) (lf 12617949348)) (node (lf 7181459523) (lf 8412724213885960978504) (lf 7181459523) (lf 7181459523)) (node (lf 3375461) (lf 101165807435796) (lf 3375461) (lf 3375461))) (node (node (lf 1318945) (lf 8486276976612030644248) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 864790090541957172) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030076833839) (lf 1080987063388209242) (lf 61030076833839) (lf 61030076833839)) (node (lf 83572212465688) (lf 855766398478565398) (lf 83572212465688) (lf 83572212465688)))) (node (node (node (lf 40133852209157) (lf 900818890849321012) (lf 936845485422542896) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 6862963500321660567580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 8412724203990356328502) (lf 58829174317131) (lf 58829174317131)) (node (lf 3178761) (lf 999900281473581064) (lf 3178761) (lf 3178761))) (node (node (lf 5436088337) (lf 1053947873035026439) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 1116978477548535836) (lf 3154468903) (lf 3154468903)) (node (lf 48934106505241) (lf 1035933474257207360) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391797) (lf 7010528436916257636364) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 136347495645195) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167352037526) (lf 8633977040986658373676) (lf 101167352037526) (lf 101167352037526)) (node (lf 16040911047) (lf 125351037157452) (lf 16040911047) (lf 16040911047)) (node (lf 3342703) (lf 909820588183601172) (lf 3342703) (lf 3342703))) (node (node (lf 123705863954585) (lf 819738700836945944) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819292319) (lf 1035926877187440692) (lf 12819292319) (lf 12819292319)) (node (lf 202317723713616) (lf 8855491123045232099428) (lf 202317723713616) (lf 202317723713616)) (node (lf 1116976279532273688) (lf 720660608680460314) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1269899) (lf 837769595577647158) (lf 999907975236354118) (lf 1269899)) (node (lf 828759099600830600) (lf 810733700873879580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989323) (lf 9150449853951027707962) (lf 6375989323) (lf 6375989323)) (node (lf 3178773) (lf 693631310173995020) (lf 3178773) (lf 3178773))) (node (node (lf 29139004465171) (lf 1026930675532202056) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 8855446047466539712540) (lf 1450033) (lf 1450033)) (node (lf 630813) (lf 8412724209487914467392) (lf 630813) (lf 630813)) (node (lf 3350935) (lf 891789697939456012) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 1080989262411497483) (lf 1946329101) (lf 1946329101)) (node (lf 16711622809) (lf 1008900880974168108) (lf 16711622809) (lf 16711622809)) (node (lf 1974473) (lf 1035953265466703948) (lf 1974473) (lf 1974473)) (node (lf 3449251) (lf 130849266401300) (lf 3449251) (lf 3449251))) (node (node (lf 8265006124671624741008) (lf 8412580072309605793816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557171377) (lf 8855446060660679245876) (lf 106115557171377) (lf 106115557171377)) (node (lf 811059) (lf 747672307484491784) (lf 811059) (lf 811059)) (node (lf 85771235803164) (lf 828759099197227040) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1106053) (lf 837764098019508268) (lf 101166076330020) (lf 1106053)) (node (lf 12148056227) (lf 1116976278525280280) (lf 12148056227) (lf 12148056227)) (node (lf 56629748359235) (lf 900819986133090358) (lf 56629748359235) (lf 56629748359235)) (node (lf 17248936127) (lf 8781325793804024987656) (lf 17248936127) (lf 17248936127))) (node (node (lf 385035) (lf 1080963973643681803) (lf 385035) (lf 385035)) (node (lf 8633913991695816810634) (lf 8633913981795782049820) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192781) (lf 1008908577555562554) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244321) (lf 7453160222693544607756) (lf 3244321) (lf 3244321))) (node (node (lf 86871620378758) (lf 131950455947340) (lf 86871620378758) (lf 86871620378758)) (node (lf 3959857203) (lf 819749695282135084) (lf 3959857203) (lf 3959857203)) (node (lf 141302345490593) (lf 1008916274136924232) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342681) (lf 765696601867108372) (lf 3342681) (lf 3342681))) (node (node (lf 6375596055) (lf 702645110793535512) (lf 6375596055) (lf 6375596055)) (node (lf 12685107373) (lf 8486322028001467220020) (lf 12685107373) (lf 12685107373)) (node (lf 15906726117) (lf 1117015860944044118) (lf 15906726117) (lf 15906726117)) (node (lf 810731505138958360) (lf 747680007421476886) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 1155205) (lf 1053936877918584843) (lf 7305703380186586021930) (lf 1155205)) (node (lf 1368103) (lf 8634085116382599184408) (lf 1368103) (lf 1368103)) (node (lf 48933166964745) (lf 1116992771199696950) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248952513) (lf 747672310840082440) (lf 17248952513) (lf 17248952513))) (node (node (lf 1433759) (lf 1080966172666970123) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 8265042150715703230492) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721031) (lf 900825484362317888) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309867) (lf 828750301761896460) (lf 3309867) (lf 3309867))) (node (node (lf 10330573015638421454856) (lf 125351037190151) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 34638307581975) (lf 864785692495446060) (lf 34638307581975) (lf 34638307581975)) (node (lf 195719848542244) (lf 9150593976835685220424) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506533) (lf 87966836064276) (lf 3506533) (lf 3506533))) (node (node (lf 53330676293661) (lf 6862999526919656341528) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893667069982) (lf 900818886621462580) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16175194347) (lf 1080989262411497562) (lf 16175194347) (lf 16175194347)) (node (lf 83568923705355) (lf 909809594007109654) (lf 83568923705355) (lf 83568923705355)))) (node (node (node (lf 9740205138888510980100) (lf 98962086723591) (lf 999907981276201030) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 774704903854850076) (lf 12416589991) (lf 12416589991)) (node (lf 13826089098) (lf 8634103147273783115830) (lf 13826089098) (lf 13826089098)) (node (lf 3293449) (lf 7453376393276635529224) (lf 3293449) (lf 3293449))) (node (node (lf 11879456909) (lf 1116998269764829248) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 1035913683047989276) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 105559156768832) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359031) (lf 828759097855049740) (lf 3359031) (lf 3359031))) (node (node (lf 86871888846986) (lf 1026943867054456843) (lf 86871888846986) (lf 86871888846986)) (node (lf 101717107974297) (lf 1008900880974053420) (lf 101717107974297) (lf 101717107974297)) (node (lf 16175128805) (lf 136347495612492) (lf 16175128805) (lf 16175128805)) (node (lf 3457393) (lf 936845484885409812) (lf 3457393) (lf 3457393))) (node (node (lf 123705863938201) (lf 8633895965198249279512) (lf 123705863938201) (lf 123705863938201)) (node (lf 175926223028272) (lf 98962087002164) (lf 175926223028272) (lf 175926223028272)) (node (lf 132507192107185) (lf 5534653800828964536328) (lf 132507192107185) (lf 132507192107185)) (node (lf 810733698323546123) (lf 6494019610548032061466) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 42333143965709) (lf 100060658843659) (lf 42333143965709) (lf 42333143965709)) (node (lf 58827831861283) (lf 8855247889082935050268) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449862223) (lf 8265042167208377647162) (lf 7449862223) (lf 7449862223)) (node (lf 3293461) (lf 765688905285664780) (lf 3293461) (lf 3293461))) (node (node (lf 10182728842672787832836) (lf 1117002667811340360) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62126769446929) (lf 8855464061865049227292) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232909938767) (lf 8486529200181396406336) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473729) (lf 936825694213242892) (lf 3473729) (lf 3473729))) (node (node (lf 103914386186381) (lf 1053968765702455398) (lf 103914386186381) (lf 103914386186381)) (node (lf 1414164371814629418) (lf 1080958476085837868) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61030076801099) (lf 1053968763756265548) (lf 61030076801099) (lf 61030076801099)) (node (lf 3187075) (lf 693636811892932630) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 9150449835259330035736) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 9150639001836842729524) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121147447) (lf 909801896485748744) (lf 8121147447) (lf 8121147447)) (node (lf 1026906486007955484) (lf 936849888300892192) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1335435) (lf 94567060308012) (lf 999889283538681892) (lf 1335435)) (node (lf 125906229436579) (lf 1035911484024733720) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 8412616117599299239990) (lf 56630687883331) (lf 56630687883331)) (node (lf 17181819070) (lf 693629115311538184) (lf 17181819070) (lf 17181819070))) (node (node (lf 81605370723245044590002182) (lf 864793387331960843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 864776895462899740) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 1080966172667232314) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260709) (lf 6125012663782550487052) (lf 3260709) (lf 3260709))) (node (node (lf 1253401) (lf 136347495530507) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 8486322023603420708908) (lf 29140480991253) (lf 29140480991253)) (node (lf 140752589668512) (lf 1080973869248593992) (lf 140752589668512) (lf 140752589668512)) (node (lf 3342685) (lf 891797393312530452) (lf 3342685) (lf 3342685))) (node (node (lf 12819112095) (lf 8855139800492854706200) (lf 12819112095) (lf 12819112095)) (node (lf 12953559197) (lf 837768492777685044) (lf 12953559197) (lf 12953559197)) (node (lf 15906676909) (lf 1053968763756265558) (lf 15906676909) (lf 15906676909)) (node (lf 837753102634795032) (lf 828759098526138390) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 188423) (lf 819754097288069172) (lf 7453340383171314171946) (lf 188423)) (node (lf 10847144907794593103878) (lf 8634103130781108699160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477229061188665352) (lf 1035927976699150390) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 3195139) (lf 765686709349597192) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 900825487650652224) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 9150485866255372320796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856315822150) (lf 8486403099391829803072) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3457325) (lf 7674566187574735667212) (lf 3457325) (lf 3457325))) (node (node (lf 101715094462601) (lf 126452897726554) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512780695877238806) (lf 8855301941074556616748) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876133) (lf 9150611991234194735176) (lf 1876133) (lf 1876133)) (node (lf 3457383) (lf 90165859352596) (lf 3457383) (lf 3457383))) (node (node (lf 87045020344130017658339344) (lf 810731501582188568) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691372703) (lf 8412616116499787612212) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040943847) (lf 1117019159478976602) (lf 16040943847) (lf 16040943847)) (node (lf 1026904286984699928) (lf 6051252716781923729434) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 13490135177) (lf 1026919677798285323) (lf 130854232637528) (lf 13490135177)) (node (lf 1450149) (lf 8633850931400998748188) (lf 1450149) (lf 1450149)) (node (lf 44535388921869) (lf 8855473083357955145782) (lf 44535388921869) (lf 44535388921869)) (node (lf 3244301) (lf 8781541966586139164680) (lf 3244301) (lf 3244301))) (node (node (lf 11879587985) (lf 109960491614280) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1026906483659063324) (lf 16040468655) (lf 16040468655)) (node (lf 6107521051) (lf 1053947873035206720) (lf 6107521051) (lf 6107521051)) (node (lf 3359035) (lf 792710506137124876) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 1053965467436007520) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 1080958476085723180) (lf 16711622839) (lf 16711622839)) (node (lf 1974503) (lf 128649974726732) (lf 1974503) (lf 1974503)) (node (lf 3391859) (lf 12348751892) (lf 3391859) (lf 3391859))) (node (node (lf 106113677861009) (lf 837753099614896152) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421873) (lf 1080962874132316212) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175177937) (lf 6272523563778688778248) (lf 16175177937) (lf 16175177937)) (node (lf 837755296490422283) (lf 891797394520850458) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 81000834017446539126980612) (lf 100064618561590) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 819740899860201500) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040730831) (lf 9150485882748046737466) (lf 16040730831) (lf 16040730831)) (node (lf 3277079) (lf 891789696731086860) (lf 3277079) (lf 3277079))) (node (node (lf 47830433718291) (lf 6040420363) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953460911) (lf 8855491083462813499420) (lf 12953460911) (lf 12953460911)) (node (lf 123160269275294) (lf 8634112159970596012096) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162439) (lf 747680004065902612) (lf 3162439) (lf 3162439))) (node (node (lf 846764701413228684) (lf 1117019160754192486) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11584834533905444192282) (lf 8855446056262632734764) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1630363545428901930) (lf 1117021358502264908) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 83571943604235) (lf 828750302432985110) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 11476967587) (lf 8265042148516679974936) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595480224) (lf 8412553067204515938358) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2039929) (lf 1071931485487005704) (lf 2039929) (lf 2039929)) (node (lf 1035913685531148316) (lf 855771896036704288) (lf 1035913685531148316) (lf 1035913685531148316)))))))
set_option maxRecDepth 524288 in
private def p27960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23222dc07308b5093e024824e853301c414c429380e20a4a14ac07105290a5e0388296a11f01c4847509380e2424a08dc04702350476023811c80c30114030408580da0212045c06d011504660238118822f011c08b415780de055a0adc06f02b510ae025842a885b012c21644278096109a83fc04920fd44a631586129bef04cc0e04115808e067409e8114837f06fc0294de59bee059c6f242ed8b860bb2338c027019244a432887790ce203da8c2c2a923071b4c35fc7590d7d46060649128a29f0e7415e50a1808e067409d81148ddb0b2c06683d505f11bae0c88041066e453a358c515214119f601880d3010d199e29f8410813f1acc35887670ef219f4333809f021913de37583b8885f012c217409f89ee027a200c7230dd90fe6200860f07f11a263bb8688a2ff019406182a3005a01ea8bec0e70242042a8bdc19d017942460389090a2f300cc84e423f808208fa335c66b013d45de01880d3221945d60208337222545ce071847b017945c6071916f88fa02f232dc65b00fd45b617f80bc8ceb1d2c33a449f8b9a127a8b5c0d9030519e633c87770cde03da8b4c6ff0c9d459e3ad86fb0df20f6a8b2c35d0695452e2e584ae8e1b027c3868666a22b452c0e25113a226027a874c2cf21d11c363bc870c85b301c416c80bc8ccb00f404f86650eee193c02b800521d90c2e18580bc8e03027c88a810c8cd3027c33286690eee1d9c327870122ca108a16dc04905b602f28b0c19100ce45828b2c00700ad1166039848308b1458e19b86aaa2c303ac19b9132a2bf194c359515d807a10d4212515b813e19943bb864f00ad456601e81270219455e332809ea1db43b411f46eb8dd6027a3afc77b0ebe17c288dc03d2235455632986c680b300f402c511b8052014a87ec127018e0b24355c03d22361c8c355823d001e001487e511b807a195c340911aa227444c12046eb8cd61d2c3755101802a027c880863e8d6f1c8c35b47078dde1c1a32dc65b013d440e333809e8e1f0dd404f910302a1127604f849d0e1e19928a9d0d507b506fe89b81bea2a3194c32f514f81d6042a13cc37504f1453603482788dc31dec370514ba22e1a5a330c6b70e4619828a4c1e30a4543563b686f48e331dec38c46dfa1aa1b7a3b6c76f0ed919b6336809ea28f04841915145862e0c8a8a1c35907f51bc61eb86f10dbd0946128834aa2831c4c190513f83ba0ffa89ec317064144ee23f80bca2630c5c898513984f6027c88086b08d5f1ddc35746a78ece1a9a89bc6970ca71d9c3295129808244a289ac127037d44ce01f809f222a0442898c321219a0de2897c77d0dbd44b6190912b8e26180a894c02700a5437e86f86028cbb1de432e46c38d860bea044c06d011143d62f890f50e5d4476034804103f6447413d86a5224f1de43585113a2261a9a892c1dd0805022606c8088a21f010488e46a380e6116232dc6650eee196a321c07308f2116231ec6a30d5618f4321864f0e0a443a891c669013d443e8878056a2431d9c380511f8d561c8c382511d83f608fa88dc0530006042a362c07b05f219743bc86c4a23301cc23c80bca223444404f51178ece19f288ac67d22271d9c33451118cd642ac08546cb8c861b2a887c007084944360368088a2171ddc33c5109807e00a406381270eaf014c04f87570c9d1a3e3a5868e810f01b404350f9a1f21a8a883c18f021544163bb86a28d171de434546ff8eee1bfa881c68b22031de433350ff8d2607020acc06f02b119fe33f874b0d5143f6085805321f719e487cc7770c9d1a5634a90f78ef219c287ac77d0eb943ae03890eaa1e701b40188088a1e3190c35550ef83ba14823a1c77b0e8543b6355809f0c8619b2875c2e3052d43a60fd823ca1cf0be4361c09f0d861d5e3bb86648c8f191c3ab415d80de0572872c4870a351b7631485b90c3d192e32586dca19b433436f50c1a1821b7a871c31721c3181486fc3230e271dac367c77b0d9d19163b686450dea0f5a326c7130c9a43763b48604a1b70bbc1eb50d98bf2107425f46f18c9a1bc286bc1bb07b1435632686f107b1434e1ec833d21a31bc436bc77d0dad433e0e9817ca1970e5486550cd8efa1b32865c3670655432618a8322a18f041419e50c596f613ac5ac50c389da296a3b0c7610be11a1e27d90ba8c93192434350c18efa1da285fc1dd0a4542f63be87128da31dbc36850bb86220c0405e50b985c60a4a85bc2f703720f6a25ac2e1052912ae25580a9096942d60ff82af052542ce1cb838ea16318b4857c39d0c2542b605480b903d142ae3a5867ea1530e5419450a7815e02d401050a58096120421350a3891602f2850c47d03e3068427f41eb83e202940f5509f8a2a11f4259470f8eee1c3a84dc0730902115a28cc5190c25144e2898612888701cc84d442988f6012c2218428a13b011406e844b00c1426e23c8456846708cc10f8020a13317dc26b8604a12f0e943095095873e184a849c58721230b9414b508f84020a4a846c6030a6e422e3b587318ef61cc2253c4a3094e02f2844c5f509a21812843c63106c2182a842c5f70c09420e17a85d2a1030c6c1d58376a0ff0804170824ea0fb131c249907699b3336426484cd1975336665b84d319b141ee83d8c1909a630ea83dc4c9099a307267acce119ea131c662507985ea0a9283bc41d0875) (ReplayFast.packedGroup 6 0xa8478b43b380da01c4037836b04ba0d8c3e8886b01e239bc78c829f1e2d01de44e831b107a48ec1d983b506d620f40368071246e1f4441e839d0f120f4c039806d00c601c4037825d04420b04435859901e2261c4908e6f1e423c6403b844f21cd48ee036807106f21b8c36883030576081489e836310d548e640484e912a148de18182baa46b18b431052278c8e173a7f0c98b12ca02bc050807300de489c4c389210962114424b8fe0a44f1664858517b80da01c40378ea11f8605ac78b464b867a192c3014fc9829e251a78ec07300e245ea75cceb91e3914c629880149e6317dc91a4eb9a44e3cc40b38eb89e3b3c747e45235867a1814325c64b0ee948ce7e7816b1d5d1dde3bb833ca46301b403781d702fd48be036806f02fd3ab60b581611d5948b62db85e8a45702ac08e52298eea180a78ecf1d02d63a9a913c16102c639f2912c1671d813f767af8fdd02ce3b92911c089074a021a31dc04103ea18ea910c06b08de1bea90fc2d30332448a108c1f50421487628184f8a43706941c38158a207037c0d080bc83ff07fc149441f81d6063c01f9103224644cc31f86a7083e090a90cc5272119485e29d9215a116180a909c62b0a3548462938538a41f480405e806f071d48368db857ca4171744904c6470ee1481e8e29084a40b3a140958e6ca407038406a8e82a2a3454403d520180e20b8c05e51ff81ce03ac737477d8c7e1942380c03f0e011a3614f81fb229905460b3818f0efa1a340a851fd807200828fdc2c703ee0a7413d51f9834604728fbc481085947d61d1832aa3e706941c382e307a147c61c390b8a3df0ea41388388856b0ad406b910ca3db1b4437a42dd85ba100a8f1c1e323c50b7616e8522a3d7149429b51e984420ca21b2c3650655479e17290b4a3cb165430951e38a46147c20182dd07f9478629a87290e8918be3178612a3bf1aec3a951dd8daa0c828edc06500d22502117c22f065d476631a8612a3af0e6c30946b98e5a1ae28eac6e30da245128e9c289216547460ee83fca39f18dc1878402a39b1dac302430b80d601a42bf42fd85fa0c2a8e5c3970c2547262de85bb017a470c2548520a38f16f405e51c5a1aa0f628e1c1db039602f24a0c2f5054d244648884e71281470636082a8a37f0a242c651bd85120e228ddc31706f946e60358069236146de3b68744a36b0c0c1fd51b388fa12a405e51b18a4e16028d7c06d01aa02f28d6c037010d1096212916900ad46ae243819b02ae076c27f41bf87aa062c0df51a986ba047267ac195066e042a07cccf5059e07ec013918101ce193c32891050d5e43dc874827d066e44c407c4661859e07ec33051a78b2e1642387c03722190b4603482d10e1d46961d18328a34743e411f46eb866e1bac33f823ca3430cdc07390e90cfe042a1f5c6290c250f7e1ef83eb0c25467e2dd861ca33b13d40e0519b83ea446c87c823ca333011c0d480bca32f14540f743ef87de184a8cac5c10c39464e00b8086a2f716dc2c745e7808e45ea2f0c5e70bc2184a851c1ad07a10b7616e81ad22e11c760d690a28813102438e50a385d6428a8c8c4870859463e89b81c0a31b0c5c1bb518b86660f428c4c16701ed45f623d84268bc70c8436786f307ad177e15c80d5095d0ae62f185df0c250ade15c82b70c250f9e1f38612a2e70434885866ea1ff1bec87f5157a2ae0f428b0c1fb220a1abc11e827d06660dcc1e84f699ed2048c0988fb69ed33c2c0958f68a2bf1224216515d82be03da67ac0c9058e0a7467a51598dfa1b328abc2eb0c39447e05d83d0857f166415e42bb857e184415d511d806a035415b81790109444e06a910ca2130dcc1e983d0a1fb194c02945f18c9617c2876c0d9095d33d60fb802904f6457c0294cd98b320b02330c07b0cc209ea3bec67301ed1dee01a82b922191de6313860a8eef1b5c36646c5818600b415186c48edf447c212409f832e027a362c0650d89196e032865a8ecf010487647658082444a31ec0430c791d8e0c4910884f301a413c476185a645823aeccd919e91d660c4917c8e9f012c8b9474d831245623a5c18921f91d1e233915c8e830b3c88e4057807a015a029c03d00a5015601e805482a3019c0a8423d808208f203fc06500fd09ee034827a82a7019c0a944258086109203dc06500f5108e021842284870104121424180820902088c03f0221043601f810c821f00fc087410b807e042a22ac06b08a901f6032807c84fb01a413e47338ede1d8238ac76f0e291b6e3b786da8e531dbc39946bb8ef61aea34ec7670d3919ce3b386728df71ddc8ab463b8eee18ea37cc6fb0df11b5637d86d48d831bec36047278e521c9a38dc7290e351c2e394870a88131d64204473f8eb21d1a39dc7590e7d1c263ac87088e6b1d6439a46fd8efa1bf2396c77d0e811bbe3be873a8c831bbc32047258dde1d3a391c6ef0e491c5e37787168e231bbc38845318e4614c2390c7230e991a8639186a08e3f1d2c39046998e961a6231fc7790c7d1a6e3bc869a8be31d942f8471d8ec617c237ec75d0be114c6396853089e31c7427846418e3e13c2204c6fd0811005632080148c7f18fc00a463b8c7600520dfc0c7007a06fa874c04121d1441e075803f220d461e1ca832a896b01c425a50b980e242e285ac0712169427e070909e88af01cc22b408d80da)) (q (ReplayFast.packedGroup 6 0x28c79786338c6607ba797cf2f008e0114806ce4d0252382a797c0451c4519fe33f8127025a3c1233fcf2f02463dfa088c2430cfe0442804c0b1014607bc1cf81e89fdb02d405184ac9fc302c405181ef03d20e7c05a8fd9857212ca7ebc7bb09d61eb27eac885037621c27e9c8e70f5206ec45f4fd1877a0e4c1ff4fc989fe18827e2c049008e0f1c1a84fc3866e1e627cdc7c50f5210743d84f7b8092011c1a74f73808e01147d48e4b024e3fda3e8c0b501461f427b8c049008e0f041a44f5385921d9a31ec63d047d3d460c7819121a53d3686883d89e830e5c1c54f2b83ea3c8616a823e806300c406980609e3b429c2164f1b8c52467a78cc0851e2f0e643094f0b83320b5c1dc4f07807e065c3364f01a38a181a77dc0bd23860364767c3a503053b2e2fa8d8b0bea139c6aa4ec7808e01140f181429d871dac75ac7310a693a8e293852d1add3a6e1c9861292cb16e430e495f8be6180245ec639215d22ae1af860a914f149c29a489386ae47d2446c3c12469221e2f6860291071844306913e90f3067c900486f8c2205f2432d1a723ce162a430c52723c215ea422c5a50a5a15ea420c037011920f603980710b21209e3948754902f149c409c537101b477439c4809a346015a3f0c3a90c3d1f761518ecc8fb31b8c1bc47d5892a173a319c6330c151f462ec84b28e271c4c3e4c7c30fe6139c3f547b983c6100a3cbc5951e391e4e105913c889f3cbc78d81631cf501de915836d00ee113c3cb87b9102620ac3c9878d09ca20ba3c9c82b06c620341b5879300de1f54078814f1df6041441347b986061ee23e1c4ef09d224023dcc39d00da01c416082bb0b32167c10283630f72180c3b587310d9e44f4432921110c11ee62f585f71082223489e87af8a6e1e8e39a86d28f2f0db403b886f0bee1e5c3b586028f2f113c40b886f0f2e1f84367836b06c61e8c422879d862a03c41914797873a1e26036806f0301113e1b680772456113c3c4886e8f1b0e7c036806f10791e262fb807300e20dac1b187a3108a0c5438987e101e20c8c36690bd1156229c268810509823c0478584e11d851c4e036806f073e0602227c36d00ee48ac3c6839f245e0774227888709ca220a227c36b06c60e7c91783f307ca0774389806d00e2113c3c4825b0f2e0a8c74883371d8d1e5e7cc833720411e260368071206a0a8c76745b38b661c84336444f86d60d8c1cf922f07e60f940ee871300e2113c12d8808889f113c3c486d5227a13ac42947898eea426427587ae889f01cc038829b0032007c11a91a704a60e7c91781dd07ca113c4824713853601cc036801900e2007c139878906ea3a8c38988bc8f1309cc14d8073003201c400f89650f121c4e11a91a7112621943e4895f227a1c4c84c478d86c60dac14d836d00ee48ac039806d003201c400f806f0f2e0fcc1f2878d0f8609cc3ce87b912ca1e2412982351d4e469c03c89148f7301b40a783750f7239f414f8f528f3b09cc14d807300da0064038801f10821e7444980f1234e3b0c11a888d06ea082c45e47c387ca0fcc03680710f8621043ce80f11cee01e443c47c380da01c403787c3029e3ad43dc8e7705461f423dcc7b901e2216a3e8c7d11e9a3ce419b82531e811f0e7508f731fae3f6419b82a31faa094c7e8478d80da01c403787dd0fb20c6c3c687c306fa3a847eb86e3054621ae368913c8f870a6c039801900e2007c139896510061e248d382348f1b1e3403980710fde1344082886b04e60dd440191a70f8521ae0388f9c8f871f6414d806d003201c400f82350ff6082c45e900c8f2f0dac1b1836d00ee48ac03980710f2e1f743ec878d0bee0c6c3e1886b04e60dd440191a70ff6082c89e86cd0dae0cf408287ee90d71e34038886b1e563c040948f5090d71e34038886b1ef604947f6486b824204bc7ce47c380e601c403787c3234e200c1398f731e2e04847e147c38fb20a6c00c801f00de08d43fd820b1e263efc0908f708f2f0dac00c8363053648ac039806d00e2007c037889d04e621ac7618ecb1d163a6c09087c90f2e469c11a87c304163a72435c36b06c6053c42d814f00322274139829b00e601b4038801f10d61ee48d380f1046a24f41058ed99e4e058c7394ecb853e0a840b58fc504ba3efa761c06d00de39bc14f82a11e3209747894ea79d163a7c19b8ea69d6b01b40388ecb02ce3d22751c2a1053a3b624bac76b0d9e44f24b2c06d00de0a8414e8ea2917b3b0c14f9010913b01c48bd889d02c6059c795489da2f601b40388e7702c23ad2435cfc9100520f60ee817e889f01cc0388887126a113c4af4809a01a3e2c19b90088fa31f4440483e51e0d202677d8e6d02c63bf23e8cf0106ea3bea1dac5fd218d01de45e8077076a20240a78950889f09cc228903f1f360cdc81143b5873e48bc0ee896509ca25421d9c52704e611442c0407780da01bc03b8809073e0d8c435844f076a20f41d9807300da01c40378789041625d48d3898704e63a841518fd68f1301b4038806f1d3a3f4414f8fd2889f0d8c435839f113a0c6c039801900e2007c102825d226244f41d4862d0d9a0ffc89781dd06fa113c41e823504e6469c4c3444f873e01b403882c10b3a3f844a843b5873e01b4038806f05760ece1f9817e80ef01dc1d9806d00e201bc1b583630fa221ac0788e6f1e26) (ReplayFast.packedGroup 6 0x5e488880c51bc50d8605880a303ce0d844a68807029e22ea0a8c611008a012c0238e0d01ce028c00b8373072e3c646f1802b02a1464e0589192a3c3011402580471c1a02c40ca818f1ca2386c8c9c175070605628c7c0172475182602380450c12145c0a187ce8acb10c405a80a3095e155c022804b008e3834811918f1c4a04848c780450096011c21880171cb6050c26687cf0aca10428c7c0450096011c70685151cba12e472d5023808a012c0238e0d1ec2396a21fc601232610fa7b0c4b91ebb131c266863312c5390e14f82a11c8609747164f598c1a02d405191e1095d3d5619b874a9e8f049c7a1d18f00a53cfe327805280ff0a8c03f43f5892a37e21f7c3f507dd3c3e1d281e69e1307d411e4dff84e642026f7c0b102ba207e1cc81568f0f138449146678bea18122abcf61008e155c6f784371e1e207c6f784bd08623d742ab866723ba10dc6ff84f30162028c7ac8787247a047c0938f6d04c63cdc0f38f3f0a320e940bc882505463a126ffc0491e8d37be02580491e86012c0238f091eba012c7aa8557009637bc0958f649bdf0b242ab80c9103e065c33386ab06720cd46f784b90f620dbc1b3893121be21526f7c04b1ec91e1e239803b032e12f43c3800381920b2437d87010c9e000c02946679eba10c40248045002e199c1374557903e10c405a80a30096011c0228df51bd212f42578045009237bc0258df5002e17642088dff0aae4912497c431016a028c25989290b96134c4978930857302d40518047008a3db4259902305720fc40a14f6d8c72184c1f8851e9ebb01147ae82691be53d767ae843704d23d7a7aec04b04d23d727b0c04b23ce3db47b051e7809601148f38df4a48b151c4964e4b8096392c921d243086e10d482d5243a0aa10e4829524183f61d9a91fc2130a6610423d1c7a30a75443e167910ea347468c257523d816a028c38684aea0a341741349050a47722543094e4b809601147248e4d0866392a915c0a3016a12bc00b91a2a3c3028c00b92230112429e2ce86129fdb17dc7e1d12b21913d9e3b586cf21913d8e0258049205a429c8154dfda03610e480c481f9bfa012c0228df5103e3d867b184391ec9207e022804b1bfa37d47b380471e1210c405a80a3002e207c28a8f65028604ac91d8f61244648aa7b0c04b1e3e3ccc0bd91e11cfd207e40f8dfd091e10c405a80a30c66258c259855f12b63d8426689289ec318cc4b185f30c021dc4384843a9bfb37f42188f611fda3db621b8f6b886a3daa7b0c4311bfa10dc21a8f6d1ed6012c0248047008a14547a38f0f1e6e050c0938f9b0aaa186c7b083511f8548ee05a80b1014605740ab839924570ae425751e182c61e2a6fec0451bfa10c48f0922b204637ea915c045008e37a49158ded246a37ea91bc6fd0ed148d609484bb0f6148ae28a91e79bf610cc6fc51e1808a37f40238de9103e47846f68dfb086612ec6fc8515125147860228047035e050a40fc431016a028c0228501122e207c2568df88e071c0c89090ab2246002408651938e161dca7abc2d322c53d1631b8e9a9e7b1b3c193481fa326245c21880171fda10440248f450162028c299853f1e7a00a40fa881f0536084c34e869b0d8e19441348f5701920b2417c805307a606ec08f81ef1e69207e0518017221a3a0c40f82a304d23d5a40fc4eb103d464e48b8431016a028c8f0804b122e10c405a80a3086e464a8f0c4ad20b547762188feca32712b48294fcb8146464a754cea91f96059c75d4ea982d605847544917892612642188017122e468e2b38410a33f17b425f517b824e3c3a89fc04b008e3e040918f32a06b18cc81a84d3098e24c281ad035008a012c72d51318092012c0228e3305aa0b4c72f861b1ca1439e1f281ee9ea707d47a9470d802e166c20844558e1a115281ac433016a02c427f90348b6701240228e37007639ac81f82d50b65386636783209bd7149429a4ddb9bb237b46ea81631bd537666ec8ddb02ce38626ecc16b02c23762869c20b0a75225629e8410884b225444240138026001421250d1873a0c24201492f8ada24ba70bc5471c2d225624c8894a18f040407e91009fab167c85847638b3e184a319d011218e1d8c31990350ef20db41af8fd4a06b012c0228e69086a41ba7eac0b1014607bc02380450ac215b47e9903521a2384c7138fd5020a0cdc72a861b207e24b2868c04b008e10d47d9812720053f4e3dd84990f9518ce2b89011218e02c405180470f5218cc1b6835f03de3f4c4398f85020a2372863d0c7008e01141b78146a18f15c481145e3862a178a853c04b0092011421984391c6542668ac83208ec71de41b78762a0eb20348f5503f8096011473585471cb5401602580471f7241ac19b854720ca186c83a4763a0421de405a80b10146012c0248047008a07bc2b8826904c615842b684b3204639947dc902f20d64074802904f024e3f4c164877f0f8a106c3b150358092011c0228e371f2e049c7f24eff8092011c02290351c0e04c477f50358092011409581251bdd408e81190351252135446e50358996133c47350238f761ea426387b0a0430db43bc501186de1de27bfc04b008e01147348e1509763972797c5710fa118ce05880a3008e047c7979011025604cc3198f7ea0233cbc08f80b10146011c7d581270c663fe2797c11f0162))) (q (q (ReplayFast.packedGroup 6 0x38dc19b8e55083e10c4315851b0c36012c0eb85551f35107e0a8809105a2114c2ab80e702f201147328467083e02d405880a303da10942ef85e50e0212f40f88f7e8bcb01141688e650bca065c0849035125117960a8809105a20114732855701ce05e4233841f0bbe02c405181ed084a07bc229803b2222065c81a835d1109114e02480451c6e0b2422945df808a0344229c2691c89109603280671bce05cc70f441f8092011471b803b07e60f947228e550592034419b819522221dfc1ad878085a310c405a80a30aae02440bc84ad0162028c02280170a2a39a425e87b103ae1fb40ab8e1f02ce021c6f34179808a155c0908e27023e012471b8151012210c405880a308a639940bc81ef20120fdc1f28e55066e184c2188049008e1c341a8842482f310c42ab8151008a0484713801702f20fdc1f8923a82f310c404880450aae054408f81211c4e114c73280b10146005c0f38179112a44a20bcc15f08ce01240228e3701ce02cc058803b003a05e40ba83a50732379c70f829300ca00ac062818f1c7e0b3c0fd82d1083e462c72a4453808a02c40518443247a398c7f085150a3239a47b684bd03ce05d43c38e1e82a3155c022815108a6048c0928e4c88a7024402380451c1610dc7d541519c9605440488431016a028c0238045095a114c28a8e4d028e393c25b87b088a7011402381511c1602440a08e23246a3932108d23d016a028c00b84ad095e488c8ec415182a2031c06480c1012210d42188453208a3b5c1088fee88a710c405a80a308a6179425744538862024421a815101823b8c2ab80471f52039c0249027004e097c80a81f50146005c208910d070a14cc14d867708131a8410941518aae009c0298e4b02a2024421b80471f56024421b8045012210c402381471fc2145482e8361897a1ec20a8c64f221619442ab8027012210dc0248047008a00ec0a0877f06c23fe47d5902908861d640c480e720b211b4202815086c301142ab804702821dfc327910b0ca2024421a8027009200ec7fb8fa9204e1d640c480e7021a105420c815182a218fa19cc197047312f4086415184721bea07cd0d50c0d02460488557008e012c19c8fa7024603e40228431248641540a38fe10a2a054482b4339812210c405a80a30096005c1348339209a10e48d1904a867310c407c85570122009c19c812301ce0d841088f632302194487b83858146005c8ae808686c30ce409180270862012c9158f632302194434d82631bfa0d8477684391ddd0d860fa8017054648fa19cc0c9004e012c21880471f6610e40988fb100a6195c36582111d2a011c02580491f2a0b2405a80a3002e12bc20885cb0a7e0bec1518f8e842302d405180172446177a03dc2a303ea0b24362807b07a6197c34e86a7042208f418e833306e101ee151807a866b0bd41ed40f9809603e47fa833504d23fc219ac5570096011c07c8f8101ce01247f18091227e02c48c082c90c9e1abc8858cf51ff60cd40af83391d763aa490d81591fd20dcc34643398aae024407c8361066b012c0238f8101ce44fc02486711fc503e6048804b008e0e1407c8335067206247d884391f650ce60488557025a031c013804b0092011c19c902b1f62412c07391810c9e3d1c88585010e9a3d8483543398122155c09680c7004e245c7a1433581f202440638557004e012c0238335122e09a43048fa6866b0e14025826920a503e62ab816b02be012c0518047002e03e40438e9481f3057c2ab816b0096028c024801701f2021c76440f98312155c073815f012219340b0816b025a031c013804b00763f2c77082691db619bc8c0874b22c6193c3288339066a3b9c90d8ed100d203e413c86fb08a614bc204466f80960b2416982cf2092486c81b464d82be012c0518017010e3aa2304c1891e8d145e2fa864d097d0e0e05980b107060f421c2c04b008e0e140c481871eea37bc1c28189008e012c0c68fb50122155c096804508624774289851702863d642b2c1830f150e1621880b5014612b40488557025a031c013838521fa1a5a1c2c5010122155c09680c70162012c02480470382057c0b583611d923aa474a81590a2e0e0c1c28ee723423b4228bc55701220d840b5812d086248f4023804b1d2a01142898ef102860544777436182be3f2a0a8c4b90f61024602580450aae39240a880911cb509e603481fb0c7d0246022804b008e383409280b10122378c13c8e1b02ae05cc1584279808a012c0238e0d024a02446f180a3002e021c022804b008e383409280e7031e043433d90f70d1602446f180b502be03dc0a9802f1c5a115c72b84e11cba09e4158c1430f6109e6051877b016a02c40bc86130a2e13fa048c0450096011c70680e70122386c0c791732261024601580450096011c70680e7009238cc058815702ba057c07b866f0ce6442c32f8cf5021a3944048838700f6390c71d41518aae011402580471c1a392421890230aca396472d81250972133472e86090a46463c0a88e5104f237bc70d4279808a012c0238e0d01ce01247198cf50cf643dc1b0912705a6028c00b91311bc6447404282b11c5a0a6c71d81f504f144c6015918886c3011402580471c1a039c0af817901ee00ac6f14151a3c20fc4022804b008e383407380b3016200ec8c98e1b00ce05441e883332262186c72f836108d6) (ReplayFast.packedGroup 6 0x3b8e0f1851e9dc3082c76dc31506413b5e01a80869da30bbc15e447988f2146a764c3c70c413b0e03d88e69d830c548a04ebb8bb21872757c1b7036628ca74dc6070ed61b3c8a28323062a300274acdad099236226ebcdd70c0939ae2f785808fa71f4c5534e63836e267272bc3590691393e26984cd1b25392e1d592069c93189c3104e4380f623da45fc07b117d23ce03d88f29c7f0ea419d4e3b835e0f6270ac6310c25383e8a986048ea31cb43a84e058bee180a700c1c7017937f6315861c85fb0bf42f441518a5a17cc0a84df7890a1a8a3f0c5a30fc117962f985e5108937be07084b29bc71b4419340f981f20f6a6ebcf3d0ed5259686a8602925f18d429045658aca052248bd1bb219a44f244ac41d0a91221639987450b0121967b390849097066c05e4825861213e2400c6e121011fe603d884a8fa706d44f747d180be050a3ddc20105c20a623dac041243d1e1e0638df68f0311a490e46eb85a61baa212c599084901fe016807e84f3010413c477f8c2221923acc63721a10d961cd83648e9b0364911463b8c5a18ea3a4c5970b151cae0d3815c85a30b8c16847238c522592386c1a702ad1b16313861e8d430b84847469d89ca13ac47f469780ca01a440087d30ce21fe2346c67b115d1a2e2a380128cf7019c03491ba8cf3122c17280bc8cef082c15446738ce620cc2cb88368ce7167c2cc896a8ce346e410591c10e9119be24785228cbf216427388508ca346e4326c7450e52229a31ec3bd0c3d18ee1e0861e8c130e541c445e5a36e18122efc1271ead172e2e992090c0d16ce87d80548acb052c08d455781b2022a28cc48505ca16242e44013802618f2229c62b0c41030622992251f9d009601280c08a2707d4169823c89f318dc2f444e183ae045a25ac20109690306060915100a512b61d28635214d109614482bc87071a6c35242b980661134030421183d222f40f341bf8be605e62928ec30c0505d62928151a46e180a048c5471e4101ee05a80a3008e10c42ab809102a205e415c8437086a3ee42568047009205e4048855702a20ae421b8f970862011421a8fb904d23e8c1088e99018248f401381751f761454315851302863e14131816b025a06fc7c8842509f23ebc03d835f070505d62188047057210dc02284351f72084474c84f302ea050c7c2851f02d604b4307856482eb10c415c8437008e10d47dc923d09e63db40248f9704d23e8c1088e990182110c7db80270162028c28c82631f220a8c2d981e702be0e940ba807b104a3ddc2b0841d09c224fa2d9c04700920ae421b8f97086210d47dc82691f460b241088e990182110c7db846d00d600ec08f91810c9e1bec0c98def1eed0ae60238045086202c40518e1308663844221923d042209a47078dd71c1216cc2e582b91c2a12dc2ef89310c62147c30982631c0a0a8c412836f1e1d177e02380451c2602c426c87b11246050c27081d702ae38022e5c047008a384c28a85130286380c131812f02d638143c582a3074a1e3a2d9c92f096e3d721c2c6a5047d0d86878823e85a30e0485a42b1866647ca0bcc55701ce0544048804902f210dc21a8123056240bc134904f01924604164864f22164414131901d233607d411f8339200a41ca158c55702f2048c0238045070a050c3d8809108321074158855701ce05e40918045008e0e140a1836105a21dfc218843702a2012401d8211247a144c2d98ec11fca03041348ff323020b2432791050df6042412045b3824637bc27cc045008e050c0bd878b08a705ac0b08eae884b0114023814301623a6c1cf81590f3e1e2c3da814f24650b46218844304220b421c2c557056214542808431012205e409180e708860844168819708e612f419c86830e4613e2168c0910aae009c21b8151009240c477c907120a2019420291810c9e18ec131901e8563155c0bc8123012205441588385097a0b443d8438581220ac41c28179086e155c091843501ce05440248047008a18cc3e78143035e144439586f9084a114c817836b11ae09a482791810c9e442c67a83d888a710c405a80a31fb110960d780b101460fc446b81ed07b20e6445d83ab06ba226a1c2c9630c6612f449442b1886202d405184ad012205e421a8437016a02c415884bd09fe41ca158c55702f2048c0488435004e10dc0738047008a24a43d8860702861dcc0d787270a220ce4276867882f3155c0bc8125012212ec0a882b10f620e140eb87ed09d2248a1c2c92909a60b461b789308563049425d8047008a0ac20bcc091008e01140bc82d102860e1420c87b0870b05e40228557008e0b440a1877f1c4e05442188385008a011c0a18e65122e1eec20fc62b0a450e160c48049008a38dc05a80a3007609a472282c9019a19ac34c838509661f442e585b2870b02c402285010382057c0b081571c3d0b460bc81510122155c02282d11cca119c22984250bbe0e140ca841f1ca90e1607380450076042c888867b00ca000487b83851bcd107e20f80450162063c70f8fc502b9107e212804501220b44732841f02f2119c05887990f0218ac0eb86090a36055c722861b1c3e063c2f24425808a02441688e65083e119c0248e3701620cdc72a862b0a36186c21281571c3e019c304818f0bca3912304c26902a117960228e6b01a217342d9442582f2011416880910092)) (q (ReplayFast.packedGroup 6 0x3d0e50d9223238236c25e5ca1b24aa2f2a50dc4e514353c3e1ac8e198c6e3d0a50dca1b0aef0e641e38e190aed3be610583990aee414477c8271030601d433b91730d7a17bc29c4e958416426250dca1b24b613ac5aa925704163a54293925e9d2b495c6248e951e1d497e84c8c2a9437495450d525d85ea420c28683daa48f082c18a9246a4b7488c5f05259862a45ca92bc5f50bee30e292ac399065e098c19545398e5214e2929c217044e0082928c36b239d493e35d86f28c9b193491e4f678bee3d9a926c2710b4615f2845c60121164842925c1bb1c4e048c7c250d587b2435484451dd8e721cc437c875307ae47742e8524989ce353284cc3152131491e2fe91591db5488e10f83990c4e488c3095245862a17f4399521d84164872921c14d02f948fe2758b54a2e7082c8b9523d8a4e15f26f1c20b1bc60aa291dc2f522cf459c2e9523585ea420c8f383d6a467209c2e951eda1ae47b419146858d9e1a12915c48b0c41489e2758d0aa44b2d747708c32a44715b42d0521f837626b290ec31520e948562d08612a1fb17d487e520d89e61302903c4990b95479e32386f6a3c3122c27f51dd8b460ea436244f589ea288a8e6c36723e947062738d6ca227444c8dbc0370301468e17a85d0a3430ef41c55189873246228c9c36b0295463e0dd83daa313338c00d911382fa444c0c0518585ea19128c0d20d0c0545ce8c28320a2bb17cc296923712bd454e11b913f862a17dc19d50fd8a5a16947b150fb80f61ea2145c06f003e338a10fc40f08160e641458789065e087c01090cf80f6236427588e6a0f7433c3878180a0e313245dc46a38d46120c2429036a0d314b42d2857c972317dc2fa8b90a0cf13ac5e9501f89ca2eea4e1d01f138613445ec425d87fa09741ff501f89ae13244df428b8516400650d8bca9fff0e648a0838b1b93067c0be4a1b89d613945e442a79366132c5b6428b85160e64665862d054d14f6037807107190a2e1cc828b0c4e0a9e29e86128517102c1cc83eb05160a9c50d8be113f7135c26484d313f5286e2bb831d07a60dc4255905b09d6139487d8d60854f0e64145845b08160fac1e984ab063a15dc5f083710d2a30ec82c905b0c0a11743b69071054e2d5a34ac69509a2136468b469593fe133450d45778732414c7f88155022d0a2e2058577203e2f841cc828b0d2a15dc1f58fff0bee44c25bec0a909fd1a561cc90531df205540c184ff01521c3a2bbc28b09e60e641f5840b202a44fc0a6815509fe02a424584870e1e060c77c915d071209c425a855517c230ec2bb907b062a45cc3018dc916fa1db415345779876423c34a90850aee1dac83887190b4a138c6d545778aee3d9a77cc3c71fe20e2409e8ef885170e64205828b22a644fc8fc80d30e1e060c0d79001203f2f8427590fca0030e641f5900107520e2431282710b462f84303876b0e86407c2be85eb1ffd40065f0920722613ffe302876d09d613946b08b55054f0bd41534ffd9ffa419c28790009ffb14142818ffc9b973ffc832850720d10a2e1cc8789081e102c761901522a645741c5838902aa47e413880210516034c05e908f0c4a0c542d185c50d2a45cc6e58d91099a34c28b9c15117c11a568b9857d0a5a1a528b9c7450eda42145f0515d88160e64761840f07520f2c5f08c3b211e0c5489f811d00de0e1c01080d30e1e060c0d783d90de61bd436786db1db60cec11b82050405034e0e9818301a6050a8a9c399078e386670c8388a2a317dc2fa8c08a28b0ef41fe514182fa060406a81eea27f0e640c08ce3219e006c886513189d61394615512785ea0f5a88ec2e50c3d30ee2fa85f718753fc61e38ff106a14336306861e944f289c2738a0c8d2b43346d541c181ee1a540e051118c5a0ef431043eb8b360faa87ec4c909a6341287dc4991a0d43de2758d4aa1b713ac6b050d38b3618ba868c771092a489a866c4e71acd42d65b790a789ce2d5a153c3990d7a1bd41eb83db075206bc1c4818304e201d4153508f988642362738c2c9bc7378c35e50719b5e139c6b55053878e0e2a828c3c70711412e2d185d0a08b434c4139082a06f189c30e503585ea082c2f14e19896a4592406d08d0ed617bc70c45ed8bda2032811d015203f13ac2728d5ea02b36b42738d68a0132c843ce89b0a00b315c3ce8a3e9fef16748e54f6d9eda3fda7fdc4eb1a1d3db62768f6c9fef35a42778aec9feb13242698d1c9fe713ac2728d5a97c32f8427384e51ad92f866d884eb1ac52f2e5e584e717c13fc625a838899c70e3c1c582e30529332e7f88ccb09ce338a7f8c4e509d633226b2cd6509ce36a27f7cce509ca33ba7f4c4cd1b1d3f9684586009fc713ac5754fe18a5a3d8a7ecc24b06a13f3e0828fa695e33f3c56784eb15e13f3e27784ed1ad93e6e7cd8fcb89d613b45634aa59f96332c2778aa49f9713ac2768a9e9f6b167431491ca9f3735942778ae894e33e6c5e584ef14e13e6e27584ed14d53e3e5e684ef14e520962ce88248c8b19143014f75a42a229a23cc4790d453db62728ae29ecf0c543af91cc9ec7107426686050ee21cec2a44f6184163d7629285f321193d6618a85fb0df93d1e1d490da9e870c3c1fd4f3d816e079a790c20b1d833b048424f0f84160c548a086049df312d41a54ef184964592773c48f0b4617a201ac0350119) (ReplayFast.packedGroup 6 0x16dc2c640b391f605e40258047037a02cc31986270ef213cc310861d0e96258c3a5863300f605e41fb85070f4a04142b887a88f4b011c7978fb88e9702c405190e6816706f43a58315066601ec0bc80b50162011c3d280b31c861ea40828fab1e620dc41d4862d1f9102ce0bc87a5037a02cc0828fd68f4b132426587ce816706f4199807b016a02cc051804b0092011c0228017003a3ecc7098f971f560dc41e9862d04c6158c2b782691f223e8c01481f50592032402b864f0cae4414365809105f23ef414d8bf7054617241498e990b0e3c623a5c1bd0bfa0ccc0bc80b50162011c3fc8795099604147d5857110d20dc484487690dae13fc3a5479f8b3a42c23a5c62d0c4244441d4884306360cf2393c0c900ad06f605a80b109fe06f21d6c3591ee106f60de8fd702f2132c05880a30e4e0eb441f888d108e07bc0dd83f68e4f1c9c888888d10d91c9e0bc84cb0162028c023804503de45ea1fbc04b008e1e7a1d6c17909961c9c05880a30096011c02283ad07ee07bc938874b11ae06ec3cfcf85097a400a3a5c5f521c50fde02380450c5a2234310889b07ca17d493890e2875b39241d483ad06da0d7c43843ad862e05e405880a3008e01141e991ed03de492a0dec1790162028c31983f70f9e1e543cc84c90cce22347e2876b0eea07bc3d2879f0d9e1be40de913d0092011c7bf90311f76401c3a5919b075a0f5a1fbc1790162028c02384cb12523dfc7dd8127200e07bc1fb83e50c4123ee47d817892c712e425b85051f0124a6025804712511c9e025804720aa12f47d54511875625520dec7750df21dcc39381bd0a2203441ed476f88ea07d43b7495b816a02cc2cc859d0b91255618b837891f713ac47d4929a0ae3eb425d905c82f305e449448e7a412180a0bcc17912b601ec2b188e682f33b0c4b185f500f6239c2b5817912a94aa618b86fc82f33b0c0bc8962a54f011c02281468efb1df402b4ec38ae23b0a8e4c6290c3d0cee18d83ab067546f61cb91bca37f16648df51458c5a45126fbc629239110962c48df681870e5c212407f818601fa952c6272549431e01f90c69ea3061c7a851e38c72478a8b0c2cf22c1027e01f809e8e0700fc381476f8a8e1dbc04846a98d5219540298005047d4a9630e82eb0c4147a61d091e8a547171c30f52a181ba017c257529f8c56182a94ec3a10c254a6e27e8520a533067c175851b1893038489d4c339892139c619529783ca4a3a8e2d1c50c054a5618b929381e243828e3c5bb238d4a462778c32a2070b7c881528f878a0f0c05e528d8c560f0c30f82df11054a2e0f283fea28b0e4c8a252899ebe39340918faaa50f00dc0bd52858b1a1a842aa52839a5a139469b528184e64632704c12d0242382293fc245040549f6273895091bf134426c88dea4f70e7c0ee8182a073066c0ae500d833e05ea711c1d70a3e1cac0bd42a584e60a92153c2a7170119fe33f900d1c450a2e1458b60a0670e648ec5013853a0f5a807d00f192e139c642500f89ca13ac641500ba27a0a748c64edf80de01c41c747dda0661f748054ed580e60082762cec520723b7c15090129d8b3b1414e82a31da93b16762829f201d49e61398376a4ef068c08b5275834a05728bdd2711e6e45ec6fd527386120b12938ce271c2604b47c24e278242048c7134b13974e2c4a7cec34f069627ee0d481168d2b27ec34a4bf79f223e7414e8fa2974f2e9c1398bf6a4df0e8c197526d83560522001c041000549969329140838f060c0c081c702b949ae72680251dc949a624a9076a4cf186c0d583489c0302a405c81ee83a7074c7005265834205f25fec317062a2ff2931d1c3017a3b3e0408ecea4c30a242cc92558b22163488ec48508ad22f62cc88bc9fe32d8c5a384cf13513a560d7852298c317dc74a4301a3f2050a069c21f0732034c31c8613060216823d1c7a306411a1e60889f3020a337a069c0d3223a1a1c7f892550c0e1dac39886cf18c1497e5a184e7168d489668784e71a5131864538c60a42b3c8460d511d8d0e034c92a911ca3132eec2738bb6a23b3fc45c88f7517a143ce5ae84e716e940f65bb84e716bd3d0e8fc817c883f0f6c0d7841e98c33d0c273922497cf2fa42738bd297a32f442738be69493060c387c0d90e1d28c631888aa942f28c42738a168bab370c2738d7e8517139c5bc40d3a4aa1a1c10f83990c56184c069839907120a2c10f862b2392188430f829509f6175400e911c81a7087c1e383cb023a0e642b6862b0c26485422d861b23120e1c52481d70286034c879818294930dc47d5905f20b240f42bc8c611b4a0414524525b83ae148a90ac62b0a36175430e50ef8a36148c27d91c28d0f0e6410f838b8c564852180c21f0f1a18e40ee839907160ef41c483ff0602178414a90ef003a1a1a911c1051f553d0e7a18be69fe30e2c10f863507320a2c7f88fc51d9247242709222912b169444a438b87320f2c0aa838aa44746cc29151c9879216f430f51c189f6188a88ed1c30a45405631591c90c39286e1e4911d0711087e10f8a1b202a35928b9ca3309a2363a846c4c909ae287280ac21f14363fca7a1cc491e422dd277cc4e5247d2f2e1d48f309437286c5e590148bdb17b429b4bcb943642d47a1852722e62f2c7a1852714363be461d8e95211945ce5e58a1b1b063be42fa8e951885)))) (q (q (q (ReplayFast.packedGroup 6 0x39ec02a83450686194c73a87b51cf9017602e8f37027704f473d405d8276017440c8e8280bb04fc023846708ca11ac73f8e811d123eb402e855306953cde0a583451cea375408f83330126118c742814b068639f440c8e8308ce10e473f8059085e193c2a18f369033044c7c180dd10313e0e0898047023e0ccc7428f831baa052c1a28e7521f24b7e73f844722f93cde8828f36a1f3024c04e8463086e11b423a8e811d1201cc05e82e51cee07ec11e90f900b10176231807308ce11a42358e7f1d0e3a24213805d0e394b6673d83451ce942860fa82c908ce010c068848b090a3a1c740806b214239c40c6912322424b5496f50a180d6119c02192d525b21c1489090f1224608f40cb8333214239b2166d2d51cf2034401480570c9e1bfc1668e89091612147438e8125bf48bc31952dd853a39da96dc11d1cd94b6631992db1cda067496c52db89763a1296cc13b022d4b5e065805684cf39e41338e7aa5ab10cc74252d3853a0bea920c3451cf548be25b8e84a353044c1a64f3f80d24902671ce7723e639ba390c2410eca44140008f3e8d870984168c0d105aa10d434541f3859201043b3866d1ea61b0c0f981fb0e4239cc14d8e770b620b448f890b90aea338a130cdd504c239ea404c001001620228b1ce6d240a458a388c3990305127e8598e7a859b39e416680d1086a1a2c73a849f0943094c73d449f9cf210d42e6846701a239cc01480570cb21c4424f84eb0941467612d8e7aa26b39ec09f8dd5218310dc74250b3a166045473850b3830e47e473750998c363a227c6c26d1cf53e0e09f8e7a8ddb47544aa41c38dda0f540c581c29dfb0e041d290b89d4b13a46ad4e93a21a05ea227cea5089d140e7c185031f0d3a3e095813102663bf228ec0c722690a861cb851c853f0a7c150829d1d250a7e747829f1f193efe5148f1f89ce283a087c1890976043a78dc4fb1e351a7e33a869e8e03063c855868f0d3204348ce815280231c0438180110845147685981a50711073e0e7851c9d43073c28f4dd982623762469d253065922d629385f7213120660a591a902851f8e3f18818913b09cc17a86f0900b01b4037817b100a20e444e48a1a10a430484047e38fc6234c46388c3114209cc039806d00e201bc03c8ed31d4211440a788b48183030478f4f5b91ca236e27388da926b2434273893c920b24d448284e5120124d627384eb12693d161d187888ff724f427487fa9e770a8414f8f3a9dbf0e4c76f4f2780e601c42c94f1584e61bc2789c1231eb51dde2fe81050eed3b6676c8f129d633ac47df81671e4d3ace1d2922e9d5301c403790b29c57059c7594de19d523c526efc59b1e8937766ef8e2b1bba0a746f04e2b853e0a847154df988be37e2968c0ad01561c4c1e852cf84e61f728dac07100de0f1c1c84e39803210421c6c07100de0e32714c39d236901de038806f06b201dc1c6c39307190e3e038806f072a0e3a41cc839130609cc45c4ddf9bbe38a41518e38a34b08848d2462f8b3a18ba7f2c5f5192f3f944534a939526325c2768a90952713a42728a92a59b01c403991a681af0a241cb80c30586035c0434319863203bc19141fd83ea07f4190512b8bee44ac76d52cb8bde0c82964c1dd0a3d4b1e87a8534a58b0b2411f47ef8f861fba8e2c5f7238905160a1826d02894b0e25492bea32707548c952c181ae060a95fc1e10a454af618b92bb84e60df295cc5990b19460629685a523014ade1b18e18a56b068488852b38b7e1632958c5550ac6109a768c3ab21020f5c1388ed0a55f0f1c956d05324ee0d42955c1ab022d49c6316839d078246d2928d2510e6a229a928c5f70ee2180a925c3bd07f548ce3078620a4571f841eb5019841617b2717ce2f086e4062904c01b082147b6064911aa2df16fc31d51038916440a8adc4310d294556919853aa29f00f401f80431c1905fe308817e9f8f0e641c442f985f2446a0e0c4e71581039e073818903813a968a78fc71d4901fe277807e8b6b16d42c54c4980e20b94624474d82f61d340be514f82d63a9274fc16b02c23a7a79bc2d304811a2e23a868a9e6748ac2e44f2985ca0a62378d08107561bc2792c51b01c2147a78acf151cfd3ade75b8e749e3f3a1479281631e6d3c5679981631e3d3ade78a81631e513a9675b81611d493f1e0b38fc68d93239c2e941c383861a64364511589ce295a873c0eb02a5438e1cf817e85f3455417c505d8bc2038c25750578bee17d460c5031814a02e42574e098c72052c28f814306b606ac08e437986360de26f8c1ab02350fde1fb8e091be109e6167827895032a042738a7ca00f062488a810a9ffb0e942cc8e149faf2bac4cd81bb15513f1631885229b973ff46e54fbba28206740be4fad890210ba7bfc5970b190e1601f8041067d09e613c83849e5f0aec78cc03104dd3c0e2ce914e901b06a408d45ed901a17ac2f6480d901a180a761c4e516a92fde0ea839f24a100e601c823492c70e5419744838906115a494c495104f173c4138534839b07341df83f886530e6c19448fb8daa44f2438c35306550ca61a9832890db0e74184863707fd211e0b988438336056224fc0d1093d20fe01e915a8f4b306c2728c1c8e97037402281ad22dd0b8603882e1017918ce236840508450fb62c5829687c30fb41f0861287ef04b40938f02837b) (ReplayFast.packedGroup 6 0xb247c68dd525ce003c1688057086a119c74480130a86064c73b807105ca02f40238e6d05f6108c03587831d0215bc28c4423807a1bec891883f0cd2193c353800500b2041411e42fb832a118c73e4193a33a39d47c68dd504860b44744841300ae0bec73e82eb0846118c736919900de39bc0c990f888c7065c87c4423a33a39d40fd806908ce3e346ea843504860b24973803d001e1bec89186690c9e1a9c02c823d023e041421142fba33a39d40fd806908ce3e346ea843504860b24973803d001e0bec37d91230c9e1a9c02c823d023e0cdc211c1171cd90bee7c68dd5086a090c8ce8e7505924b9c00781951cda0bec11e91050c9e0164202c11f022d0bee0ca8e6d0666127a129c2531cf50b3614d82fa858f0b1c969425384a6065c7364261886a4b5a0c6c11f0235015e73f8e7500ae39cc1668e8905a24b8a02bc2c9008612dc231800f0d863a24242848b1d023a1c035840525aa063433686fb224643c4327912108463cdc199805704c1063600781971cda3e349178dd50c661c1438390f10cb2016402b811f03190b3617790a105990be6243842e85c30d741fc41a985924b9c00786530d4e01642ef811f240a0636199811a822b39b40ca9162822310dc2148e7e808339ec96d81111cf239ec08a8e7125ce17640078041059209b41318dd51ce607d474281332336446c199864f0caa1abc8828699047e0b840d485431cfa186c7c18e871cee063428c8e80835304cc0d442e1a5ce0bac73e81a983160f5428581c4822b3a1407092e70bb211fc17082f91cee193c35781151cea0ba40d442f99f1a375423f800f05f2016408f811724090be621b8e7f0a9e10ba08ac00f220a443c87485430666045473683371cfa0bac1f285c90aea4582170cf8d1baa038423f800f00e20b9462485e7009601ec7368e7f1d0a481425d805922d218cc74085890c8506a600780490aa20b8412a85c91cee39cc2ba91fa83471664162418d831a488204ec0e30345024e7388dd5024e02743358093013601247ab8e74813b007c007809d05be45c200fc01f003201cc740846d1cfe153c2238f1c813b39c46ea8e790d26118c00780bd0d5239d430d81a91cfa0f546ea8127012602742508e730aa20be483f92dc8d533d54335469385d20bac73a8f551cf91a0e8ce8e748cd7186c73e46659cfa480473b45b38b9a426202bc5b300ad177e39385b3800a08f2289cf8d25d1136e4048764897b0cdc11e44b98cca0ede2a1842e868343043454339868639ea16dc75700521ed2133cf41096a0e42129c19921660d0c73e423988d611d42388e831cfe3a04039874e835339c40c48333017e028473c800f009a049c0728e7b068239f416d83d5076e1ba432982532299068e16f913a80ab031c099805483371c0c211400fa5c6003c19c8e83021f10e4742400f86723a0c25b800f08d23a1c08785df1ba9043e742919d1cea0ce4741800f08d23a1c0d68e7d035639b419b81a11ce2069c8ff84b70a1e04a41339006801f0ce47418185033639c40078e7d035206940d68e6d23fe3a1c28381a31d0a12e411c810c801f0ce474184b7021e12f46ea800f033639c48ce8e7500820614169866b0d32136c73681ab1d0e141c13392e50389099e1ea826689b7467473a83391d0612dc007818505a645d20d1c1291d09003e19c8e83096e467473a8067012e39bc0d181a5034e39b473e8e872212003a25ec19b1ce20ce474184b7233a39d425e80670002002473781a3034a39b473e81270b6633d225ec19b1ce20ce474184b7021e467473a81850bbe199474382d31cfa06a40d292ef1cda39bc8ff80590caa0594380419b86723a0c25b810f233a39d40c28f8d0336067c6ea8e6f1cfa019c1698664896f032c971410f8a86043c73f80b9085d043e19c8e8308ce043c73681a31cde019c0c2919d1cea01040ce8e71019e06a473e82d30cd61c7c0d58e871d0a12dc3c0410f9d0a0ce47418467233a39d425d810f1ce23e340cd819f1baa39bc73e80cb0ec1043e25d83391d0610cc2878129021e08e6341871709b5043e094919d1cea043c11c92ec86734b8c224833922fa39fa19cc5131cfa06947378067033e39c406381ad1d0e06a473691ff25de467473a818508e612f419c8003215639e432a911b0d01144e12192e10a2639b40ce8e71018e06ac743818507aa1a4c0e285051d091a4e97085131cda067473880c7034639bc03381ab1d0e467473a82d30082061434986990df61aa4239854325d639fa289d2e1233a39d419b82d30a26441c73880c71eaa466c978468184be39ca289c68121e2467473a8337030a3d5c28980c925e339cc12f8e78a5df067c0d48e71024e39b22efd19d1cea06140d581ad034239b42ef8e7ca5db0cdc73e45df8bbe39c2975c46f1f5b3eb474052e9a40a3752973c0c925c508e60c281a9034a06b473691ff04723a1a883c19d033639b48838e6ea5cb4b84971cf8d1ba94b8674292050266067473852db84b639d28a6d11b1ce5442625c8e8485b70b2c16b8e791d12038c23f82da848739e4088c2691cf5003e0ca803f066e044489191330d4e003c12141118012002c08850f98c363a1a7c1c2c7053a0be4884914c9e6f12f496d42cd859a375240cc13300b11ed673d82531ce504fe743922f1d0e44d437f805d023e02fc211800d000e)) (q (ReplayFast.packedGroup 6 0x335c1e081c5022a06620e2c5f50bee0d6461c41a98c5617142e385a30bea17ac0d481c508a613f44918927191e02f40f9860709b228640f08523091e173c3a987430afa09c4116c391103e0e220f9c76b0ee21d0c323857d0ba209c417a8389072e2d8a0e2c5f50bee30e41e38c8e835317142e385a30bea17dc2f581a9091e173c3a987430afa09cc0f98c391246249c5b183cf038907ce22984fd1246249c5b181c59df606620d4c62b0b8a171c2d185f5242613f44918927017a06a426c852303c228620d4c5f50bd6181c3b587710e86191c2bd85cf08ba352a0d1c5f50be6361a0cccad109de352a0cbc5f50be616fc6c341938c1a18441fd418d89d628d209fd289027e3c140988e0a827f04ac0928df2827709641fc41158c720e7c8e8411186120fea087cb4909ca2d1a085c59d095d026e2928826812718ac78d92c30179017618b820b257a09cc33b81670649016618a929280af460c19040538b4a173a020c5a31efd007e7a18140802708b4197400f873e0ffa004c1a52019001616f85dd0625000e1cd887080031a0c73d8001059209a473c40018026007c05f8f8d1baa0004001920308d211ac0028e871d1239d408a866a80073e34004801f01ca000400192de8013000404d80131cda007c05f80a71f1a375400780e301be08e47418e711d1211a400281271d0e39d430d8f571cf900160018e7f08d211ac7438e890aa60be2001c0131cda007c7c6846708ea11cc74192031d12024c743400180ae004c73680090332002400286570d96004c73681971d0e063c737805d000639d400080411cf2007c90184a11ce6014c73b8201070e486c8f887bb1dfa068a029c01f017e16cc163400980ba000c73a8001003e02fc7c68dd5007a0b6a000c0131cda007c05f80a71f1a3754007806900ce025400080091cee39bc0298201070e486c32791f10f76442c2cc810b1d9e0f848c5400380263e346ea920500ba004c736801f017e3e346ea805907a6000c32a810f0d3239c40c4851d09da0712001c01f017e3e346ea8053000a0004001410f87ca39ea02cc1111cf201740098e6d003e3e346ea813b0006065c0c48e871ce2480c02c8e7f05a2426202cc01f002639b40c48e71032e3a1c0c791ab1cdd001600f80131cda06247389203017e3e346ea810f00b1000e0888e79002639b400f80bf01523e346ea803d0df6448c3ab80030c9e1a9c0028059047e10c420e8543085a39fa09dc0131cda007c05f8f8d1baa01a403380951cee39bc15886aa822301740098e6d003e02fc7c68dd501be39c40c486ab1cf60ccc1f1804100d2019c6714041802639b400f80df1ce206240718e83017e3e346ea803d0df6193c020405d802639f400f80bf1f1a37548ce81151ce9015e009851280833a1421c88188027003c08e92d900ae010473f800f023a045c08f801f017e3e346ea82370026151c0c98e891d06039421a813d00b2193c09f861b0695004e02b8e7905923e346ea80411cfe003c08e811700ba007c05f91350025015e007811d00ae0ce473e4057803e003c08e8117023e0ccc05f8f8d1baa015c73a82d323361a0202bc00f24820472020c00f023a045c02e811f0666007c05f80a91f1a37540208e832406038c738814b1cf20d141a18e751cfa10bc164818b0a861c82020ce85001e047408b805d0666007c05f80a91f1a375421c80411cf2037c738814b04ae0d0c73a8e7d085e0b4c0c5854309b501067c6848f001e045c00f82ef0276039200fc0571cfe007c020848704a63a1a020cf8d1baa063490280571cfe090c8ce8e75003e063473681951cfa003c0c78e6f00de012c0cb8e870e3a3a240208e830b9a480473b82c925ce044432b86cb25a639ec1318e72831b015c73f8243233a39d4164800f023a045c199811f0222193c88283b70481044602b8e7f1f1a375412192e700b210c4213401f803e015c73f8243233a39d41648f8d1baa4b9c01e8111224601ac740818d0a86202421890a4831b015c73f806b1f59044602b8e7f0222109c08880411d06007c02b8e7f0486467473a92e7091212047448e810b9a01ac2158543031a07cc73e41119f1a3754121919d1cea10c40d440418082015c73f81110a8610a20ccc1891ce1044617d8e811d12015c73f847b001e012c1a081110332480473b8579233a39d400f82430592443c3568725229616c2088c2fb1d0201ac02b8e7f08f6007c0258243233a39d416492e7001e044479f818d0cc90446121919d1cea0b2497382fb1d0201ac7c68dd5003e015c73f847b0972150c0888e84831b007c121919d1cea0b247c68dd525ce00f400787670eca001419983370eae063473641999cfa06640c58e871ce2464436e909e8683015c2238e7e85f7015c73f844700ae429473f401f85f6007c74142fb86823a1c121919d1cea0b249738f8d1baa0bec08a8e7d00ae39fc025846b08ca3a2474080730e39007e02b8e7f003e3a242388e81088e429200fc3411d0e090c8ce8e7505924b9c7c68dd505f6045473e80571cfe012c00f871c8683090c8ce8e7505924b9c7c68dd505f6045473e80571cfe012c007846908ee11bc7418e891d020bac88c42fb801e045c007805d0239064e2a382fa80af015c741819305f7010474441939f1a3754121919d1cea0b24973834080af104c121919d1cea) (ReplayFast.packedGroup 6 0x390c95390fb008e01241a483a900f6435446e4149808e01140a4867f21f5233603d88dd10e6011c02288d7020a233246bc7791c86011c0228fab09a223360a390fa9193167494e48bf917e235c45f85630ad623340df88c891af15c446b4d6b80960124681c5bf0aa914f60eb814280bb1cbc39c912f0d821b5402e441387260ef429e841299eb17d42fb887a99e34a3c24041df86d6077a671cb65099a2d2266cccd918e2125c63e4cd9892612646454c4989d631c20a0d1f9028106e60dc8e0f019204e22d3c5a70922173a425c3c704a1059e0d6861c8023004476c41639096059c0b18f34909700040b08ebe833701bc42540119d6205ac0b08e9c801b12ec008800d03351736032806b1d550e261cb83888a1f41ac2e6904c8a0f139c6b9450380d201940358ed287ab140c2878dcb07aa3e1a282caa309fd140e27985070a0a140a283c5071f71143e7d08f7d0a1e3e8a283c5071f092fb631592a295db318c68183ab19652a8e315861e953f148c0d0851a94f318ac22992990a3d27d6308860d078e4144926861e92eb1cc445349278b3216743069051078e0a04491cf330c3d239e2f9918091a702e422b487189b2133451142cf895217a213dc1fb059e09ea413cf131c8d207e1cb828919b11a6634c8acd09da35aa33cc0710cf120664ba860090130ef41c983888f77342c2778ab8868f0d1c17344b7968a268c58a8b05096e29423dacf3b000112ce07184b289971a5469b84cb140d001e82f901720b6415400390288f47183492d47838c5a0ef400743538c72064c94b8402869f22341e08353069d1e061aa91f48ecb494c93747618d2a289469084d51b2d1d5e102913c8e9f37ac29290f48e4f0e9456784e7074a2b9a392c28724fd1c862738ae68e3f0f34951471d884e155228cc41d0bf2183c308872f0e6e1bbc38585191dce41da38bc14f0dbf0eac36f86928e0f13b4381470589d236a222fc5bf0b150316062845e8e0713942758ac28e0313ac56446fba34e44747bf46e994d213a45dd46cb833e0c92363c1291bd11b0e03682ba88f7183c23d90e48d5f06cc7478dec8d5b0e9430880db04211aae3558aa309ce2a7a355c4e909de332232dc4e914f111967ee926a844708541118020832306440c78fae88bf117c232865a8d533c940f3851e8d3313ac2778aee8d270eac1bc468597da29cc0db8bb08d0709bc83f82ba8d0301fc25e41b5836a33c457681b3146d19ae51c89f5036e267a334c4e509ce342225ec2d3097919960d091968cbb078c70440d38a66034a32cc6391dc5195e31c92c8832f14040cb42518c520942009c3a10025001607180048ca70d9c8d2464386b249c22dac3091e0506f62ca81bc839b0d6c0e642618b3a09821c8c62b072113862ca85b4859b0684270426b824a389a130c39d24e502461c991a0805b06fc5704007805a001c772402d83ea0244882864f005a0984726807f04d6411a003c1f501221a9c36382d5040a08dc003904704de03442e682cd22ed18ce01b8410800f151c79591050c9e190c00382610c65190e2a38f2b0d5a1c1c3a3863384d63932317c6310a3506d631781b503762aaa317ce6313e517ae2ce90968bcf0eac2eb45df86b212020d1c1050345120631684808b7316e431d45dd874a18ba2edc36f253d175e18d83b48b670474843811685bb18e41cf82dd022916c6124824b0b91162690586028af7092c72b4579820603fc880455389a2488a2a7c33b0e82420228ec3cd0c3d146629285488a2713f427d90bb0c36471c0f283f882230e7431b811089b73c94257851a8973082c83a407f8d4a197403f917e868b01a489c429f868a0a7c74844b7820a0be2250c2910405127e31388aa891309bc173c2e7049d09e60fd8278828345dc0a0448587820712240c34f0c4111de323904a88270ef41a7911083bf077c20944738c5a0e4c925446f86361d7a234c8e70b9d118e10584478e621b3c9658536807b00fc01e813688530dbc30544238992199a0bdc18302f60e640ae4413861a100a202c9fd09ce27e21f1c5db0bae184a1dbc3170f450e4627d85c50c390d5e2f9912c869f18b41fe83fb2206187a1a2c075053e3e2c1518f9886830b9c8514339814e3cf2045c0d501150ca62db863a864b455c3104313807a0b243ab41ed814202ac0f642fb86ce234a17cc0f1026a1a1486442db8c6a4792168c5950b320c4a163c4950b950ac624a916684af0e1c39542538b320a241cb82c284a316dc30f4243875606cc8e2424187420cba11cc357065907ce0cb81f283c306cc78041978bea065c11c8bd70bee30e4315861f0be6361c30e84fd04960d541208a19124e248c27d83cd017a016c0f0814a848310141a74239832e17d42f98d870bee30e42ad8d850c56187c1e08cd70c3a13f427d83cd075208e450c82410ac63452120c9271246136480c8f0116c606cc9318ad08473065c2fa85f7187218ac30f861d09fa249c49184fb079a02f40f0805b06ba052a117c3a502f9068e30381350c921dca0ccc3a1045d065e0d185b91d96065c0cc81f38bea360a0e2c39b06520d4c12883fa83532b742778d588333495c2e385c5035218ac2fa8923124e34540cc861b03890666315845309fa17d44918927094e148c8e18198835317d40d48d88838b0f3c79280bc835306a42fa85f71872))) (q (q (ReplayFast.packedGroup 6 0xe7c00e8017008a0fcc1f782b5030501160bc8e43003a00a418780b105de01143e587a91fa6134c2e987550eda18042fb8f710f31011603d801d016a00a418784b302f223d402283e901463dca022c047008a01244138fa48093390c0238049069221cc2fb801d00520c3c47a80b509660bbc025804502063e9c7c98e0b1f520b4c065868b0b11040e0bc804700920d24439801d00520c3c47a80b509660cdc81380a3892e2362042c0a3119a02140588363003a00a4181878f0f2a43ec20590190f7d028e058878b010a00a41ac8cf5003a0fcc1b18103014621ea081c047008a028c3f6885500b203c408140a389a208d2042c01701620d8c051801d00520c0c04287cf1076201c43480f105f200021b1c01d00520e6c1b1833184be0cc217cc0791239068e26881a2846b00a40238045027e0fcc8bd41498c72078c1fe401d85f200741d681490052012402283630ad609bc11a82050052050c90b890909de1fda17cc01d075a05240148049008a05e41b1856b04de081411a836505f2135c26487b085f318043b587310a7613ac48442359ef617dc2f98563112100761d68149003a15ac2b187da803b0eb40a482f9003a00a4321856b0ac621d200ec029003a0d64407856b2032222200ec049008a005c00e826f0ad608d217cc3ad029215ac2b185f70c061dac3678731062a0be41ea88a708ce16646f5897688cf42c401443d58052259c858859902a225a217cc8ad1dc206fc41a40b1808e011417c80b1028d0eb60a4846712e6158c4be852500520f541ac889b075a21a46f58f590e5d119e2b5814887ab0eb4434802900920114137856b0ac608144b9897d23d61ce436a913d08e622ea1d6c56b0ac625cc4be802906c60124022826f040a47ac397852500523dc4239889b117617ec18d86fc8293433c72180450052197423383d5005201ec87d87f911ba05241d688728293199c3b486d70bea01ec0148639062a016408283b50fca05241d4800e88cf00a41f2c39b06c60caa1eac3d509b213343d843d58f52134446e41438c720e7c89240b1805218b405a80b1008e01140a183e51f910df68f2821e85f33b1c0144149805206bc0ee82f90fc9040e74786c7129903fe6ee8ec502560a7a068c5a52345031e2cf909680770884937402980f602d405183d50962031c06888f1007612bc01440d187aa158c49f84e7121d031e47a856312f500ee2b0856311ed00a603d83d5007600a4496856311b900ee2ad856b11e100a62ff84b10976185406385630bea180c3b886470ed61cc41ea853d00f6012c0248047008a1f1448889670f5a134429a85d10b9e14ac29480d10052396c71b8e1308ce040c7a940298096011c01d802925ae1df432780ff0dfe1d1c7d940c7897605242fa86030eea1be413483d50a7a012c35785630f8a134446b850f0b4622fc0a486030ed61b84398826907aa01ec0248047008a00ec13185631222259c41a87ad12ee14d42cc80c30bde14ac294858d11621dbc138837d1c6e3e5c06380eb00521df2357c5ff096218562b98d6b11e512ee2fa83d500f612ec7ba88ea89773dd42b1896689630f5403d855f0ade23c21eac85d103614f40a4886312721f3c4b9856f04d214944c483d511c220ea1eac8bf103624e4431856f131221744b9853d0f9e0f540dd81b302f21c9c48e88610c290f5640d893910c615bc4c4814904c609a442e89730a7a150c05880a30d5e0f540f784b10976256c49844bb8a7a1f3c0258047008a12ec09281311dfe385c70644bb816214f405181ef074a011c25d87fd1e2112ee058853d014607bc1d287cf0096011409587fd0976397a3fec5a50c2b21fc4c244b1816214f405181ef074a26243e7854309621ff430a85a5130a25b62cc89318c56425a30ac0471f7a048c7b744b192b644a21eac9890d5e14f43e78047008a45ec1d2853d0f9e150c45f80b50146012c024804712623de47c085471f12256c30991290c2a185c0bc84b107a924c602580450256389425dc4bb1261253602380451d1e380c0928dec8d5f247445f853d0f9e02c40518047008a005c0f38807010e21844c280c302b203046ec86ae927315c443148e191ae3ad437948618b4a25d43a985cf08ba2182431c85d002e104242ec81b0ad615a4721481b837e218c42e88e1029209a403d88eb11b217cc30187750df214f487d88d71036167c27787e5074a13ac894817891c315ac0df88ac91af22fc023804505ea0fdc19a48ad9212139c49c487f8b3244a2431c1bf00f615bc2b388ea90bb01ec47a856b12d920c61d5901321011ff60248045207e38da29ec14906ba14f23e3c5f30b4a162229ec07b0a7a236427388e08f5b485c4b3453d8f8e15bc3d6853d035e102c058815702920dbc2b188d70bee22fc8e2860307520eac3ba86f90ffa20c40df896c906322fc19a81bf10623d0445647fd8ffa13bc48747ad8f5a05241b788d68fb7218c0df885c8f5b15ac2b180470f5a24240a281d709d605e23d6c7ad037e243a3d6c1bf09ce24fa29ec7db0f5a0114023853c8f8f011c02281428f5b05e4272887e82931de446692a70f9e05243d885f508161efc0df87c51ad63dd43e3478b8f5a13bc3c54875911206fc44847db8fb613bc43a40c7818e032470748d7923a139c4a648cd808e011409f4149917e1de44668149035e) (ReplayFast.packedGroup 6 0x71c40784ca893f46240e3839922521684344926f040a127c265cd1309ce34b224fcf5d1a1a139c69343ef9a56139c688403b807602c401d800910362f8440381030ae500ee01d8009073244a42cc83ef078e414c49392771fb10fbe0e383ef0852139c68989f908df134468244299a5a27f42688d1487df489429383ef09ce344c7b38c1687df34b40cb8c96838f0fbc685403b8012071c214803b10a910a61cc91290b3200ec5e28bb917a207e62fa8f74838f00ec5df40098012189c21481c708de07e20e3c46f038e14aa204c2730b4a41a43a891a2838f002424f81c687b31d1c27584e51a0d071e0048561097e0f6423784f11076132c20481c716911026004846f0c4e0e9484b859908121cac93244cb862e132a0e3cb15168a071c4d144098c4e40dc9528409064920ee5de8b8d1376071c5dc44f1989231da237c3d9097e0024313846f18ca32dc4558ba9062e30142b085fd0e9e32fa237c00907b2189c2378c7d1a3e22ac5028c250ac20eac6a1852509e111be00486ff07b212fc31388ab0ac21cac237884f062e21ec41d84cb85ea082c2659075184120ee41d89a2909f31d42738c7088df11bc5cd483b969a2c545a28525075613c2237c9bb1782149423746ff8c4e40dc37f862e87b300245008cbd097e2efc69e86271a3222ac63c8c1f0756175c36c86db0dc21bd41ec481d879a2fb23fbc7f7206d07e665a84eb1975071e1d581bb1e9a175a004c00911f223bc3c48f45109e0e9440e40098eca00240fc886910e61cac94181f9038e20ec43dc3a510c746dc20841c783f2218c1d281c710f3020c208487597f22c947908b9a90e721a43b2800903f24a0c058872b10c60e94932452b9a2213ac69a400983f214ac00480b090770bac80c8ce309922d12175d071177900262088037038e183c30e862100120bac0bd81d30b8a15ca295c7650a5621a40fc8411006e071c1d288608a5721a40fc8be10a5620ec2df880690d307e440d48638c0e1dac42a8463021d21865f0885d90aa40640874855a03e2ef241dc1bf1a6213946934247848e080a41ad09121d61892407d01924bd201e303876b0e62229c3d1cffb1a651c764038bc48a57189430e92750c1e14ac8a042b7a4ee3eea0fcc4bf0e3a07e43d182b70ae62fb441d84fd09f620d215bc4fd09f618ac1d2880f0f12187c17482e5056d1c763d184fb10aa15cc125871c90ab1e8c27d83410e3b186c38e8572856f0e940ae8181056e020c1018020907723e4427881da032207241ac78f017a05ec06c86ae904f1e243c7815d02f9203e1d287890f89201e1058b508f473d6c3bdc62b0fee1872295c1a51b9112fe7a28764881302e42e441f98c56101c63c8d3f1a7a32f4500877b03f22efa203ce2303ae148c28f80370e561d320fcc3171a3217d447688e90c564224268876b0ed21dd487086cf0dc242f437c80ed01e644f41ec83a90c4213cc3af84bf098207e42039147002a0cd420443d992aa0f6429583d68ef7346463c862b0746184c4038a011c4649bc3d180d90ef5201e69f90890ed21b5c40783ab100d203e2eb88078f02307a3e7c62d09fa0c4494587ce86230c44316880e83930724403481ba44e34ba407c76f0f9e4702403c3bd0c5a44443fed1e10c3d1f9618687e48efb195c3be86ae8ff30ef41c6862d03ba1e0c17f86570a461df627e877c8e8f1d1c684467989da2afa00bc0170cf1066e00b819a8827005c20947f7802e29e23b2c0170ec9088e00b822285bb005c16e4513802e144a240c01709010bee00b82fa8127005c04947ed802e47f204ec01701391f9600b916c8fb7005c94747cf802e471a0e9c01703a51f2e00b8ed48f8b005c93147bf802e494a3d8c01710f10b6600b82d88f5b005c90047a9802e483a3ccc01723c51e5600b91ae8f1f005c8e1478b802e46ca3bec01722e11dbe00b90ba8467005c11940bd802e02f2253c017094d008600b802085130a240de473d8e861cf23b0c399095a0b6c069474789ce348a399c3c720a2161c3624727a4ee0d3237fc47f09b51abe00b862b21dd1a261c885bf084e155412d82552151199e47d87388cbb199c68b461585c609422f1d0a50aa9177e1cf85b98c5247922c9c01708a60f3c80a453d87464792278c31b0bae17f42f84343868620320a9c31b0d260eac7988f5107b203ac0b281530d1213c2295c14d05ea06bc1178b4a88df2e345dc831b075617ec23786d90769143e69885b918390a6614c8f2905c6187a27bc6291191132e1d585e28977429494244b789d22ae2259c0170782177a258c27320f10bf600b86291e3646cc17e446785c60fa41f643f3863617dc39943ef89ce34921a7c017069d0fa622b848323290d4e00b861119e20c341a943d58b7e164a1d6c5bf219a117a1b1c4ef09d2341a198c75323450be6534820b157108d659889a3096e06cc5284179878e3bc2081c5bf237d02d61e485c30c3d02ce19a91e7234502c62658760808309c402040a38b7e1872042c36b07f101ee2cc8612809716fc2c6860d0c39012681c8182808b062c2c486c905ae11ac06784f6805343443004017802e00a41b68779002d00762968894802f00741348017010a00a40588045089202cc023c639217d011600e8029010a0e7c19840178052021400b81dd0c720e7c00e80b520ba148a00bc0850052)) (q (ReplayFast.packedGroup 6 0x43c47c83b3184e0c6c69085fd0f3e34fc1cf817505b62f1438e8d49227a149c8ac405d821e017400484b702170ef41c683932252024408583111106055a085c3bd072618a427e92b50c460f8c1ff405d8216043c004862905f20d5c1bb833306520f0432181c506c62ad42768c771692143c5de8d330a4a082c02e853686ef0024087835705f2042c1bb879f0f4a21cc314839f23ca348c42a84eb168621d4687437785f2002429e887286c7002431d83c10c520e7c1f1914286af0be4334434f80121e7c08742f98216043c00483630a260d3c17c835711ca0eca1abc00906ee306c1f98bbb0636082c19083570d9a44bc69386dd07524a0469443f38f3e0fcc5dd831b04160d5c69343f38b2a16dc25d84e086ef1e7c5a342f98012043c17c88db07650be608583630a260d3c004810f0f3e0ddc1f9848509d229a417c88b515791216289800902160d8c1a7810f0f3e0ddc1f9831b09d200242ca85b714d20be41ab88e915750fce2748a7a86ef13a4528434f8012043c1cd836505b60fcc1a78377156910a62778d0486ef1e7c3148485168e415c2958273063610a41cd86010ed61b841bb83a9256d14ae1cd82db09de343a1f9c6290f3e121482b83f30a560c6c2748ab1157a1146228852704e62212295c4e7182d144e1b188688767223431d83590a250d8e004810f0f3e042c3148407073e05d416d83630a560ecc33c8b470852485233cc3f309ce27e46828c1709a23c821f9c4e716850ece5828bb717762f445c683b30a4e0fcc3a2452b964a2e6c63d887517f10d8e1cf878d078222343e7863a8217206c1b18bbf18f223bc08780090c52042c55c852b03c6196427e84fb0a461dbc25487db010914ae68c85f5062e28042959292821734642fa8c7906c62efc18b810f001218a42f5839f1a1634945a591d905b634ec1398451110a14b469c8723251a042a1b1c10f00120d8c697853d11990d8e3dd8175873607743f6817c821f1d1c0ba810f140e002431483630dd219e21b1c8f906c51d1e3a3817525051d1e0048629021e05d4503840710751ba62f5837c86c718a41bd874682eb05d41b18009096f18a47da837d10e50d8e0ba8009096e1d9486586291fee071c37483630eed1d9625b8009021e157c0df8a02896f002431481751fee043c5008d25038e12da3a3cdf701250dee27e8ea0838f0e643a341758eca071c0ba885d06f60024314840711b105d600486290bd61d940e3886906c629a4559878b062e17d40ba478b8abe2aea3b2c37b0f760024314840710350dee0e3810f00121d944d186290bd60dec4c947659376406450041c7838e21cc1d18048838f0d8c0e3437b89d227f20e3c0090c520c740e3840711ad071e08789930f561d92087c363038e21cc0e380090c5214f42f5837b021e0df61cc837c821f043c941465d84e648f2087c11f0c5217ac058810f09e21e2c379876b2112257c32e8d1b0dba0ea486b8cb68f171b3c3c9885486f7206c0e3c8c9038e0dec55f47778abe29447b08aba86f72ae4004855f1135071e08f8009038e0dec3b0842909ce11bc689437b86f60ccc0e38009095a1e2c5a88bc5109e348477083150eed1e2e1bd81c7001212b408f878b09a21a2443d8b451a3a21d62938c608f170dec19981c7001212b484288750ed61da437086d70f1623ac5988f21175123ae2f39081168a09cc68e478b88ce00221bdc1c7001212b43c5846706f62d4438e8bc518fe3524696913d04e61b4c48b873f09be46c21bdc009095a23ac00488ed0c524894139837b0ed6422424f437b8dc21d0c91e91b10b46187c1d4918d06f6137c5dd48eda0322e6a475cb05168a2d3c59285f52112149c18b9236919312fc458453d8c520e8c29e88c9043e012243dc4ad08cd1e2e1cc876110f646d48298df702aa1e2a43dcc2709a230623c5c5930f161aba233c6290b6e1654128846703791f9e14f812b1bb90d3e3f384e9073621ec472834e90f721ec3f3c39b0fce0d3c53d48e98976117a470c36b1c51237695f80bc8013002446cc3631161235e3f382fb14d123362768ab8917f092c7ce48bb83660cd2458cab109ce2ad2456c1170691226e0df8aba912b0f5c8c682ef04e23cba448c2f52456468a26ec4ed1a6d130626e84c0911329ec43dc4e9183521ce43984ef09da3422439cab709d62ac233cc6791a6d21a654684ef18e1218e818852090c318ac29090310649213e63f8cc50756309a41dcd1309de2afa413ca9d101f13bc65a48078c1e187a37fc19d02350ad605480b903cd002600486ff03921e0c1cf862d0c26060c01b82b4839307740e4472b8e5649d431047db87824b443ed47eda4ea057427e84528dff1bfc0044751873e12ca37fc39f00931044431803700910606024818087b30574871410b89f613f4413403b89f613f41e187c480130f6401d80090c4e3c5c1cc86ff09f613f408585a1016a1e2405e878f22d61aba085c4fd09f6189c1cc878914361f1201dc10b00120e6401d8747103621848e6803a8e8f18ac0eb81830e1e148a085c009073200ec0858789241210443f6803704a6206c26590231eea17d424fcd1509ce3412085c62b03ae44a428f85231d9e13ec085403b801200ec24f80b110364a0c42e86070ed61cc493782050a751a265e289bb09a22ee2295cd3f1402134468c449f893e) (ReplayFast.packedGroup 6 0x43a26dc8a70d0911962ad829b002617fc1b88705023218ac1c884db0e1a10440198037027e119241cc607100b25d43b547ef972218043b58731114e3e3a3f0c5f70c021da436b831525262b6457f8acb076a1f8401447058c6a3fda32dc4e91791089e26c82268a7b0d9c8f4439b942613bc4ce410fa046229c4be4013821e156c2b1801286cb263456542778f1e05f2009c0130821043e2ad810e84eb1efc196410f8abe043a113c4cd13d107b653f8fe51511043e11383650736089c087817903da18ac2b1800904ea09dc4c18971099a3f920f6c179112609d40f688048737089c1b28227021e0d9c86582fb00e2235444c88b910724b441d5903a844f1c141cd810f044e281c49c86030ed61b8429e865b09d2293c4b9465b9b8233ac6258c9f11062dda29ec8710ac60022113c10f11ba14f449c86010ed21b5c3b586e10e6223a432d822709da49bc4b9465b947236546798c530bce3292113c205042e089c90889830041043e2b1865b021e1c161aa88be84eb0d54196821704720082087c39b0ac6043c503821f0e0a17d42fb827518751c163f786010ed61cc410f8f6d114e087c7e5870510f51fbe8658694821f158c087865b9c720bea13bc2fb080e1fba13ac4ed14fd061e2fb86010eea1be43b486d70ee2191c3b586e115263db44508e4b07561a4c19d85a700d209d413b83d7030e0bdc3b3410f8ac6002450f8a23021e293c524865b181529263158a4909d2263c5268a7f11224222524c62b032e2c6c4488600821f158c50f8009144618ac2a18a4f021e17dc5248a51992e12da527c3a30715043e0878aab09d233a2087c5f70c021dd437c87690dae1dac370810f11222cb2524c5f70c021da436b876b0dc205944488a4f09d22ca2448c7750df21dc4323889089c3138454a4a23899a136425f899509d2286250fc00922b612fc5528a931eda181c3b587690dc21b5c0b288cc940f0e541c54a01820a130a3d4c3cb07921ea2087c5f702ca22841d5833b021e0f5a365c6cb08a50e6e1cd85a113fb18b430949bb931a2b8c2738aca931b13a42778d5e82cb220c34983ab1c96059452a85d71319268e18a83b4931304642a9498598a213ac618497d9fe63592194c329146525ee076863e92bf42348b947d1952a13b4651411d83ae047237ec95f15a9007e1cf836b03aa007a31fc6d7020a0ed419f81f505a608fc352863f0a5e1bf20e7c31b2575047620687d123f204743a681ab039d14de29b8d94907f032441f497789de28524b9ca8b15fe29845568dff1531137626e896989de3a92123c2470041259e31c914892bf13bc6a7495b89ca2b124a6c39d060605d249fc44f133124e62fa85f71881091e142824692630884197492d923a1b543ba8605124f17dc2f98c54923b44f476d8bfe85830e742ce82c10b69243e75b8e9f1c563f0247dc5f311f523364668a7d09d62a0a484c4ef1fc523ee2fa85f7187d23e627384eb1b551f3e3e7899a91ef13bc6bb48f5950e13bc61848f387d60022478c23324dd05061b5814082c3392c0b0851091db23b456688ef89ce2b92476c4ef09d23582475ccd309de2ab2474cdcf18b22e1c655888319f51eee302876b02fa1b843dd48e5986a13bc545435387220d4c89448dd843e1a620a0c39f03aa060c0a0817c91b729ac2738a6e91af13bc2748c2a919b13b42778c2c919330bc2738c44916b2a142768c4e9137139c5f1471d8e3a328a1f9c5f700b20fca442ca8509de30ba387d0bf0e1e49ea441c273114121ee10f8ae890eb077410f4093907618a43c5809290d30f3c8d4485d86a20924491484f89ce2dba41dc3cd0b7a472240dcd5109de2b5a3e7c4ef14211eee0a692bc8f7318e484a47a584561e6610c802087cf0f741f343bf881e00821adc4e909de3572089c35b077e044c1a447019fae06cc0db8a348dc71b8c38042c19dae0b023c9ce4d1ebe04b47fc478b879e13f4310477789de333a3b7cccd09ce33923b2caf309de35ba3a3c63503ae101c29183991fee29223a0c999141e01e44d647278b464722391c4d70992287a38ec4eb190d13168a384c48e032bac2778d668dc713b438043bb87260eec78743ed87da163a366cff51a6519e601b81828cd30f3405e434b89a21364639426786961c9c13345e395a613a46c145c7894e1aba25dc391103a12ea1d9c391103a0eca2e2c88d091618ea29ec53d1b2a134451c453d89ae13245114539a0ce2fba29bc4eb1aa914ae2748db68a2707941ac830d07f1143e31583c71d920d4427e811689c313a464c44dd95be139c56344bb8c560dec25388dc896f2a9c242c4e919c911464cc83f389d228a21f1c60f0a450ece3c7837d8c561abc28f84fd094d0dde31586af06f6129a1b1c399255d0d5e02f9192869f171c2e280bc865313ac5074239844e08e2188cd0f09de2af2085c36b021505d61b5817485f30dac3cc42dd87520712073c12101cd02160f18084838b18e40ee800e82eb18e43dc410f85ea1d02085c1dd0f1a0b7432b405d8bc6162a004c0090ada0024314810f00ba05d41a7810b06fa2bc20bac05d038a2afc0ba84dc838b01741a78b5102ea31fc69f810f001218a41cf91e51a26352429e8bc50e3a07141b18c26838b09cc0e2918d07521b746a2831b0bf6114469641c58a4e14e4371417580ba20ec02e8c7f0012))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1da42428539801623ec30087750df213bc1cd8b5d0366159c19a8d7c8a232dac51088bb1b4513de6cf8a4319fe179c4b18cae890b42f44ce8afb066e2b62238c41d098507b64ad8ac2807b00f446b81ec84872a2c53f801d150d00f609b800b048600f4238848505e723ec64b403d88e225a447d86010ed61da436b87730c921dd437c847109de1d0c3708731242214a42748165141608148dc81b303c20f6c01e83b1075e0bcc4b18b2889b72aa45508337132111c647d86010ed611c4300876b0e6237ac26e44718e62229c5794455935a034452042f385e60a748d8923d08e211521c1c4610706267a230c6470e76169400e91a314a90e0e3008769217a2b6c19bc41d1401090e09b800b11f618043b58731048633fc6f58cf8848723ec30083370ed61aec3988243148637ac51f4243848607841d488f7037e0e0c5c28ca91ae20814304807904e20aa219bc76b0e622bec6f58af4862317fc2b941b583660f6c0da8b85066a373a0dac1bf02c3374417a8b88826f0c442b3800b11f618043b587310bfe13dc1b8813703d63fe40da88a708c104de27b83110b3a002c47d86010ed61cc431a91cb026e058419b851109de136c4e981bf13a9136e47d929517f50cde54381bf150905865e88a8913ae4a5460041378bfe0c442ce86352396002427b8371001623ec30087690dae136c29c8137040a422c4968ba117b62ec42f389c4826f167431a91cb0c021dac370813710ca016441c89e102c227ba09bc60109de0c1c3b986490ee21cec2bc852d0b4e08dc137804d00620aec1388bab114226dc0d981e1066e04da2d3c54d083a2f1a2bccbb3138e090c5d145399072266456a8aa70bce2a5226dc6010ed61b3c3988bd10b5221946f584da83db07b454244f789ee0c4600588fb0c021dc439d85ff0b4e089431f8371062207ac7fc81b50af2152c33585390b5a06cc2778059180d16b655681bb15dd15e67eb87010eed0c462ff863f06e2169c112800b11f618043b986490ed242f43b8873b062215e447a852d0a9630946098b99151631044ec8897083a3d8c0f0929503664a4c078919f0b5a3c2c2d781350372100478345798b3e18043b486d70ed61b3c2bc86850cca1e744bb466595b62ab44cf85e70cca2a62342cbb514ee27241218ba50ccb0e5c89445798b3e089430087690ee21cec2a589110af23b04432881b06c21f3a2a5c52d11ce16943e382710a960bbc15d82371e3115e65d989c70af229d2188c8fb0c022f44619886508ca136c3328311148e016457f43118ee21c2493483108ccb284c02c8aca8c7f06642d345cd8b3e44a22d4caf5147e1e745e845a78bfe002c2b945798c56090c8e58ba289b72bec0788a4288cb2b640788a2088c3119475787d319dd0e0e57a8a3f19f2090c4b18ca886f718ac1bd4375877a1f6a18fc6110e650b3e31a82ce86273d1447842d581c219920fec62b0f15070e03385cc824300fc2bc40c981920c4a02cc5f700b1035e06681c281a7166406b404985aa1a2a00ec5f90039002e2b1800a8067181c3b486d72032012459e400b8abe002a00acbab095a2f3458387611bfe2e72005c55b002a20e44648375002a002401981fd1072181c3b485430bee3b04123800b119627bc1b08cda8017150c0058207062a1dd437c87690dae1dc4323876b0dc21aec6ff8121063e0d8452080d313c10d8601786d7062a0e144bd431fa3b625ba090ca1d125636742d390b723460cd42d481b102421d9c19f400b935a002c5b3424785363b0441c86070bee08fc7df800b805e1da436b8315070a1dac3a180ed020a18fc19f800b06163cac1c18212847f353c2738d8483fb004c2ff83711ebd00ce00a8607100a00ca069c697043d00ce009889b179900562ad800900262f4430387750df21da436b87710c8e1dac367854309b6005467c8d9b12d6315c51f8dcf0bea0c547608105216e03cc1da833f075e0ec40fe823f0ece1a94248869b2106084a00ac01306ea17fc26d8bd10c0e1da436b876b0e620dc42a190190bda083c1028209063e14a400a8033009326c40698b2116d6179c59640158c0e1da436b91510d0e27cc60888d1119e3cc419f80ed002a0b4c1b04033874a1e24024811908b6091c82c808300663b9409f8461142514a6294853489c3139c51644db97a2181c3b586cf0e6221941918c570bde14d2232caa7133206ec57443758ac6004c2ff83710a860dd427081eb1ff2157c2ad86070ed61cc423284db0d0a20e445a44e18ab613823f0c49521051c165e98335160d1a5e31588908a23229c5ca44e18abe13841ba80130a86181c3ba86f90a221a1441c8c59163a274c60688bb15091a1630387750df21dac36787690bee219476d88390d0a03c40b68a4113de0cd44d64685805e1b5c18a838513322b5434b897a8a23181c3ba86f910722c344e28a7317e622ec5d844e18abe144226dc6070ed61b3c27084da8a23004c5e88311073618ac3f08c3289c340648028af489b7402452f446589b62f421bac0130ab6119430387750df21da436b876b0dc21b3c2ff83710e0a1a1441c891d040a138444284b70a2222841ba915311291a1600986070d0a1da436b876b0dc230cc43d89e313e62674516814f0a2121ee0788ad91556179c54b47058026156c3f78bd08d0b3a6c5e8446588ca181c3b587310ab6) (ReplayFast.packedGroup 6 0x5601e800b11f618043b886470e7617fc00a8033180a3084611800906260dc40228b1501a2159c6124045874a08941f5854b184900ce00a800b11f618043b8873b02c200cc0228107026a302400e8567182504d600a8033008a002c47d86010ee21cec2ff8647007a05841b8810702ca04d458c80d10ace31020b2c8fb074a08941f5854b188204d620e842b20a9041e2ff837111f618043b587310856229c1628c3c808b00546194033802a058401e800b11f618043b5873118ba2e5c4ea8c0f187e00cc0838b1f008a159c62f4045911e244430087750df21da485e876b0dc21b3c19a82f507ae011418b92bd188e451c2604107874a167c8948984806731744538c54802b00f40058015097e00cc5d48cc1197e0c540a84033801600f40838015097e23ec3008033244a00242b3852d0ee2191c3b48f59160a03445e140338486350200ac03d001623ec3008769002a078425f82350066078447d841d0c021da409a852d11f618047ac8768826b42f450089b88067331c2738cd6802b00542b38161006604d42968107001623ec300876902ca3d6420e87710e761da485e8a010b5d059629688fb0c021dc43b48f590c8e1cec5ef80d10af100560b08033026a14b4083803d001623ec30087690dae0c440b28c97002a3d644e285e717410056296876b0dc21da410f8f59113600520b2c839047d058625f803c826b00cc083803d001623ec25f81350ace244430087710c8e1da40b0816508c229144d79083092a28420b2c7710c8e2fd45879083092a2f3a0b0c7710c8e2da46d09083092a354209ac6010ed2063441c8911147a11845f84033820e00f400588fb0c021da436b85ff097e0dc45e88033026a05842b38a3f1b36041420e816482c31dc4323842b02c20b1620e905482c32dac6d187e11aa504d609a8dcd07320fac0b08dd1058e35da123c009198608942a54107820e00f41d2800b11f6180412388f30ed21dc439d88fb0bfe0024112926f06e2090c296854b1eb22f0a121c9111782280c1218d1a848f0e94004859f22521e8a11ac911176627c42308cdc83c323ec3008769217a1a1c66f847119fd041e01e8107037318a42f5418d90723662083c00b11f618043b8873b0ed200f408384bf031a14b40dc8f590b5d06e60c685ff001600f408384bf06e223ec1d286010ed242f419b86010ee2191c0f088390372173429b41e18c021dc439d85a50a9600a41028225242e353a0c6c00b11f618043b5803d020e12fc1d286cf03c2271c86482470b3e2844894818c83c3078400589110bfe23ec300803d020e12fc1b8824317ea08d45e742438ed61b3c3b48edb06c2432211ac8fb0c02139c3b58731114e0e943b88647092a174c1778db3044a167c09c41e1801623ec300876b007a041c25f83a50d9e2f7486482471aa2167c27591291b2106e66ce8d4f0b4a1f52083c03d074a002c47d86010ed61b3c2ff81070b3a0c1c25f837117a23b6c1028139857a0b1483f8f18820f00f40af800b11f618043b886470e121dac36784bf17a23b6c864802f026e04e420e8165020a041c07b8a13148e19d424a86550ba647b422041658ed242f426141399aa6139c6c441379aee139c6dd41359b3e290c2f38cae807b002c47d86010ee21cec09b803d02ca08d42778c0702ca2224005803d026e059447d86010ee21cec11a84db0bfe0dc409a89d3134240644da413591f618043b584ef0eea1be43b986490ee21cec36781b303c20f6c17782cb171e0c640789293064e06e409c81350bde0814026819504de08dc121854d083a106c43e913284872c7c80c8c54846b29345328a8914f6090c80c85671509059601e816509de08d45d5805913cd0e0e5d68bb3003a2ed211ac539001623ec3008137007a05941c18485046a159c3b886470b52280c0688a048b531dd437c876b0d9e1e740d983351785121629c8165026e00f400588fb0706159c30084ef0eea1be43b8873b090a16a42d645af939200744df45ad938e29144d788650b4f05b419a4485890a18022bccb09003a2c4229cc165007a002c47d86010ed61b3c1c184ef0a721e743f745399072283a242c7750df21dac367879d03661c121c1cbd100b20e6a0b2c03d001623ec300876902ca121429683831eb2299a1c1c00b11f618043b4803d02ca121429683831eb229a2242c91114ea2b5c4cd84619d820d8443243838706002c47d86010ed2059409b87710ace191c242846111d912162d38a5c8707002c47d86010ed20594300876b0e62229c26e4165890a2af201ec00b007a05941c184db91f618043b8873b252213bc60b8c29186200742b388e48707059401e800b11f618043b8873b151229ec2b3824282cb14e401e8137001623ec300838302ca203c00588fb0ace18043b8873b09de23ac667801d198d059611487710c8e13bc2b384db02ca2d0c0688d1082cb1dac27787690dae1dc439d86e102ca136c4b185788b53282400e8a148af3322c00e8c8089b728440d984da87070e0c45845398b5200f409b85790a7233022d4c03d026e15e455e44db8eea1be46bc833516b50e0e00588fb0c021da485e84db026e00f42bc800b11f618042d485670c020e0c3b845a98ee2191c52e85670b4f2bf43f08ac88af308a400588fb0c021da485e86d709ee15e466f868708e115e600588fb0c02)) (q (ReplayFast.packedGroup 6 0x546547888314a5014e08385f70c0600bc0a88313033205842058873072a1dc4323856700a61a642a1818682c300bc0a8890504660cba0a8c107005e002c0a882c50a7a058486587d082c3220c8618b7a82a317dc0838c97048e00f60058653005f00bc01e811d00160544019840b02c213bc53684cd14d105865e384cd176d05460a8840b05d5054626984cd17b100be08e803d005e0c540a8840b11b213342ad881a81d303dc20580e881ef13bc27384eb15b903a607484d3099a3532074cd0509923422017c107023a002c01980f7043e17dc301876b0d9e4324895802f062a1da436b86e1201e05443af869321020cec29780e904f103de2fb86030ed61b8489582050b3e1dd437c83a51da20c543b486d703ed00f6005803d01ee00cc0a9c16111b503de800803d823a14cc2fb81070c061dd437c87690dae1dac37086cf0016047c18a912b2192081410985010066102c207856711da236407b84ef09d205b43e1815319060cd401e8b5481ef44ac10283150bee180c3b486d70ee2191c07b82f30fd62a3c01e862b1122294a179c4e7092a1fcc5489083007a295a109c213059708fc27684ef058f13a46ac423f8e062b142738adc84270474083800b023e14cc0af80f70426087c8074235990a322c5938cd92105084e2fb86032256081408f853302be03dc18a87690dae0e940fbc789081e00f480740f7a25617dc301876b0d9e432401783150ed21b5c370888307561a4c450833d01d607dc109869f01ed0476083800b047e08d408e82c682c313bc32d411d8bee180c3b586e1023a0bcc00484cd1eea071c0b042358bee08d211fc23f020e0b2c1628311063217dc30183070c56224452d84e916e10c66188800b0596071c005862b080d0c4616282cb00160bcc26e43078a562bda179c11d0251091e10f824685970b144be41098762042419e423f847e0b1e92884dc858b17dc64b423f8bee08fa123c71d1106431211fc00b0e8e08d6301876b0e62043a083c235047e091c11a823f0ad60b142ad85f70c061dc4413873b0706041c18a84cd058e13bc8ae8cce858f2ab400e8aa8848f002c0cc824705f50b162b3823e848f0e3c3f1421b8436090211fc235047d090e29392c6847f17dc7ba84b6846b332c0d1c00b006700cc0c6c60f0732101a094c1d7074a21e40c1403383ae05f48fc8144801700cc00584e11425002e00584d909a200cc2ff8d1d023204a456c84e91b1104a625f8371089a04fa019c0330016063409489cf099a102c4e5418d825200cc4e785f51eea274a094c00b0066134461484e7187100ce09480330016102c09ac405099a28242738a18825300cc9288fbe8067002c01984d109b2063409a81290bee180c3ba86f90ed61b3c0d18b45069608d42148ab2846b12fc1cc8bb907d6432468f812f0669068e205818c826b063400584d909a2102c65b4033826a0e8411a85cd034600cc2779251141d00ce0d180330bee3dd44cc4235801608d42058694846b17dc0058f7512bd068e0d181350742173411a84ef001613449288d4e846b17dc00584d100663dd456a41a38016135c26880330bc504d6019800b026a17dc301876b0e62229c228840b034613bc0daca09099a27e20d1c995099a264a09ac00b09b2134401985f70bfe180c3b586cf026a15ac344879d156504d62fb86030ed61b3c7ba8134806712fc0058033034617dc30187750df21da436b876b0dc21b3c39883a5036a08d47ba85cd138908d61d283151db608143c488a71f7e167c2078ed1007a07864ee84e713bd00f6010803d050a08dc71f8388836b17dc301876b0e621a54453840b12bd04a62fb86030ed21b5c18d83ab067a04a48e241a380160e940c6859f2252135c26c84d10816345a0c6c00b09a217dc7ba823e806700cc1d285f7001606342e68f7513dd06364f684c913d100ce00584d909a217fc1b883a50bee0634112855b0066180c3b8840b0e76091c65f418d8bee3dd466d4139a262423a029c69910e61b8c2f280d100a6117424c8b5680670dc42b783070b3a04e200ac11b23f202940ce8e92801700542b58033001630ca0b7c8d71501002e0198015001623ec300876b0ade25d430087710c8e1dac3a18c55185e31640b4c5a5108a11742e74033802a15ac019416196ce37fc64841379a9e13ac6c740338066005400581190bfe12fc1b888fb0c021da43b586cf0e6204dc08c8fab02c226244538a3d138a14b47ac4161889a229c7268a1d17b6048c8644137826e11340df813f147d00ce00a856b001623ec0b0803314a1041e55084ef198d00ce083800b002a00cc0b088fb031a0bcc30087710c8e17fc0da84ef02d20dc44c4856f08a905a65078119020a26240d981a31f0a098c0b7816912c63a644238f76836b296c068856f15ed063664b86fc82cb059427784e91a9505960e08ad082c3041c00a800b11f605840c68cf902ca28fa0c6c1bf0065059608c88fb0c021dd437c8105131215bc13481b515fe3e8c17a8a5e82c318043ba86f915b2337c2b78510820f041c2ff800b008a0dc447d86010ed61b3c09a898913320fcc4e2413597b62b543ce8a1c820f002c179804517a2219423285ff06e226241cd404584420902019c00b11f618043b486d70ed61b3c0198c970ec900f60108285040500ce57d897914861e745e887bf09ed) (ReplayFast.packedGroup 6 0x1382109c6291d7624ba0d6d09121d6187a045c611142e18a40d7808b067206b414b86b108aa17a42d1852b042608e4326818704e6058211ccdd31b4a14646f542139b722be4656871718b50116022826304810116131926f008908361e88922835b0c940cf8620808b098c4b1801106aa0d9c1b4801307ca09b412d826904c606b42b98445081a01120d6c56b081e10ac02240498c1e37c408d819d10c50116420811902b60114101802125a225fc4c3898b0b4a0122022c15b0232210414b90eb067209540228213168101160d68045142d06b617a828a8023098c1208010830b44a45f040bb852642e405b80bb0b861414312401180221782059d27502ba069c3114011872a183c3088011003602cc30e861f090642e42c740b38036170c2e08293016500461ca8467072a183c308835507ca004430e861f035a0f44171858c80230d543078367002205661a1808d9be21882008c5c10746023430880110167115c2c8404988aa01240594011884a004203cc159034a069c310401186aa170421785c30b460da41ca8013074609b412d826904c60d9c1f2827102b6070c13a857308620cb41e8819f030a061c00882391606360426d8a4b00f206cc7464011955e33f44fb8d0119c2243c6ed80111bc208340228421059220fa13ac39506aa170c1d1815b04e2168c136825b04d20d9c1b4801307ca15ac13a861b07a2067c4308af084eb02cc0d7825504ea26cc5a8831122f5049e17188d307a101261958ddd053e136c093804913ca0eac4ed432d816606bc12a827516820cae29c89b284eb08e4109425596062bb475c42138426335211cc2f5234601143a989e51002276a059c0b316822cbc5918a630e2e2de2059c2391b0202cc66a4239842602cc5818dc509b612146594213955e30546378ced00f2084a114d0a30c3901161fb8f2d1c42048c7be4013808a004a065c3f30899004e009855b002608a406583550659084e0a78ea68197004c114896300260c4c00983e5001623ec114821304b60d9c2b5840f019609c411c81358c061dac370813509b213441a58c19210232da11cc6070ed61b840b7816121021aaa10bc7b51e71084e00982290659059e22b848308e103462e18748802703440b3821701a2059c8fa801304260e82068c01307ca002c3cb85a88027059c00980d1075a059c10bc55504aa3e72068c3ad02ce47d41f2823906560cb43088205042e09d43e587fb00e2164429d87310b5a1d4c35587c311da061c06888028027004c19582750c2220f203ec07d0c82198a2d6c7ff09d2250a2d4c7bf0aab059c196454b9f3a091401043ad875a059c8c343ad8b520e821a0c5bf1bfa2a8c1a084fd0aaa0f442b190a505c60f521a0c5bf0d42012c2c6834121990e860b391f50595059e1f283550016059c29e846682cf12fc0b3414b806e052a0b3c35507ca0e8429e800b0a9616fc12d85552136117c1d683d50c1a059c1e8828d2171152e2d6854b154916b62f9824687430e842d645e184c60cba2d7c187112223b22d6c3550b530f9425f862b001616a42df80a3154613f41e8834105c6155484d83d48b5323ec355854b830e23b40b0854b02dd15e618d83ab1e61152e1d591848a7b461c1d0c26312c5032e10183a080930bd491a83d7204a390482486f7019610d43238049234514e60d98a628a6f47dc8af858a8a5f2c042778d7e89b7136c525452b8fce0c42220c4411bcd144654f81e70a4511ee6f8811b033a147a216c47b085913de9368564846b08d4633414b82960602270c0e50179115660a89f716821154670414ba21a02940ae405b80b6052a26dcc63020a369a25bcf95086e381a244d0651caa10d4831448580f2053c74544718b82188a232cacf09d2358a220c4411ded038e291851f01c6178423e84ae88c3376c21b8de088bb3914827843520991156082829e889b28144fc849713fd110621c84351ddd10a62198e0c87e70fcc51c849514191016852915f0e910c060918fa681630c0405843f38926126450a43018d2a0c021d0c7cb234d0e6e31b91e4871f0b9414943839c62407421a901a86c30d8471a84331c650d8621b843920550cf671b902d086a40ba0f4c0a7016e07a219bc0bb0a090c6624483fa862326cc2678b6c860f11f428f4301860213542638a24860328ec2678d9685e707d403f92c485d746448af9036858f0b7c2e442c591be1ecc26687aa8587352c2748ac0848f23e46ae84e51acd08ce1ad8ac884271f2404941ed83da13b416341a39352139c4d2419989b2133450e4187830e13bc88a418794a613a45aa416182c213bc1194161990613a454741518bea065c27481c0828b17d492481f281d317d47f0402f840a0aa2005c02f001603a4019816e823b0ba430f40fb840a17b2074c02f0271014e17b9100805f00bc4dd81a3005e408a01ec07100da0b0a017c053007a002c01780e901f60474083c40b11b213340b240e9823a014c017831301d103ee0eb83a3030605840be403d805e066401783a10bee002c01e832f030e081490c403d8bee00f47ba8f9a80a700bc083800b00a617dc7ba8187033200cc109839502a217dc30187690dae0c6c1d58e4b067a06bc07d814482a3054427784e9190505460a8823389ce2a42109c32f03ef1504894418789ba075c1d1818302fa24c40b0d1770601))) (q (q (ReplayFast.packedGroup 6 0x120c2c5422187d2162a0eac1d50805049e215845b091902ce059801f024e18b41e0863b05be0c3c2ad8f32835707741cf817c824f156c059801f024e06ac44683c107f2068431d862d0ace248c17488ac836b0b0c47641ab824e007c1e0888d0b8a03b40b3c1f107f104d69558348824f0d6400f40f383ba0f62076c1e305c102ce00f80b306b20f0431d888d0df60d3417181ab002d02ce059801e81c706d426c846e8167159c20583590782059a024c3c10901007e00f81390092094c005839f07d61ee405982530092002c2b5837a8093007c09c840b259a165c129801f002217fc2b380330f720dc4315912906ca3c5c29b88fb0092180c3b8864701c61bec09387490b46170c2e085cf0f1e19ba071c8fb173230944ec8c4118be0c34196841d060210fa00fc01f0b3e038c858800a81c70cbc00fc01f04a6038c005839f002217dc800821f0c061dac811900f0dc203a495e814d222503a677c90b481c7007c00892cd01c6159c37d82710816103c2ad82910bee17fc301876b0dc203a4076875d2102403a076c5f70c0603b44508cca81d317dc30187750df21dc4384876b0dc21b3c5f3831b01d23b6a076c7710c8e1c2411a836709d62cac3f08c7681d303a42758b5f1062334a074cb7f106233ca071c59704a603461cf89fc803f159c129801f00161ee43fc80b38ad6195c023847d03ba18e41cf80e3095e071406c861b0165007e00f82530bee165c3dc912901a21bec1cc8271006604d200fc253003e0e942e6401f8bee094c0088221001603b4079801f0ad607741cf86010ee2191c39d876b0e861fe416e87bb06d2139c63880e90ab632221b4cc8f18ea00742ad8c9a85bb1dc439d82dd09ce2d4c5a1801d0ab62d6a16ecb63168e007414ec55b16e5007e0798253044203b418a800b03ba0e7c2fb86010ed21b5c3b586e124f605f48bb814d23f2007c3fc90f31d82102c912829d09ce284c6a9867f076a09a416e429d9abe327424a91bb053a172a079c2530bee18043b88221001603b43b490bd0e761dac370801117a200cc2b580f306d20dec2738b9d178e26f40e7810509810dee0ee8639073e038c3c1436980222f5c5dd801d0ab62f92079cb0709ce2c2a076c2530442002c2fb86010ed242f436b876b0ace00445f38315070a00cc07681dd073e1b840be814d0ff240f495e8369193d03b618a86cf0a662e2c4c08a471b4643242b580ed01e6041476d8d4709861d7c103841d082a14c21b4c4e7191508862b38253002217fc2cb92cd0f7218ac89486fb07321a84068803306e2049c3a485c10b861e3c291903122f2027413740d18b2e44a41cc862b0f724b34224822101a21aba1b3cc6718ca31a49348c6a86cb0e4422b845e86ab17cc2fb8c50869729642778b56865b437c7e183171805094e1968fd504a50cde1b581e300be0dec2b242538ace041c12942d982d22422129c8ed0ad6094a074c5a520d203a42e88bc716a630a414e8ec084a7156c12988fb0587236416c8365046643f416142d989de139c0148ae10b4a2b8a129c32d04a60b2c316855b11f615ac2b3859722521bec83f82d906d60f9c1f885230c3e123c2d18469061b21c468f84d114090b9e1de83930c5a451413483fe84a7165c196862d0c260cb42ad86fb20fe159c008825305960b66207862d0ad6159c2cb92cd02ce0f0c1ef83e104de148c84e874b0cb1059e37d862d02ce1d242e082e707f20c3416c84af25350b9e0e881e505cd094e2ad862d10820dac134826d07ba0fc40b387490b460b2c12980e525360b9a129c48f11f618043b8864704a60cdc2e78acc866f13a46158bc900b2282a129c7710c8e13bc2e788ee81a7034c01b8252865b0cdc19643438686134c80f434397b213345de433780160cbe20792cd0df60a1c010432d8022002c207832b8596165c9669129074e1bec148c29100410c6e6458ca5192a32c483e8c7c862705748a04311850e495214bc3cf06a102de848829721d620d405b833685f702dc1e7892285db045c05e82a7879a2172120c241054d012e025848307a90b9e966821a85c702945be429f88fe11f4311428f87920a3c176421b8b86170405e417f9e8a103410d80208167077431680b302fd0a4e31683c325450a2e2fb831b0c9509d6022800a849f129c29142418482135c26489a6848326ac2688b6484431bec093c12702cd052e6c984d1146d004629e8010802706040a59112802300442b084bf00262bc412087810026088491c82fa844309040088221117d011631585bf2572028c55182830089090611091e907ca00442af8341049e0e8c1209128849f004c1f280110abe093a12ac5f10bcd088625f822084830c4c2d0422180262bc4008835500260f942af82410442093a120c01106aa0f940098241049f0d0435588ed02de061c0b0889d0a5d08a631481ad0c2a08a211cd2a50b9101860508060802312fc00842298c5216dc114825083ff16442c585c303fd056608c813e802300443bc8013023b119427787208117093c173811c808b13f41e8401184c6090425f80450ade09b41b3836906aa004c1f2801103d602c450b811922f5004613189630022004c1b480450ace0d9c50b83550ade0024314826d04d20f94197861102b206b40458f1b0012084c27e82390aae14ac8bd42398c5217a42de8e391082) (ReplayFast.packedGroup 6 0x80e00087b505463d220f8ca6301e226ca09dc88d0b8a0f0431d81f1027613fa0f6c5c509fe223209dc13b24cd07a612585bf2561077e24a915483ab0f1c8de41bd842a1c920d5c84b08cd05760c6923082a30f042e281fd0a26092405e4147878217140fe87e5010905061e38266824f103401041078b32103418880208107020c0c040f780e21b0a077c6e1020d02ce00880ef01ee034c3168303024e040c05980d10b32050426b89cd24a2284a0a0cc3b028d02ce069862d0606049c08180d10b3213ac61d86030ed625d405940f781ee034c07781030bfe40640a0824080770c0c3c686570076071207bc0d301de040c07b41479eea35a2093c39f06d60752077c0ef024e034c06885990c0e1dac39886e10ed21b5c0a381390bee3dd481141478606034c1cf81dd129a07143c183a9020e22f429a88a70bde278c61983b51925041e921895481df03bc303876b024e118c0698533020e03a458b83150bee2d7c3038769217a1b5c06881410b4226945a983b5020a0ea419f81c501760bbc5ad85890a8e130a083c127020e181c3b5846309d642d2081c7f90205049e800810781a61fe4069810383ba18b428f84fd01e903de06989c306ae0d0a07ac15d035503be2b780d3073e06e41cd80f517ee157c34a81390bee18043b587312002118c45380ee81eb034c18781dd038a1e0c09340ef9bd62e22073c2290379034e00880d28073482401c40d382a602de07d802d805a001c26e405d8c520172043c62b03fa086c30e861f09f619a202ec595245900b6008805d03da00b402e8151010e13a4069402d80ba00b405b859901ce06fc02d835a81cf06fc02d8ac881a73dd456540598c6a07f42db879700b1030e8de8f4701850176008805d09ce03dc043c19700bf3dd44dd405d805a02dc2cc84ef09ce06fc570805b8b7e092c2b1805c80b320ec101861c808b040c022402d80b200b40f6405980b200b4008800b14e213ac27788cd154a17b480c8a590bee083c0698fc315260eac8e2864501ce0a2a016c05f00b200b40b785f70c0618ac02d80590016034c13a402d805a021a073c0cd01cd02de129815280bf017c2af8087837e08ca02fc55f005b13bc273802c80b30a140038f9b00be016414280070ac6002426984cd0bc5017e2ff828500b2021c18180b7000e18b4321805f01ea03bc14840f5873a18b41de80c307fe07a449140ef81de06fc39140ef86aa2ff486f81bf052d02de14280b706d615bc34a4087850a0a440a38291050a40641a5405980b20a1411f405983be0c0c321862d050a021c2a18291020e2b1461685f710ca016430080f501de289c3b5876906d6238439886e10dae11cc1d48529227e321413c918c820f0a1407b408783be0e74321862d050a001c2ff8291020e017c14f8a0d158a0164616405f86060e741b5857300be0c6400d8086853f181c3b587710e86191c16c807b1ed9041e14881df0c860a141aa83030b6a098483f867d020e09bc5fe836b0c021dac39886cf064637ac14bcaeb01e2289a0efc2850522051c14882850c0e1dac231834a828f13ac14b408786060dac137839d0d0641fc04382bd0c1a077a05bc2610cfa16d41878111016e09bc2af8201028d08fe276823e852f0a5c80c8b56852f13b480c8a52852300441428a7084930f041ac824911590a36955857a850b001c26e824d04a622f44dd81511ee9094e80c8186849b00440a94245859e13e42528374846b18ac94d42038b3a0bf20e9c309058106d631c870e82971e343be4127a4ea06aa083c62d077a0a0443692b50f2a16ec14f8824817716fc55140b78eb2044485680d50f6102ce0a584c909ae2882057c95d09d6244a003c55b000d016e2d786aa803f0e6482840078ad602bc083801f00b6159c25580b7074a031c3c4840f0176001c010869524fe09141ae818104fe45944348081017a186430b8126800f007c05981070ace02bc05b83a50f12031c20780bb081e1e2425580210856091400382b7052e0c4a05dc3a520a20a1401040b780b602bc083821f003e103c05b927f017506b6171801681772414010405b803e4b3402d840f0e4a008202dc107015e165c00f81ad01664b3400886fb017609c4350828d00b61a54303876b0dc2403c800918d23760ea40a683511f764aac919405b86ba4594434823524ea41ec307861d0b82086c0e9805a835b094c00f40af8ad6041c31580c7003e06d42b381c7015e0b143bd84fb0c56031c0fe81c705be06b4207802104060bb40ae824d03b61d3435740af8ace181c3b887090ed61b8400f8107036a0044059862b018e07f40e382df05c2028405680af095e248c1d482911d2a3c02170c40f003e041c31580c70ace06d40fe81c705be06b4161d27f00410a4617482c305224a0417041c78c56071c20342e199a2139c67441b5803e165c96682e103fa06d412d811706a208d43bd42c385862cd2174c36718d90b0e59882c316650b96183852285232eb41488ba884a74b3412983be85c3165c083818d225106d6207854a820f041c0da82ca85bf0f1c08b885c836b0b7c2b3856b02a206d2116c3c70c3e248c172822c800f0d748b28617000d0b7e0598011259a103c01086fb050e0caa16cc2d90d310b7672786cc85872cfc9348b3a85232ed45d592691765094e12284a0828f0d1c0a342358c36)) (q (ReplayFast.packedGroup 6 0x322202ec267006217d430187690dae1dac37085750a9e04e201cc26701f6030a018d01906b500661878473061e00c409f801900ba1294254803902221d643d881d28073047c8bc830f006216542af80190ace15bc2ec80b1007209ba058c07120fe163200cc11f0ada15bc058856f01ba047c06d813500321e4a06dc0dd0ade047c09a801901b5037608f8031061e037408f815881bb0ae406e805c827f177c01840db823e08fa018c713023e00c406d813f033a0b8a06dc031061e0fe408f89fb0cfd00c62b78779061e047c132803104c2036c8e783f9073e0ea4875802d02920c1c227818d1626053459781f10dd9036e08f80db057106363ee819301e22e9a0a4cb0114c64b3c54d413d8b320c4206fc1a105d103567c081331c1903162eb80ef0db102ae20e84cf04063d92045c5691b1d010e1ce860f0c22425c0f58275073a183c3089097056a109c06f81eb0672067c3ca85610422038405f80a10c1602ac13486a90d5a04f41cb88430536162c2c8861b055e0a1c06a8021001222ac0118149068e022c09d80c5008605a470884371f6105a621c8428808707d41698195097a1a9c882864f02d2010c14286eb04f1010e72c80431cc105a6098911a818b07d40a482d3229e117422086811f6e3ddc7dc81910189037e05580df0b6e06d206fc0ab0c2205a422f8397031a1dfc2b940d581560e743078611212e07ac28880a101aa037c15d8287077d06d63078611044202aa0b4c60f0c22425c1ce82b508ad02ae0b4860f0c22425c1ce81eb01561444050822281570e740f5860f0a2a1aa4055822282d3183c3089097073a07ac0b485150c1e184484b839d0d5202ac3fb823882d3183c3089097005a05a42b8811c835b3da46f28e1c82d30e743078611212e05a41cb81eb031a144406f82bb053215a4904418d8c1e184484b823882d3183c308909701aa46b20aec1db0f121e3c030883b054d04f60ce813d022d051600484d306c9011e01d81b5008d049e7548363003e0804093410b872e414c1e390511d92069c0d6861e80bf00445f34013828a017c00984e7021614cc0b481d7031a057433c81bf05da07dc2fa8f750ac635da0fbc267097635420b4c10b04ce004c273814500be038c0b484d111fa06fc1d98d5082d3284c0fc8a088217004c273805f028a042c07181d7031a057433c82ed03ee001a085c40b0026139c0a2805f1a9e24342688a0f03ae063433c83570c560df450d87ec8027051402f81690016099c08580130ad60d82009c01305b905a60b4814500be065c301876b0e6208c44538d8909a228b2118c533032e060c0ae803705da06fc7ba85631b7505a60a2805f058a05740b480070462071a0b4c14500be0b143a3815d032e180c3b886470ed61d0c6da8d5b05ba36dc0b484bb1b650b1616283619b0a134451442c58816001c16287a485bb00242668d8482cb27d4894405f85ba05942fa805e85bb059426688d90ad613720a2c35d06c20b740a28f7506ca14fc00343659fd200221b0c35d0816408c0a28f751ac90d7627584e50992352a1adc01120010d5e0be874d07c50d567d181231c890d463d48388869b44f4807434b874a01ea1a4c01106e10d1e131829081070e94041418f831e439a084c5fd02110d0e151913c867b0bd407c433189ee11f495040418c061dac3b886bb0c8e41e402091a2865f01cc5e8432d84160c5c40b432b883a133c09640f38cba370a044c2050059004e7ea862d212a165c00940478cae011c27e808901e5004e1cf8013036b06d410f43238c5a3f4218dc9bd09ce270218cc2d901650c4e28a86ca861b1074096430988c20302183cfe71d9a05ac7a543039a262edc63880e30bea2062149cbaf09ce2eaa10ac52d042a15220e8c1e503a20a4c1c880bc811b2034046405580e22f42013c02700aa44dc3c3430187de0bf62b380088437086c8df42eda4120082174c48b01790b8e09a811a85c3189c81b90a30c3d0a96105866723d50a2e152886b0d7903e6145850d0a1203e2145c5cb0a16459a00bc7ad002e141212cc28b1bf5094e6df84e71af50526244814904a5085e26790d8825b0ccc08f810504063ecc13686ff1cb6400c0968f64840710c421541938406085a0a4c439086e418209dc361067901ce09d807187820d6403881490c2220f40a3407186b204d403880730156045c72b859104b2064a16fc25f00590b661c98edf09650b562b48008859f0a8c8954225844a001a160c46306610af677892ac856f0e5c82842a3840a001a14fc00700110a5e82883c7100d0a461c18e2f087210cc716428b9ed63d92142c4331bea049470642799c3e10cc70d4061872207f440e80bc8033006403042758906110c28d4231846208740104043808601ac236912284d70b2478442678166002a0c1c18d03ae060a0cfc19f03423922097d17b1d1e099c135812f1c05099e74786c71bd9094e72884331ca504c6098843902563c32124c3d5214a340a106ce011bdd02e631380b90419090616a877a817302e427e8232847f04fc0ce811682cf2ce490f8b7a82770d6409d413586b20f04446813504b20d641e0888d0b8a05440b34239805a0472119c239206d058e0b18fcd02c63ab4791422d8c5607f41164229828e054210ac73d0af907a6125805b0b7e340c306861d090e07a2024c39d0091) (ReplayFast.packedGroup 6 0x12644383208007004432f80030dc219ec006831d0092205402a85ed044a018a02ac6e10cf6000c0248815001a009c102802d074a21fc8074049863a1b8435d800d00ca01a433b80990546018a001c049001a1aec032806900aa001c01680030cee05da001c6bb004e000c03280691066242c4a0896f0b2a40cc275895680ab1aec10284470a7e02644194049a4c2009e013891309ce2512013c65100922444013876b0e861b84008806b00d2015402f809680ab01540248911004e1dac3a186bb001a000c032806900ce250447388370ce60e5c89480ae80cf159c03580691302017e296858080ab012448880270ed61d0c3708011001a000c1e9800b00d601a44b5806311ce14b41e3896f0e4e160a024c0270ed61d0c38c86e1001a000c1e9800b0022019c035855b12d6018c1e3830b0b46189402a893a800700340018603001a17cc4888003011e0124303916f0025015627984e2809300342fb802f9102139c43b4003811e1dac3708049005e017c00887430dc201ac034879f0006018c1c9839b12d61604296855f1221000e3a186e10d7600340328069016646e400180310cee0152031c68d10bd017e006896f063222dc33d805e805f0044017876b0e861b3c0318ddf001a219c06e889680c701cc1dd88671302018c102806b00d239ac190402f8ed6025445b86370b3642bc0068007102a1aec0328069005d0256008876b0dc219ec2b38be68093023c024876b012a035c00680b301b625ac45e895709d6242a06ec2a31db5036e00682250129035e3a1806b00d2160418585ef0b461c64370806700d601a4316861d0c3e13cc1d483bd09c60dfc4544095801a02cc3b587430dc2019c04a830b0b46035c4458833039e18b431e88ae81af0034003820500221d0c18585a30dc2035c405862d0cf6187c1de881481af1aec04cc06500d20aa204ac00d0166025441986731022001c3b586cf040a20a404c863909ca20b204cd1d71db6202a04ac00d01661dac35d806500d20aa41028095001a001c49d4095801a139c003890a80c7001c0064049801a1dac3a1808f012a46e402480312032004402a4049811e0d64047876b0dc2025400180630091025e5e8867b1165000e0068319102a19ec001880a812b00443b58095012e0cbc3b582d90dc219ec03988b2812f003403488e70ab6244204ac6e10022217c33d82d9115d023e46084e71189009e00680130c0d003609e808f004e0032047c095011e025c008880a812f023c04a800d012e13b44164097811e003404a811100ce019404b8791036603c40b886910da21e745188810812f176c088408f8222404404b800d011e0444276856d12c1025e047800d00ca01a44a086bf0dee13b445d87bc811f044404785db012e28c43cd40978222025c04785db013215a43e0409980ca01a492c408f812e0034088806500d206cc078808f1bc6053204bc011001a04442ed831b0366023c0ac400d801a1fc427387e8812b003404b80950fe213943fa40978022003404b885909d21f5a04bc06302221dec2798627001a025c04c83970ec601ec4dd865109b902663ef84e91151025e088800d027a019c035867b01ba1b9c38d84e30fe223140b680f10dbe1edc8438880812b13a427788fe804f13bc460400d801a253c083800d801a009a047c06500d204fa013c69d01b500360af809500ce01ac03485010c6204e41d285dd1c2a0034159817f1fb605cc7a78feb029241042918431004e112c71e400d9ffa00343518502801b018c3fb806500d605fc0e183a51c2a0ab476e829b0a02057c12b8ee9001a3bac24380d71d7a076c0cd828103010036032806b1dea14040af818d011e026404a809700d6019428a82cd00023bcc74b8433024a00320c6c0d71d7905fe7fe863108b211e209cc13d002204e20a4c63102e63f1417290ec827315c409c8849109a202c428814902b315b4433414980ca01a424a894105ea477c2e941398292056470a806500d205dc09c85670b2e1564488817f1182246448989410d7241a20bfc06909ce238c4928945129210742fc85a5042904e609c890b09ce24ea09cc06500d204e433b86bd0da205fc4898ee1063e21da0bfc06500d219dc35e86d109ce3b84518888082ef2084273882882b305240bf8159113e05dc35e86c10d7e1ca43ad86f7031a22dc869855d115e37ac488418d8c620bd419a81af0a46123c2e9417780ca01a433b88af1282159c45b41498c620e642038399029205fc0ac8177114a133c451417f80c6019c03588150cf61b9c38d882909c613cc3bd417782b215841cc88a3114a019c0328911085a107477781771fbd0566033806500d219ec48b86e504161afc0a689410ad2232a0a6c56d0ad225ba0a4c06500d21e9c3c887a10cf61b9435f867712821f042b387cc827f25049278334827b4084088413980ca01a43384111929e041e273891e81bb475433d40db9266139c48140c384ce036c06180d281b7036c018884f09d6036e01880db1d862d5a06dc0d304ce030e1d2878900bb04f49308083004100e60598ccb006200e485a805d24c2099a01cc4eb007213946a5403980ba034c2758031084613943ba8b550df205fc01c8bc880bb017401884eb109e099c06983a50f12041a058c4d1020a15e202ec1bf04ce00c402e88fd020e2d4a02ec05d0ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x2ebc8b382f70ac20d7c131825b17260254096404d8ef20db4026835f0072013c08f8627011a0104218856105d6023c028805318860c346d54053823e10c424c81bb00a6107462381051f7208347c24053a0d608348014051a1ee360a027c4cf09aa360a026c35f023e014c0268041007210c408c856104c6096c13482eb011e018c07b877b009e10e421b812b01aa427c7d8404f807210c4175808f00c603dc02a804f1f66048c7b2404f80060bc401c8051009e10d404a8c391b0e0c5483a841b082e026c1048547218e3e5a04ac003023e00e420c841d188e04147c88f971f723d4c12081b11f09023e66b8c0b0656339a031c11f0862018c21c8ff1026648ea031c05505ea2d8c58d830d16e50156026904d07ee10d48b3405386be09b41b6811f0082189c01c84310ac2096c134808d05d6015408f85610c4e00e4218808d05d6361c61c8cd7062a41d4107820900a6018c25b8e0d02d2151c04d4063824a432436987351bd5014e001914f1c26396c71b8e4501fa040420d84170476014a02ac4cf1c26396c082841d188d01063bc836f0ef20d7c0208daf007228bc26a8779189615846de830d1b1501063bc80391b16176c51784cf06be1584625830d1b7900e601c804100c637142b883ee8083018c02a83ef0082023c059856b1b6d023e4a5822880ab01540318d6100ce00445f48c9f011e36dc2f68205005a017c4a58094811f35840088be9000e081489e80670daa065c91440638ade0bf202ac055060215ac031406789d636ba031c0110ade017e5f48b77203236da02ac30100aa15bc020405580aa0e5c047862b072e0f1c0ea90510c3e09c400985a30c0e1dac3a1856f1b6e48f46e04055872e167c02f912900a9017e00382050022002c1448be92256312a02ac10b0c52010686d8dae8073010402f82250082017c0338063001200e402a809d01f60e5c315819700f602dc0058097024d02be1cb862b078e075476492ad0c3e13ec2d8409d80aa02dc1d287890129026605380a90f89025e1d286030ee2191c315923124b60ddc24786c90b9e0bbc2d1851d00160a0c15f4055927a015426e80958c560e94203834b001607f43f681170ef608bc27d815c80ab0e5c49e8055011f21fc0054055872e18ac0fe90511d920a0427d84dd0f1e093a01cc055001200e404781f3037e36ac0f48f751b59023e1ae80090072181c3b581bf0e62091c0f4810e80cf023c112806700a9023e0318fd50c8625340598c4514523fb4078803b15bd019e32180b280bf0104033805f011e00ec08e408f80be2f82033c05f0082019c2cc80650239019e02f8d2d0082018c6e1840b1b72149c033808f0f5e44f476d8ca1056e3132047c951011d019e02f8d2d12a2019c047cbe1023a1034010827f0d5e0df4251878e80cf017c0318d2d040a33b44a88be1023a18ac6c683a500ce31340478ca1080e0eac50b85e70db21b6c07786f51c75023e7e382a10792171a033c01f01060b0a032c3a50309010602f806700ca34b42b5804080af015c83c4075873244a2020c05f16f233b402080631b72082c0478c4d062a3b8481a84b90da61b3c1d482530e6a1afc3799079066a09c403a85bf2422370a03ac61f154618346d892b3036e01d2047cb7904160bd41e3808f052e187c138862b20f236c435e86bf0e521bdc8f5918f04a605e450b408f96f2168c1604075843e2b9a032c0670082018c0329019011e01d42d1856b00e6339203ac075078e187c2b5862b2032339419e8da880eb406400585750ad6339462280030bee0bd480c893706e644ac3228fed0c061624364820705ae0ec43b5877508d61aec37c8335035e033c33686b704fa250403a816b0e222b7a047ccb905ea002403985a3012a19141d4808e812b17cc2ad8d2680e70bd40398588811f187c31580f91a4501965a3806508162dc2032c065168d01ae1d480698b462a8a020c05f00c60104035856b16f236e4650820b062e01a2035c063008215ac035901919ca406402a81970c562244301406b80ca2dc2020c05f00c634b40048b47197231d417a806b040a0a2c694804100e703e40f9406b80be0a7c696406780c6017c0338d2d00d631d418b80091a0e001c10283210daa13ac3ba81f30c0501ae004805f1a5a18b41de83930c26165c00388d910ea0972033c56b00ce36e449e806b0ea22b7c047815100e5023e49e875115be051c039c4ed1b5101ae0358a29066e0152035cc45062a17dc31686030ed21b5c85e8d8509a204141da83a9241a1882033c0670166313418a8b79041601a683a856304a5019e31d85a306b2104c0338b791942082c18b913d20ea1b4c129873f22de03ca033d01900cb158c0df8b7280c7017c0088beb10b62eec0328063161615ac5f180b3045200c2031c0110c86089403140658022017c5f58bbb175e019417a8b0b002208945f18563037e2f92032c05f00222eec5f580650be6158c5f240658006004402f8beb0c061dd437c86c90b1211ac5d7885700ca0f6c1eb80cf03160b5c286849c80cb123c24b81f3002240044b28011083e2eba031c0b317c5017e2b882d480ab36a42758d5a808f0e6470a402f8c46027429040278ae20d22006c1dd073e18e49468047003605f414a88090e55000e00680030ed600bc30185f3122207a4013402f80061dac0068e05005d) (ReplayFast.packedGroup 6 0x44019800519ca2f8c01c804d074a1664894897c809b2dc417a8095009a36a203ac205001e01940198075009217b46724049801e0194002912b0bda311406480490ed61af437a86cf227a32641cc81d516e2022683c91ef224d01d6102801100ca2f8c00792170bea2f5a032c00f00ea4b343cc8007001d00d691f8b6e80670034007c01117d6003c6dc8d63000a2f8401980391b1a00d45bc81c70416285c26787611b8a12540ef904505de33b40ee8322806b2f846c68d63001e36e401c84310c5600140198399225200445f58ff7025216646e28a171b86149c45389290e5e168c36b872d13ea2a8c62683a9134500ce00280331b1a00d462685fd074a00445f58ca1062e2f840078db9225216641218dc2806b00cc5f0800f1b72358c4a88005007206e402981fd1b8a370c04c852700c224a42d282528067003c6dc801117d62de410583b71941003e007859f00ca0012007cd63015600d46e1801117d62de40078ca10ace37140198ced0112313417a83171ac600e424a8951000a18ac04380a9019e094c1589083246a1d4c3aa83a9080e1b3c38a84531b1a285c27984cf083a17e4262403596f2003c65085671b8a00cc676855b012100ce01c8431001e159c0028be1006640c407a4033800a077411a80f4801f00cc00782e6806702746268039000a00d410f80331b1a046450b8349020a133c7d540359ac6001401a80ab89d636c204ec005013a00d45f0409d8aee0012048c40904a5022617a83ab1e2a1bc481a83d71b8609c46dc86f708ee3dfa009c49500110016009811d0122176c002899709de282a009c0d30022054c048850103e6004c56f856715ca180c3b8870908162b442ad8009099a2b849348ac2802725a4009802d043a13bc48083be8027159c009802d040a0224064876b0eea1b3c37c8327013a13bc0c385a71991022616788d6800b00e4002811d0156093407880910a0207cc26c80891bad02ae055800515ce0044537855b016e2b7a055c00515ce13645688ae715c2024428081f30c0a1dc439d876b0e6202ac6f58ade8157159c572801d012e2b8a002c0050ad2014456f400581661584078856d0ad200146c280ab1b6502ce008856d0ad200145f1409d89de3582048c70703510216585803117c501de01682050022034c8958f8e80130b5400484cb010a004403b856711b200640fe862b018e001c01c849f0ab6071c10284e7022e21741e3830280ef002403b80850012132c04880c90ed61b3c04e8873043e001c3ab84f0813b004442a4091810a0064265408580124b3426580818f4a001a03bc225099501d6115800680df0064036d1d300da207c182806f00e901b6036808123a601d60aa821a80e307f4315871f07221f12029c1fd0132021a026c00d032e180c31590191122339201ac59700e900be85e86d7062a3d64082833f0a8a130a00cc00d0015003e00781dd00274084006811c801f07248108af1001b003c112800f0c5a001c00c800d0b2e0fa40ff400d805e004c1cf800d2251004e009800f006a001c102801102a63b040b74035801e00bc2ad83c10ace18b401a80ad045100be165800f000e150406840198c5a0ef41c691110c3e0064026821f016a0b9c0ec80de803318b41de801922220e341c984fd143602f40f282e6801f014c059800f12f90066310848b0c3d003e00c800f09fa195a007c019001e0ef407a400f83ba1e3431681c5001e13ec017405381921dc4323863b0b4600641e0839f0c5a190c1ac84b31c320fec08a809d05de1744272894a8033037400c80710595006600c80db010a0064029862d05f607b200cc0190ade01da042c56f003101de029862d01ba17141e0863b12460b1c05680ed0269014e2b18018809b44443868090806b01c449140198032013401a83c1051a223201ac0b31f3602cc0268019005a014c132826304be00d4209815b0e2607441fc83c5023619fc49f4053873a098c71c8352809b00642af804d01663e6c1b58053009b00641e0863b0aa2044c0f682df010900662ff8573061e00640268077039a07b203bc0b3028a0c3c1b5847301661c7400880b3124e40040448818803301dc00885ff0ae60c3c23980190636078407780c90ed61b3c044913c81df02cc22840dd8166137206dc0b31f350136187817503c60214308804d048901de131802c801f0e7c00783fd00ee1f9206bc34d2001035658c8f591611033e2df84570e910326303801303d2180c2f985f5013f361c2738d50812f025c0034055831611ac06783b90802015204ec82f0062256204bd2cd0f490126368876d0091025626992068007000c87f408f80060482031c003013d0156001866c80a7078c32c833112cd01462b68004809b186c1094041834a069c7244005a0220104002804d1432014400180390ef2408450589eb092a15841af8a2b13a2149420e85f91bd6026c18a872f0e6e16ac40986d70dde1c2c10781090a9a032421e4051a04227ac8ee8deb0ac228aa026c0050022404418d4005a04200e4026801100820d6c0288005009f12545e4400580222ebc58582f510b61dec27e85b30ef2013c91a81af07523f14362800504da0fda028c041009a0d6c008885b0ef613f401c84fb175e10c45e48495009e06bc0d98fc514de0264257404f8022216c3bd84fd0b6600e45eb84cf0ef2)) (q (ReplayFast.packedGroup 6 0x158421580470626067c1928df109f6098c13680090522096c09d82690ad200140ed80170822020c01b81810c22495401980ff00c601946198bd100b62e22032c8a70a4e1cbc03384cf00c9019e06a809e80670c6c0f083170066082c78f406588ba1104179807f0a4a37ac135872f061a0352023d0210ef2009c2b4804700bf38e43bd404780be011c02581db033e1de4810825b04d2009c2b6856909f6005c032839906a1019671c85a1051e02f2031cb8316ce0cac58e405f8096067c81081e701c218bc025863120421de401380110ac210ac0cf81e701c20234131826d00120a4412d813b056a0ce43ca82690ada0014241870d00be00060a9806300ca06b4078800104b2133c0988df91aa9019656d8a8b06562bf2031c1f509d2018c0e084cf06aa110416482f300fe0c3411e406384b2133c09883f51581017e00885610ad20c6c274804880b70c542fd874e80a30aec1488ddd1d8a082c21c84370e823bb2025d0210ef2009c00885691f8a18c42b0842b04da15b4818851f05ca12bc06c817b009500ce4d389ad135e00cc4d0404b82320024386812f06360c24024c98f132a26644cd8315006717f43a7402f89ce0012003c56b0007000c29f80070007000c06180d3005e00ca01fcb8f08c62c5a019c00301860014006800b01a618ac1a584e701c600cc3b080e680732d6c80c8bce806717fc006800b0006034c061862b00721844019857301760e442df80b51e4e012c8f982768067000c061800d0016034c315834b0bfe00ca01cc0030bfe0034061800b01a618ac1a58f17006702742b9402f8c66060a001c00d00063fbc0068003181a00445d8831500ee002c0048033038e336c4f78227020a00bc67b8bcb017500be2fb802f21b900ce0068003181a01dc2ff812919b604641a4855313dd000e464800d0bfe002c2ba800900ee17dc0af8033000600e41d581450c0a22842bc8e4b0ed61da43ba8271007e062437086d70df20de419d83d701d608dc16481fb04f6033412486b30d6a0d1488b868f031e012408f810d00c6106428b404982ce06e42b94039800600cc03b871d00de4312001c033001a01dc005829b000618a437480e6800700440198039023e002403b815f0bee051430287710c8e1da436b87750df2003c6c7900112a6371c18a912721060cd408483af0922126c001403980660ca400685ff00660d2408c8553026d00ce00680770022002c315834b038e00e45868bdb063602c40198ba0807317dc006800900ee002c315834b038e066430287690dae0c5401c89ad16ce0ed401783a901762e0a01cc009001a01dc005862b0696071c0cc8ec10bee18143ba86f90ed61b843b488311f7e00cc648809d005e329a019c5f7001a002403b800b0c560d2c0e381990c0a00141cc85b909ce22446b9402b80ee2212007c4e5000b003c808800480531354004400f800a15a400280510052003c62280391b0a133c00280510ef215841868db28053001402885691451003e007897d0ad20012007ca31000b001400780290072159c0dc802b0066012449e8c4501921da485e897d038e164c5148d8509e6085a024c033037e003a019c0050052003c0dc80110066157c5b9901917c900ce01580050052003c0dc8567002200cc5f18ce5188a2dc46d980c90dba1dac3ba83a9078e1b3c37086f907ae402c64c402b800a00a400780330666002c2dc83990372119a014c00f005608940078005005600cc014800b01921dac39880491b6a251c6af84eb1bd636b40388dba8093003c02480290056001401c8033001603243b8873b00b624f46c2801d1b6601c44be405b801e00cc014800b009f20140644049801e00a4019800b01921dac3988dc1114e36da01ac24b057900ae0148035009200ac0278b75001e00cc00580c90ed61cc44538b70809f003c019800b01921dd437c87710c8e4064672912700e649741d485a3154636a2015c049006a00a40078033009e00e4003802b00b60bd446387a480b7003c003882b0f4900ae002800f0066002c064876b0d9e44f402d87710c8e057c2e987c7012a125424d829d0d9e1aec1558327005601f202dc00f0066002c06487750df21dac35d800519d22dd464e912720f20e648f7404f8546003a024c00f009208140038035001e00cc014800b01921dd437c87710c8e00445d78b0b010a0136893806b234501260248035001e00cc014800b01921dac35d8011175e2f4458584b1173d012601a800f006600a400580c90eea1be43b586bb000a0e640088baf01122c2a01ac03500222fa201ac029001e00cc00580c90ed61b3c002831d00be00d410f8343193d00d6007831d00be0a8c019800f0052370400580c90ed61d0c3678005064244f42f78c9f07320592014c00f00220194014805f005200141d285991ac244a40334029801e01940088033007200a45d780351616021417a8197009e1b2201ac011000a0e942cc9129200100a6002800f009a00cc80c8029166e0e942cc9129018606fc02d8ce68053003c0269019000a01d4024820f0412024401a8039086200140078197038e18ac30189a916c63fc45aa876b0ee21da43ba8029092a1cc43848647217a1be42e98deb087614a485b82f116e611d4047920d014502760f4834081230e942cc803d00da020c89480c3037a0082026c00f00ca) (ReplayFast.packedGroup 6 0x1740258399000e00d402885a50a5a013427381c70006006401580810eaa468a01ac01d0016007c025803500be00e41cc804d09ce01dc01681db038e000c02980190692046c015803d05ea04149608f9e803b003400e40778c560e441a780bd0792187a00fc01f001700bc005401f803e013a026c04d0085000e17c800280db021c05380a903b6115c1f68591071e006c3f6835680bb01742cb803480bb0174025405f83960554437405d80220034002801d003e0e6402e8079004e00e400f81c70032011c017802b007a40d490e83a900ed0176006838a8073007c0178038806b0e6403e401f873201f402f801f05020e641e3806d0aea183401a805c80bf012c041805f079201fc27d800500f61e3a03fc08307920f2c02f84fb1d663b3c05e405f80fe012c909844900bd020e0418aa30095020e7e3827100fe009c03685270022011c2d1857d0e8a00142738081807a4914016406d80da001a00ec4e7003901fe1cc859f00fb44a4025407b89ce010a01dd0210076013a001d02100fa0d6403d801100a6001402781dd073e071419183a9000501f603d90210286013a03dd02105fe052c0274079a042040c027407781760142001c4e7000501d6273803880e700bc00e400988660022038c435001101be21b800880d71264004406988720022033c4cf0011019620e800880c7131c004403f811600fa02ec00d124501660068232808f00bc018404589ce00c2006c56d008e01142b380270022157c028800d001f002c01882a50071003602380450ace009c008855f00a2003c8008deb0e7213ac36a800d0416035a023c0470c52003c37440478ada003c0234045801e18a42f58046801f01140008567004e003c003802f002200c401c8059065a002a02cc001005e00b40228039002200c40218567004e003c0038527248e00f4049850f04b60502022c4ad0002013a007c0010ace009c02e879f00b2011402885250c520d2c008802f000a00c401682890056003c01e800b062a49140a783ab0fb101762db859523b2094423383810b19016e2fe825480ab00c410580388067124c0044003800600ca013c003004d014e0018a1680a3000c129404f80060472026c00324f9012e0018be0808f000c57840438006248201fc0031b2d00f60018c368073000c5b0403180062f52016c0031aad00ae0018cd4803b000c6c04017800635b2007c003159d00360018b808017000c64640078baa000e0018017000e002c0168219045646d401040038016003c00680030ad600aa006c00d002f002c018400d81921dac367800b0022054c1a181608017005c04b800b0006005c064800d001e012c3158005069606ac2738039199a22445ac4017802e159c00b800f12fa06e400580170e8e000c00c803e802f00140078017126a002c001822509ce0034064876b0d9e0044461891b1046214c3c283430079005e040801680330e640234017800a002c00180c90ee21cec004800d001e00e44be84e7199a35c43158d4f112200745ac80711add002e021804f0ad60034007804d0ade002c49a8019002e08b2027c04d12da010a026c56b0097003c4be4043801e15ac4be856f000a15ac00781c70086012c2738c8716b2283c6b9804d185e1a5c064404d801e02c46a7404b801a003c3b74043801a003c2b5876f000a139c2b5804307320b6c0e3800d001e17fc5ac8a0f1ae6012c1a48c2f0c5611ec2a98d4e8097003c48383730079010e006800f0ad6002c0218373000a139c6668b59120e15bc01e8038808715ac01fc005001a002c064876b0e861b84007801109ce25f46438b59179a35c495e831724f209cc26f83a900d215fa01ec33301921dc43ba86470df2468c8418335224e0b5c02a4039801e141a00cc005003203243b48011001e00e42738061190e35c45e68d4f1d460192018c4dd001f00bc00680d300620e94007826710fe030a007c031074a013c01e878900ba003a01ec04f00620e94008803f0bda081401e8043009e00c41d28011007e17b41028053007b02840568915007a0b4407b404380e206fc6bb403f97a2214c029400f801e35a201cc0a5013100c60068011008600e4018804b007e032480c87710eea2f9c32386f9009900fe01c9019007d010e0218011052500fe01c803101a617fc00881c70c56016c1a4800508f600fa021d019007303a406985ff038e18ac002803900b60d2423d806280730014008804301921dac3b484e700722c1c5ae805116a6149c032c5f5255100e6074800509ce010c04e8011037e00e2025c02f0022157c02587311bd600e2028cb2708c62e72025c0430ed6032407382668087012c06983990bfe014400891290c56010c00281190692016c01f901900c7139c58b855316a500fe5c886030ed6139c01f8553178d016e008831b2032068a028c0d3038e012e002803109ca429a023d1290c56010e82883c706c612d42c3861e8067355c6468c37018a2f52013c02f1ae9005e75484bb015d00063bc835f06de1de481086310ada1584013804b008e005c19c80b90002010c03d4001809618c4810819f008e0c9427d801706721e54008856d0ac202e417080790ef2009c21583131be2098c13680090522096c09d82690ad20e9c30990930b0a000418d8051034500063bc80050022000200bc04b0c6240843bc80270022))) (q (q (ReplayFast.packedGroup 4 0x3046f0800902c500ae13480268037006c00c8410800f001c0158e5d001239a2015c06900e241ba012c5a3004e00ac012803f00c628d404d8a32807f027c04d8a1c804b00a4033803f0136027a00ace65004a3bda007c015001d000e808800280830104001404380b2000a01ec19f000500ee00a8324807300547ff4035a06e000a019ce49000500c63138002805f00540f7402d802a07aa015c36f0005009e3bc8002803f0d7c001401d8ae2000a00cc5690005004e019801316fd005e27a8a38802b4084001400f864a1ff488f84fe801715840014007a0da41cc0378e6680030004001c0030a02012a001c003001a01ca001c015000600ec0254003802a002c003800f000a005c01384e70a4e18ac008800306e6010c018802b062e013c203802d00a6016c01e801900c201442fc82428033076c76740178c56031c02740158016005c0028075002a001c0018273062e001400884e70056015c02a80270ab61024028400b809618ac005834b009d002e005801780f2012a00ac011008d002e005804a801f00bc00b400b809e002c002800306e6027402884e70ad600b420280650c56000c1b984070b2e4b34207806d00a600b41a4803d002a3f3a005c00500060dcc0088027013a0144273800e800700140088045009e007400f800b0072) (ReplayFast.packedGroup 3 0xc4019803b00860e1c2ba80ff00260044014806716c9004677b902f0cc2410a003c00d0956009c005842b000e01140158019000600240658017006600d41c380251d8a0052007c019000600240078001007210440aa8037005e1c42007c001001e01040ab400f8006007c08c8027005a04bc005800d0032004418d802d019612ac8d681630091002600c80110012000480040098016007c018801d001a000c0468027085600042558411006e003c01e8041025e00249438048804f09b4013404584c6009a01fc25b004d00ce00080310065007e00f802680671ff4019401380262d5c0358b5e807700ec40f80428013)) (q (ReplayFast.packedGroup 1 0x400280a9006e008c05f80a5000600ac0068027001213fc25580e5005a057c1cc91b7000e003425584ff0006007c08c8045007e00ac00580270012) (ReplayFast.packedGroup 0 0x1d003238e4007801b0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27960 : (runProg 6 (evenMask 217) (s27960,get4 s27960 0) p27960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h74 h84 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u105 := (R (R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2956 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have u34 := (R u98 Z1712 98)
  have u41 := (R u105 Z2083 105)
  have u107 := (R u121 (R u106 (R u105 Z2112 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2119 105) 106) 121)
  have good : Claims4 f s27960 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4107,Z7458,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4843,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,Z5427,Z1657,Z1657⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6748,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z287,(R Z4339 u109 109),Z287,Z287⟩,⟨Z1051,(R Z4958 u109 109),Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R (R Z5533 u102 102) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3428,(R Z6895 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z499,(R (R Z4524 u102 102) u109 109),Z499,Z499⟩,⟨Z1217,Z5052,Z1217,Z1217⟩,⟨Z2454,Z5645,Z2454,Z2454⟩,⟨Z3645,(R Z7041 u74 74),Z3645,Z3645⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),Z4711,(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨Z1475,Z5296,Z1475,Z1475⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5750 u102 102),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3915,Z7195,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R Z4211 u102 102),Z7567,(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨(R u84 Z901 84),(R Z4872 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1782,Z5449,Z1782,Z1782⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6782,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4372,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R Z4982 u107 107),Z1082,Z1082⟩,⟨Z2055,(R Z5564 u109 109),Z2055,Z2055⟩,⟨Z3495,Z6920,Z3495,Z3495⟩⟩,⟨⟨Z547,(R Z4548 u102 102),Z547,Z547⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5218,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2504 u110 110),(R Z5678 u107 107),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3754,(R Z7062 u74 74),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z740 71),Z4769,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1544 126),Z5334,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2821 u102 102),(R Z5808 u107 107),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3995,Z7243,Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4256,(R Z7674 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z4891,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1843 u52 52),(R Z5478 u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3325,Z6830,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),(R Z4427 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R (R Z5003 u102 102) u107 107),Z1126,Z1126⟩,⟨(R Z2212 u41 41),Z5594,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3534,(R Z6942 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R Z593 u74 74),(R Z4631 u109 109),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1372,Z5245,Z1372,Z1372⟩,⟨(R u98 Z2605 98),Z5698,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3801,(R Z7095 u74 74),Z3801,Z3801⟩⟩,⟨⟨Z780,(R Z4791 u109 109),Z780,Z780⟩,⟨(R u127 Z1586 127),Z5358,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2865 127),(R Z5832 u109 109),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨Z4027,Z7294,Z4027,Z4027⟩⟩⟩,⟨⟨⟨Z189,Z4292,Z7777,Z189⟩,⟨(R u84 Z1010 84),Z4934,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u46 Z1933 46),Z5504,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3378,Z6869,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z369 71),(R Z4482 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R Z5031 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2310,(R Z5623 u107 107),Z2310,Z2310⟩,⟨Z3591,(R Z6994 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z653,Z4663,Z653,Z653⟩,⟨Z1430,(R Z5266 u102 102),Z1430,Z1430⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5729 u102 102) u109 109),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3837,(R (R Z7141 u74 74) u108 108),Z3837,Z3837⟩⟩,⟨⟨Z802,Z4820,Z802,Z802⟩,⟨Z1635,(R Z5390 u109 109),Z1635,Z1635⟩,⟨Z2920,Z6720,Z2920,Z2920⟩,⟨Z4068,Z7383,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4116,Z7489,(R u1 Z12 1)⟩,⟨Z873,(R (R Z4850 u102 102) u107 107),Z873,Z873⟩,⟨(R (R Z1680 u34 34) u41 41),(R Z5434 u107 107),(R (R Z1680 u34 34) u41 41),(R (R Z1680 u34 34) u41 41)⟩,⟨(R u116 Z3115 116),Z6753,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z296 u102 102),Z4346,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1058,Z4962,Z1058,Z1058⟩,⟨(R u71 Z2022 71),(R Z5537 u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3441,(R Z6900 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z512,(R Z4530 u102 102),Z512,Z512⟩,⟨Z1223,(R Z5199 u107 107),Z1223,Z1223⟩,⟨(R u46 Z2465 46),(R Z5656 u102 102),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3656,(R Z7046 u74 74),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z710 7),Z4722,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1495 u89 89) u125 125),Z5303,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2761,(R (R Z5792 u107 107) u109 109),Z2761,Z2761⟩,⟨Z3966,Z7201,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4223 u109 109),(R (R Z7593 u28 28) u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R Z4877 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1814 u97 97),(R (R Z5455 u102 102) u107 107),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6794,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4391 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4986,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2076,Z5573,Z2076,Z2076⟩,⟨Z3503,Z6925,Z3503,Z3503⟩⟩,⟨⟨Z553,(R Z4594 u107 107),Z553,Z553⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5227 u109 109),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u57 Z2515 57),(R Z5683 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3763,(R Z7069 u74 74),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z748 71),(R Z4776 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,Z5340,Z1553,Z1553⟩,⟨Z2829,(R Z5817 u109 109),Z2829,Z2829⟩,⟨Z4002,(R Z7252 u28 28),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4263,Z7698,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),Z4899,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z5484 u109 109),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z3337,(R Z6841 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z340 7),Z4446,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R Z5007 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,(R (R Z5600 u102 102) u109 109),Z2248,Z2248⟩,⟨Z3548,Z6964,Z3548,Z3548⟩⟩,⟨⟨(R Z597 u108 108),(R Z4639 u109 109),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1388 u89 89),Z5251,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2634 u52 52),Z5703,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3809,(R Z7107 u74 74),Z3809,Z3809⟩⟩,⟨⟨Z787,Z4796,Z787,Z787⟩,⟨(R u127 Z1594 127),(R (R Z5365 u102 102) u109 109),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2874,Z5844,Z2874,Z2874⟩,⟨Z4036,Z7298,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4306,(R Z7791 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4940,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1986 7),(R Z5512 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3385,(R Z6878 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),Z4489,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5036,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5628 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3609,Z7003,Z3609,Z3609⟩⟩,⟨⟨(R u46 Z659 46),Z4678,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u84 Z1435 84),(R Z5280 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5734 u102 102),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3858,(R (R Z7159 u74 74) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z806,(R Z4829 u107 107),Z806,Z806⟩,⟨Z1640,(R Z5394 u109 109),Z1640,Z1640⟩,⟨Z2928,(R Z6731 u74 74),Z2928,Z2928⟩,⟨(R Z4079 u102 102),Z7427,(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4195,Z7513,(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z4854 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5439,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u126 Z3208 126),Z6759,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4350,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R Z4971 u109 109),Z1067,Z1067⟩,⟨Z2036,(R Z5553 u107 107),Z2036,Z2036⟩,⟨Z3454,Z6905,Z3454,Z3454⟩⟩,⟨⟨Z519,(R Z4535 u102 102),Z519,Z519⟩,⟨Z1228,Z5205,Z1228,Z1228⟩,⟨(R Z2479 u64 64),(R Z5660 u102 102),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3696,(R Z7052 u74 74),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z719 7),Z4738,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5318 u107 107),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2770 u113 113) u125 125),(R Z5797 u107 107),(R (R Z2770 u113 113) u125 125),(R (R Z2770 u113 113) u125 125)⟩,⟨Z3983,(R Z7211 u108 108),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4230,(R Z7627 u108 108),(R u65 Z62 65)⟩,⟨Z909,(R Z4881 u109 109),Z909,Z909⟩,⟨Z1818,(R Z5459 u102 102),Z1818,Z1818⟩,⟨(R u126 Z3302 126),(R Z6802 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4402,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1110,(R Z4991 u102 102),Z1110,Z1110⟩,⟨(R Z2080 u102 102),Z5578,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3519,Z6932,Z3519,Z3519⟩⟩,⟨⟨Z561,(R Z4614 u107 107),Z561,Z561⟩,⟨(R (R Z1340 u74 74) u122 122),Z5235,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2530,Z5688,Z2530,Z2530⟩,⟨Z3776,(R Z7073 u74 74),Z3776,Z3776⟩⟩,⟨⟨Z764,Z4780,Z764,Z764⟩,⟨Z1559,Z5346,Z1559,Z1559⟩,⟨Z2848,(R Z5821 u109 109),Z2848,Z2848⟩,⟨(R Z4014 u107 107),Z7273,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨Z159,(R Z4271 u102 102),(R Z7727 u108 108),Z159⟩,⟨(R u84 Z997 84),Z4925,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1879,Z5489,Z1879,Z1879⟩,⟨Z3352,Z6849,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z344 7),Z4455,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R Z5021 u107 107) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2252,(R Z5604 u102 102),Z2252,Z2252⟩,⟨Z3566,Z6975,Z3566,Z3566⟩⟩,⟨⟨Z620,(R Z4644 u109 109),Z620,Z620⟩,⟨(R (R Z1393 u89 89) u123 123),Z5256,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u116 Z2646 116),(R (R Z5720 u102 102) u107 107),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3826,(R (R Z7114 u74 74) u108 108),Z3826,Z3826⟩⟩,⟨⟨Z794,(R Z4805 u109 109),Z794,Z794⟩,⟨Z1600,(R Z5369 u102 102),Z1600,Z1600⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5863,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4044,Z7308,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4318,(R Z7837 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4945,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z5521 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3413,(R Z6886 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z452,Z4494,Z452,Z452⟩,⟨Z1191,Z5040,Z1191,Z1191⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5634,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3614,Z7019,Z3614,Z3614⟩⟩,⟨⟨(R Z673 u30 30),Z4684,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1443,(R Z5286 u109 109),Z1443,Z1443⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5739 u102 102),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3862,Z7174,Z3862,Z3862⟩⟩,⟨⟨Z810,Z4833,Z810,Z810⟩,⟨Z1644,Z5403,Z1644,Z1644⟩,⟨(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R Z6737 u74 74),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61)⟩,⟨(R Z4091 u109 109),Z7437,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4204,Z7547,(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R (R Z4868 u107 107) u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1770,(R Z5445 u107 107),Z1770,Z1770⟩,⟨(R u127 Z3247 127),Z6764,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4360,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1075,Z4976,Z1075,Z1075⟩,⟨Z2047,(R Z5560 u109 109),Z2047,Z2047⟩,⟨Z3472,(R Z6913 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R (R Z543 u73 73) u107 107),(R Z4543 u102 102),(R (R Z543 u73 73) u107 107),(R (R Z543 u73 73) u107 107)⟩,⟨(R u57 Z1245 57),(R Z5213 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2500,(R Z5674 u107 107),Z2500,Z2500⟩,⟨Z3735,(R Z7057 u74 74),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z725 7),Z4745,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1536 126),Z5324,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2807 126),(R Z5802 u107 107),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3990,Z7227,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4244,(R Z7639 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z928,Z4886,Z928,Z928⟩,⟨Z1836,(R (R Z5473 u107 107) u109 109),Z1836,Z1836⟩,⟨(R u126 Z3306 126),Z6818,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4412,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,Z4996,Z1121,Z1121⟩,⟨Z2196,(R Z5590 u109 109),Z2196,Z2196⟩,⟨Z3527,Z6937,Z3527,Z3527⟩⟩,⟨⟨(R Z572 u28 28),(R Z4626 u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1361,Z5241,Z1361,Z1361⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z5693,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3783,(R Z7083 u74 74),Z3783,Z3783⟩⟩,⟨⟨Z775,Z4786,Z775,Z775⟩,⟨(R Z1579 u63 63),(R Z5354 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2856 127),(R Z5826 u109 109),(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨(R Z4020 u109 109),(R Z7283 u108 108),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4283 u109 109),(R (R Z7755 u28 28) u108 108),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4930,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1921 u102 102) u109 109),Z5496,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z364 71),(R Z4470 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5025 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2262,(R Z5618 u107 107),Z2262,Z2262⟩,⟨Z3574,Z6983,Z3574,Z3574⟩⟩,⟨⟨(R Z649 u109 109),Z4652,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u84 Z1425 84),(R Z5262 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u116 Z2694 116),(R (R Z5725 u102 102) u109 109),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3830,(R (R Z7124 u74 74) u108 108),Z3830,Z3830⟩⟩,⟨⟨Z798,Z4810,Z798,Z798⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5383 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2910 116),Z6715,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4060,Z7334,Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z267,(R Z4328 u102 102),Z267,Z267⟩,⟨Z1044,Z4953,Z1044,Z1044⟩,⟨(R u71 Z2007 71),Z5526,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3422,(R Z6890 u74 74),Z3422,Z3422⟩⟩,⟨⟨(R Z464 u42 42),Z4508,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1203 u20 20),Z5045,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2426 u63 63),Z5639,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3619,(R Z7031 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z692,Z4696,Z692,Z692⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5290 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2735,(R Z5744 u102 102),Z2735,Z2735⟩,⟨Z3868,Z7189,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z821 1),(R Z4838 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1653,Z5419,Z1653,Z1653⟩,⟨(R u57 Z3032 57),(R Z6743 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4099,(R (R Z7449 u28 28) u108 108),Z4099,Z4099⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4108,(R Z7470 u108 108),(R u1 Z5 1)⟩,⟨(R (R Z859 u89 89) u113 113),Z4844,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1658,Z5428,Z1658,Z1658⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6749,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R Z4340 u109 109),Z290,Z290⟩,⟨Z1053,Z4959,Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R (R Z5534 u102 102) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3430,(R Z6896 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z500,(R Z4527 u102 102),Z500,Z500⟩,⟨(R u84 Z1219 84),Z5054,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2459,Z5650,Z2459,Z2459⟩,⟨Z3647,(R Z7042 u74 74),Z3647,Z3647⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),Z4712,(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨Z1476,Z5298,Z1476,Z1476⟩,⟨(R Z2745 u61 61),(R (R Z5789 u107 107) u109 109),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3927,Z7197,Z3927,Z3927⟩⟩⟩,⟨⟨⟨Z35,(R Z4212 u102 102),Z7572,Z35⟩,⟨(R u84 Z902 84),(R Z4873 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1787,Z5450,Z1787,Z1787⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z6783 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4375,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z4983 u109 109),Z1088,Z1088⟩,⟨Z2061,Z5566,Z2061,Z2061⟩,⟨Z3498,Z6921,Z3498,Z3498⟩⟩,⟨⟨Z548,(R (R Z4590 u107 107) u109 109),Z548,Z548⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5220,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5680 u109 109),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3756,(R Z7063 u74 74),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z742 71),Z4772,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),Z5335,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2825,(R Z5811 u107 107),Z2825,Z2825⟩,⟨Z3996,(R Z7244 u108 108),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4258,(R Z7678 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4894,Z943,Z943⟩,⟨(R u98 Z1845 98),(R Z5481 u109 109),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3326,Z6832,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z337 7),(R Z4428 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,(R (R Z5004 u102 102) u109 109),Z1127,Z1127⟩,⟨(R Z2213 u41 41),Z5595,(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨Z3545,Z6950,Z3545,Z3545⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4632 u109 109),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1373,(R Z5247 u102 102),Z1373,Z1373⟩,⟨Z2613,Z5699,Z2613,Z2613⟩,⟨Z3803,(R Z7100 u74 74),Z3803,Z3803⟩⟩,⟨⟨Z782,Z4792,Z782,Z782⟩,⟨(R u127 Z1588 127),Z5360,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2866 127),(R Z5833 u109 109),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z4028,Z7295,Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z194,Z4294,(R Z7778 u108 108),Z194⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4935,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1977,Z5506,Z1977,Z1977⟩,⟨Z3380,(R Z6870 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z370 71),(R Z4483 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5032 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z5625 u109 109),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3593,(R Z6996 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨(R u84 Z1431 84),(R (R Z5277 u107 107) u109 109),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z5730 u102 102) u109 109),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3839,(R Z7153 u74 74),Z3839,Z3839⟩⟩,⟨⟨Z803,Z4822,Z803,Z803⟩,⟨Z1637,(R Z5391 u109 109),Z1637,Z1637⟩,⟨(R u116 Z2921 116),Z6724,(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z4072,Z7416,Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4191,(R Z7502 u28 28),(R u1 Z13 1)⟩,⟨Z882,(R (R Z4851 u102 102) u109 109),Z882,Z882⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5435 u109 109),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z6754 u28 28),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R Z297 u102 102),Z4347,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1060,Z4963,Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R Z5539 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3443,Z6901,Z3443,Z3443⟩⟩,⟨⟨Z514,(R Z4531 u102 102),Z514,Z514⟩,⟨Z1224,(R Z5200 u109 109),Z1224,Z1224⟩,⟨(R u46 Z2467 46),(R Z5657 u102 102),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3658,(R Z7047 u74 74),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z713 7),Z4724,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5307,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2766 u113 113) u125 125),(R (R Z5793 u107 107) u109 109),(R (R Z2766 u113 113) u125 125),(R (R Z2766 u113 113) u125 125)⟩,⟨Z3974,Z7203,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4224 u109 109),Z7613,(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R Z4878 u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1815 u97 97) u107 107),(R (R Z5456 u102 102) u109 109),(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6795,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4392 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4987,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2077 u102 102),Z5574,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩,⟨⟨Z555,(R Z4599 u107 107),Z555,Z555⟩,⟨(R (R (R Z1337 u74 74) u89 89) u122 122),Z5228,(R (R (R Z1337 u74 74) u89 89) u122 122),(R (R (R Z1337 u74 74) u89 89) u122 122)⟩,⟨(R u57 Z2516 57),(R Z5684 u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3764,(R Z7070 u74 74),Z3764,Z3764⟩⟩,⟨⟨(R u71 Z749 71),Z4777,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1554,(R Z5341 u102 102),Z1554,Z1554⟩,⟨Z2831,(R Z5818 u109 109),Z2831,Z2831⟩,⟨Z4004,(R (R Z7253 u28 28) u108 108),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4266,Z7713,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z4901,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u98 Z1857 98),(R Z5485 u109 109),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z3339,(R Z6843 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z341 7),Z4447,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R Z5008 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2249,(R Z5601 u102 102),Z2249,Z2249⟩,⟨Z3550,Z6971,Z3550,Z3550⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4640 u109 109),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R (R Z1389 u89 89) u123 123),Z5252,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R Z2635 u52 52),(R (R (R Z5717 u102 102) u107 107) u109 109),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3823,(R (R Z7108 u28 28) u74 74),Z3823,Z3823⟩⟩,⟨⟨Z788,Z4801,Z788,Z788⟩,⟨(R u127 Z1595 127),(R Z5366 u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2878,Z5845,Z2878,Z2878⟩,⟨Z4038,Z7300,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4308,(R Z7823 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4941 u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1987 7),Z5516,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3386,(R Z6880 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5037,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5629 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3610,Z7016,Z3610,Z3610⟩⟩,⟨⟨Z663,Z4679,Z663,Z663⟩,⟨(R u84 Z1437 84),(R Z5281 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5735 u102 102),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3859,(R (R Z7163 u74 74) u108 108),Z3859,Z3859⟩⟩,⟨⟨Z807,(R Z4830 u109 109),Z807,Z807⟩,⟨Z1641,(R Z5395 u109 109),Z1641,Z1641⟩,⟨(R u57 Z2939 57),(R Z6732 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4080 u102 102),Z7428,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R Z7518 u108 108),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z4855 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,Z5440,Z1765,Z1765⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6760 u108 108),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4356,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,Z4972,Z1070,Z1070⟩,⟨Z2041,(R Z5555 u107 107),Z2041,Z2041⟩,⟨Z3469,Z6906,Z3469,Z3469⟩⟩,⟨⟨Z525,(R Z4539 u102 102),Z525,Z525⟩,⟨Z1232,Z5206,Z1232,Z1232⟩,⟨Z2488,(R Z5661 u102 102),Z2488,Z2488⟩,⟨Z3716,(R Z7054 u74 74),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z720 7),Z4739,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1530 126),(R Z5319 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z5798 u107 107),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨Z3984,(R Z7217 u28 28),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4231,(R Z7633 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨Z910,Z4883,Z910,Z910⟩,⟨Z1823,(R Z5460 u102 102),Z1823,Z1823⟩,⟨(R u126 Z3303 126),Z6811,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4407,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,(R Z4993 u107 107),Z1112,Z1112⟩,⟨Z2081,Z5584,Z2081,Z2081⟩,⟨Z3521,Z6933,Z3521,Z3521⟩⟩,⟨⟨Z564,(R Z4623 u109 109),Z564,Z564⟩,⟨Z1341,(R Z5236 u102 102),Z1341,Z1341⟩,⟨Z2560,Z5689,Z2560,Z2560⟩,⟨Z3778,(R Z7075 u74 74),Z3778,Z3778⟩⟩,⟨⟨Z770,Z4782,Z770,Z770⟩,⟨Z1564,Z5347,Z1564,Z1564⟩,⟨(R Z2850 u63 63),(R Z5823 u109 109),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4016 u107 107),(R Z7274 u108 108),(R Z4016 u107 107),(R Z4016 u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4272 u102 102),(R Z7749 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z998 84),(R Z4926 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1883,Z5491,Z1883,Z1883⟩,⟨Z3353,Z6851,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z361 71),Z4456,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5022 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,(R Z5605 u102 102),Z2259,Z2259⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩,⟨⟨Z621,Z4649,Z621,Z621⟩,⟨Z1421,(R (R Z5259 u102 102) u107 107),Z1421,Z1421⟩,⟨Z2658,(R (R Z5721 u102 102) u107 107),Z2658,Z2658⟩,⟨Z3827,(R Z7119 u74 74),Z3827,Z3827⟩⟩,⟨⟨Z795,Z4807,Z795,Z795⟩,⟨Z1606,(R Z5370 u102 102),Z1606,Z1606⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5864,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4055,Z7309,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R Z7843 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1032,Z4946,Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5523 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3415,(R Z6887 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z454,Z4498,Z454,Z454⟩,⟨Z1196,Z5042,Z1196,Z1196⟩,⟨Z2401,Z5635,Z2401,Z2401⟩,⟨Z3615,Z7022,Z3615,Z3615⟩⟩,⟨⟨Z680,Z4686,Z680,Z680⟩,⟨Z1447,(R Z5287 u109 109),Z1447,Z1447⟩,⟨(R u116 Z2713 116),(R Z5740 u102 102),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3863,Z7176,Z3863,Z3863⟩⟩,⟨⟨Z811,Z4834,Z811,Z811⟩,⟨Z1649,Z5405,Z1649,Z1649⟩,⟨(R u57 Z3020 57),(R (R Z6738 u28 28) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4092 u109 109),(R Z7440 u108 108),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4206,(R Z7548 u108 108),(R u65 Z22 65)⟩,⟨Z895,(R Z4869 u107 107),Z895,Z895⟩,⟨Z1771,(R Z5446 u109 109),Z1771,Z1771⟩,⟨(R u127 Z3257 127),Z6772,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,Z4977,Z1076,Z1076⟩,⟨Z2049,(R Z5561 u109 109),Z2049,Z2049⟩,⟨Z3489,Z6917,Z3489,Z3489⟩⟩,⟨⟨(R Z544 u107 107),(R Z4544 u102 102),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u57 Z1248 57),(R Z5214 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5675 u107 107),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3739,(R (R Z7058 u28 28) u74 74),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z733 71),Z4746,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1539 126),Z5328,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2809 126),(R Z5803 u107 107),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3991,Z7232,Z3991,Z3991⟩⟩⟩,⟨⟨⟨Z88,Z4246,(R Z7643 u28 28),Z88⟩,⟨Z935,Z4887,Z935,Z935⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5474 u107 107),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z3317,Z6822,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z332 71),Z4414,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,Z4997,Z1123,Z1123⟩,⟨Z2198,Z5591,Z2198,Z2198⟩,⟨Z3528,Z6939,Z3528,Z3528⟩⟩,⟨⟨Z577,(R Z4627 u109 109),Z577,Z577⟩,⟨(R Z1363 u28 28),Z5242,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z5694,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3784,(R Z7084 u74 74),Z3784,Z3784⟩⟩,⟨⟨Z777,Z4787,Z777,Z777⟩,⟨Z1580,(R Z5355 u109 109),Z1580,Z1580⟩,⟨(R u127 Z2859 127),(R Z5828 u109 109),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨Z4022,(R Z7287 u108 108),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4284 u109 109),(R (R Z7759 u28 28) u108 108),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4931,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u109 109),Z5497,(R (R (R Z1922 u97 97) u102 102) u109 109),(R (R (R Z1922 u97 97) u102 102) u109 109)⟩,⟨Z3372,(R Z6865 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z365 71),(R Z4472 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5026 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2264 u42 42),(R Z5619 u107 107),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3575,Z6985,Z3575,Z3575⟩⟩,⟨⟨(R (R Z650 u73 73) u109 109),Z4654,(R (R Z650 u73 73) u109 109),(R (R Z650 u73 73) u109 109)⟩,⟨Z1426,(R Z5263 u102 102),Z1426,Z1426⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5726 u102 102) u109 109),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3832,(R (R Z7128 u28 28) u74 74),Z3832,Z3832⟩⟩,⟨⟨Z799,Z4811,Z799,Z799⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5384 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2913,Z6716,Z2913,Z2913⟩,⟨Z4062,Z7337,Z4062,Z4062⟩⟩⟩,⟨⟨⟨Z268,(R Z4334 u107 107),Z268,Z268⟩,⟨Z1046,Z4954,Z1046,Z1046⟩,⟨(R u71 Z2010 71),Z5528,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3424,(R (R Z6891 u28 28) u74 74),Z3424,Z3424⟩⟩,⟨⟨Z493,(R (R Z4518 u102 102) u107 107),Z493,Z493⟩,⟨(R Z1205 u20 20),Z5047,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u127 Z2435 127),Z5640,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3620,(R Z7037 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4698,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5292,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5745 u102 102),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,Z7190,Z3875,Z3875⟩⟩,⟨⟨(R u1 Z823 1),(R Z4840 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,(R Z5420 u102 102),Z1654,Z1654⟩,⟨(R u57 Z3033 57),(R (R Z6744 u74 74) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4100,Z7454,Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4112,(R Z7479 u108 108),(R u1 Z6 1)⟩,⟨Z864,Z4846,Z864,Z864⟩,⟨(R u1 Z1672 1),Z5431,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6750,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4342,Z294,Z294⟩,⟨Z1054,Z4960,Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z5535 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3433,(R (R Z6897 u74 74) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z503,(R Z4528 u102 102),Z503,Z503⟩,⟨(R u84 Z1220 84),Z5196,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2461,(R (R Z5654 u102 102) u107 107),Z2461,Z2461⟩,⟨Z3649,(R (R Z7043 u28 28) u74 74),Z3649,Z3649⟩⟩,⟨⟨Z705,Z4714,Z705,Z705⟩,⟨Z1481,Z5299,Z1481,Z1481⟩,⟨Z2748,(R (R Z5790 u107 107) u109 109),Z2748,Z2748⟩,⟨(R Z3930 u102 102),(R Z7198 u108 108),(R Z3930 u102 102),(R Z3930 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4218 u107 107),Z7579,(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z4874 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1788,Z5451,Z1788,Z1788⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6786,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4387 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4984,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2064,Z5569,Z2064,Z2064⟩,⟨Z3500,(R Z6922 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z550,(R (R Z4591 u107 107) u109 109),Z550,Z550⟩,⟨(R (R Z1312 u28 28) u58 58),Z5223,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2509 57),(R Z5681 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,(R (R Z7064 u74 74) u108 108),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z745 71),(R Z4773 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),Z5337,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2826,(R Z5812 u107 107),Z2826,Z2826⟩,⟨Z3998,(R Z7248 u28 28),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4260,(R Z7692 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),Z4895,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z5482 u109 109),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z3333,(R Z6835 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z338 7),(R Z4439 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1128,(R Z5005 u102 102),Z1128,Z1128⟩,⟨Z2214,Z5596,Z2214,Z2214⟩,⟨Z3546,(R Z6955 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z4635 u109 109),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1375,(R Z5249 u107 107),Z1375,Z1375⟩,⟨Z2629,Z5700,Z2629,Z2629⟩,⟨Z3805,(R Z7102 u74 74),Z3805,Z3805⟩⟩,⟨⟨Z783,Z4793,Z783,Z783⟩,⟨(R u127 Z1589 127),Z5361,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2868 127),(R Z5835 u109 109),(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨Z4030,Z7296,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4300,(R Z7787 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4937,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1981 7),Z5509,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3382,(R Z6874 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z386,(R Z4484 u109 109),Z386,Z386⟩,⟨(R u71 Z1171 71),(R Z5033 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5626 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3594,(R (R Z6997 u28 28) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u46 Z656 46),Z4668,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1432,(R Z5278 u107 107),Z1432,Z1432⟩,⟨(R u116 Z2703 116),(R Z5732 u102 102),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3841,(R (R Z7154 u74 74) u108 108),Z3841,Z3841⟩⟩,⟨⟨Z804,Z4824,Z804,Z804⟩,⟨Z1638,(R Z5392 u109 109),Z1638,Z1638⟩,⟨(R u116 Z2923 116),Z6725,(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨Z4074,(R Z7419 u108 108),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4192,Z7503,(R u1 Z14 1)⟩,⟨Z883,(R Z4852 u102 102),Z883,Z883⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5437,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u126 Z3201 126),Z6757,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z298 u102 102),Z4348,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1062,Z4967,Z1062,Z1062⟩,⟨Z2024,(R Z5540 u102 102),Z2024,Z2024⟩,⟨Z3445,Z6902,Z3445,Z3445⟩⟩,⟨⟨Z515,(R Z4532 u102 102),Z515,Z515⟩,⟨(R u84 Z1225 84),Z5202,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2469 46),(R Z5658 u102 102),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3663,(R Z7048 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),Z4734,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1497 u125 125),Z5315,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2767 u113 113) u125 125),(R (R Z5794 u107 107) u109 109),(R (R Z2767 u113 113) u125 125),(R (R Z2767 u113 113) u125 125)⟩,⟨Z3976,Z7204,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R Z7614 u108 108),(R u1 Z41 1)⟩,⟨Z907,(R Z4879 u109 109),Z907,Z907⟩,⟨(R Z1816 u107 107),(R Z5457 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6799,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4398,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1106,Z4988,Z1106,Z1106⟩,⟨(R Z2078 u102 102),Z5575,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3506,Z6927,Z3506,Z3506⟩⟩,⟨⟨Z557,(R Z4602 u107 107),Z557,Z557⟩,⟨(R (R (R Z1338 u74 74) u89 89) u122 122),Z5231,(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R (R Z1338 u74 74) u89 89) u122 122)⟩,⟨(R u57 Z2518 57),(R Z5685 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3773,(R Z7071 u74 74),Z3773,Z3773⟩⟩,⟨⟨(R u71 Z751 71),Z4778,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1555,(R Z5343 u107 107),Z1555,Z1555⟩,⟨Z2837,(R Z5819 u109 109),Z2837,Z2837⟩,⟨(R Z4006 u102 102),(R Z7254 u28 28),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨Z141,Z4267,(R Z7714 u108 108),Z141⟩,⟨Z954,Z4922,Z954,Z954⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z5486 u109 109),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z3341,(R (R Z6844 u28 28) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z342 7),Z4450,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5009 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,(R Z5602 u102 102),Z2250,Z2250⟩,⟨Z3563,(R Z6972 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z599,(R Z4642 u109 109),Z599,Z599⟩,⟨(R (R Z1390 u89 89) u123 123),Z5253,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨(R Z2637 u52 52),(R (R Z5718 u102 102) u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3824,(R Z7109 u74 74),Z3824,Z3824⟩⟩,⟨⟨Z790,(R Z4802 u102 102),Z790,Z790⟩,⟨(R u127 Z1597 127),(R Z5367 u102 102),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2888,Z5853,Z2888,Z2888⟩,⟨Z4039,Z7302,Z4039,Z4039⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4314,Z7824,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4943 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1990 7),Z5518,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3388,(R Z6884 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z443,Z4491,Z443,Z443⟩,⟨Z1177,Z5038,Z1177,Z1177⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5630 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3611,Z7017,Z3611,Z3611⟩⟩,⟨⟨(R u46 Z665 46),Z4682,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1438 84),(R Z5283 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5736 u102 102),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3860,(R (R Z7167 u74 74) u108 108),Z3860,Z3860⟩⟩,⟨⟨Z808,Z4831,Z808,Z808⟩,⟨Z1642,Z5397,Z1642,Z1642⟩,⟨(R u57 Z2941 57),(R Z6733 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4086 u107 107),(R Z7430 u108 108),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4199,(R Z7526 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),(R Z4856 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1767,Z5441,Z1767,Z1767⟩,⟨(R u127 Z3245 127),Z6761,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4358,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,Z4973,Z1072,Z1072⟩,⟨Z2042,(R Z5556 u107 107),Z2042,Z2042⟩,⟨Z3470,Z6910,Z3470,Z3470⟩⟩,⟨⟨(R Z540 u73 73),(R Z4540 u102 102),(R Z540 u73 73),(R Z540 u73 73)⟩,⟨(R u57 Z1239 57),Z5210,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2489,(R (R Z5672 u107 107) u109 109),Z2489,Z2489⟩,⟨Z3719,(R Z7055 u74 74),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z722 7),(R Z4742 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),Z5321,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2800 126),(R Z5799 u107 107),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3986,Z7220,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4234,Z7634,(R u65 Z67 65)⟩,⟨Z915,Z4884,Z915,Z915⟩,⟨Z1825,(R Z5461 u102 102),Z1825,Z1825⟩,⟨(R u126 Z3304 126),Z6813,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4408,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R Z4994 u109 109),Z1118,Z1118⟩,⟨(R Z2082 u102 102),(R Z5587 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3522,Z6934,Z3522,Z3522⟩⟩,⟨⟨(R Z569 u28 28),(R Z4624 u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1355,(R Z5238 u107 107),Z1355,Z1355⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z5690,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z7077 u74 74),Z3780,Z3780⟩⟩,⟨⟨Z771,Z4784,Z771,Z771⟩,⟨Z1565,Z5349,Z1565,Z1565⟩,⟨Z2852,(R Z5824 u109 109),Z2852,Z2852⟩,⟨(R Z4018 u109 109),Z7275,(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩⟩,⟨⟨⟨Z163,(R Z4278 u107 107),(R (R Z7750 u28 28) u108 108),Z163⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4928 u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1893,Z5494,Z1893,Z1893⟩,⟨Z3355,(R Z6852 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z362 71),Z4460,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z5023 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2260,(R Z5606 u102 102),Z2260,Z2260⟩,⟨Z3570,(R Z6978 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z628,Z4650,Z628,Z628⟩,⟨(R u84 Z1422 84),(R (R Z5260 u102 102) u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R Z5722 u102 102) u107 107),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,⟨Z3828,(R Z7121 u74 74),Z3828,Z3828⟩⟩,⟨⟨Z796,Z4808,Z796,Z796⟩,⟨Z1614,(R Z5371 u102 102),Z1614,Z1614⟩,⟨Z2907,(R Z6713 u74 74),Z2907,Z2907⟩,⟨Z4056,Z7320,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z247,(R Z4326 u102 102),(R Z7845 u108 108),Z247⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z5524 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3417,(R Z6888 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z457,Z4502,Z457,Z457⟩,⟨Z1197,Z5043,Z1197,Z1197⟩,⟨Z2402,Z5636,Z2402,Z2402⟩,⟨Z3616,(R Z7023 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z681,Z4688,Z681,Z681⟩,⟨Z1461,(R Z5288 u109 109),Z1461,Z1461⟩,⟨Z2719,(R Z5741 u102 102),Z2719,Z2719⟩,⟨Z3864,Z7181,Z3864,Z3864⟩⟩,⟨⟨(R u1 Z814 1),Z4835,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,Z5409,Z1650,Z1650⟩,⟨(R u57 Z3021 57),(R Z6741 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4095,(R Z7446 u28 28),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4208,(R Z7557 u108 108),(R u65 Z26 65)⟩,⟨Z897,(R Z4870 u107 107),Z897,Z897⟩,⟨Z1773,Z5447,Z1773,Z1773⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6773,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4364,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z4979,Z1077,Z1077⟩,⟨Z2052,(R Z5562 u109 109),Z2052,Z2052⟩,⟨Z3491,Z6918,Z3491,Z3491⟩⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4546 u102 102),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,⟨Z1288,Z5216,Z1288,Z1288⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5676 u107 107),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3742,(R Z7059 u74 74),Z3742,Z3742⟩⟩,⟨⟨(R u71 Z736 71),Z4747,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1541 126),(R Z5329 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2813 126),(R Z5804 u107 107),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3992,(R Z7234 u108 108),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R (R Z7648 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z4889,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1841 u34 34) u52 52),(R Z5475 u107 107),(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z333 71),Z4416,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,Z4998,Z1124,Z1124⟩,⟨Z2207,Z5592,Z2207,Z2207⟩,⟨Z3530,Z6940,Z3530,Z3530⟩⟩,⟨⟨Z578,(R Z4628 u109 109),Z578,Z578⟩,⟨(R Z1364 u28 28),Z5243,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 (R u98 Z2598 98) 116),Z5695,(R u116 (R u98 Z2598 98) 116),(R u116 (R u98 Z2598 98) 116)⟩,⟨Z3786,(R Z7090 u74 74),Z3786,Z3786⟩⟩,⟨⟨Z778,(R Z4788 u102 102),Z778,Z778⟩,⟨(R u127 Z1583 127),Z5356,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2860 127),(R Z5829 u109 109),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z4023,(R Z7289 u108 108),Z4023,Z4023⟩⟩⟩,⟨⟨⟨Z185,Z4290,(R (R Z7763 u28 28) u108 108),Z185⟩,⟨(R u84 Z1007 84),Z4932,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u46 Z1926 46),Z5499,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3373,Z6866,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R Z4478 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5029 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2299 46),(R Z5620 u107 107),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3579,Z6986,Z3579,Z3579⟩⟩,⟨⟨(R (R Z651 u73 73) u109 109),Z4659,(R (R Z651 u73 73) u109 109),(R (R Z651 u73 73) u109 109)⟩,⟨(R u84 Z1428 84),(R Z5264 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u116 Z2697 116),(R (R Z5727 u102 102) u109 109),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3833,(R (R Z7130 u28 28) u74 74),Z3833,Z3833⟩⟩,⟨⟨Z800,(R Z4815 u102 102),Z800,Z800⟩,⟨Z1633,(R Z5385 u107 107),Z1633,Z1633⟩,⟨Z2914,Z6717,Z2914,Z2914⟩,⟨Z4064,(R (R Z7358 u28 28) u108 108),Z4064,Z4064⟩⟩⟩,⟨⟨⟨Z269,(R Z4335 u107 107),Z269,Z269⟩,⟨Z1049,(R Z4955 u102 102),Z1049,Z1049⟩,⟨(R u71 Z2012 71),Z5529,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3425,(R Z6892 u74 74),Z3425,Z3425⟩⟩,⟨⟨Z496,(R (R Z4520 u102 102) u107 107),Z496,Z496⟩,⟨Z1212,Z5048,Z1212,Z1212⟩,⟨(R u127 Z2437 127),Z5641,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3627,(R Z7038 u74 74),Z3627,Z3627⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),Z4702,(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5293,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5747 u102 102),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,Z7191,Z3881,Z3881⟩⟩,⟨⟨(R u1 Z825 1),(R Z4841 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1655,Z5424,Z1655,Z1655⟩,⟨(R u57 Z3034 57),(R Z6745 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4102,Z7456,Z4102,Z4102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4114,(R Z7483 u108 108),(R u1 Z7 1)⟩,⟨Z869,Z4847,Z869,Z869⟩,⟨(R u1 Z1675 1),(R Z5432 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6751,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z4344,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1056,Z4961,Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R Z5536 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3437,(R Z6898 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z509,(R Z4529 u102 102),Z509,Z509⟩,⟨(R u84 Z1221 84),(R Z5197 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2463,(R (R Z5655 u102 102) u109 109),Z2463,Z2463⟩,⟨Z3651,(R Z7044 u74 74),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z707 7),Z4716,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,Z5300,Z1487,Z1487⟩,⟨Z2749,(R (R Z5791 u107 107) u109 109),Z2749,Z2749⟩,⟨(R Z3939 u107 107),Z7199,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4220 u107 107),(R Z7592 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R Z4876 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1813 u97 97) u107 107),Z5452,(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6789 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4388 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4985,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2074,Z5572,Z2074,Z2074⟩,⟨Z3501,Z6923,Z3501,Z3501⟩⟩,⟨⟨Z551,(R (R Z4592 u107 107) u109 109),Z551,Z551⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5224 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),(R Z5682 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,(R Z7068 u74 74),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z746 71),(R Z4775 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1547,Z5338,Z1547,Z1547⟩,⟨Z2828,(R Z5814 u107 107),Z2828,Z2828⟩,⟨Z3999,(R Z7250 u28 28),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4262,(R (R Z7693 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),Z4898,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1850 116),(R Z5483 u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z3335,(R Z6839 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z339 7),(R Z4440 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5006 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,(R (R Z5599 u102 102) u107 107),Z2247,Z2247⟩,⟨Z3547,Z6959,Z3547,Z3547⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),(R Z4636 u109 109),(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1384,(R Z5250 u109 109),Z1384,Z1384⟩,⟨Z2632,Z5702,Z2632,Z2632⟩,⟨Z3806,(R (R Z7103 u74 74) u108 108),Z3806,Z3806⟩⟩,⟨⟨Z785,Z4794,Z785,Z785⟩,⟨(R u127 Z1592 127),(R (R Z5364 u102 102) u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2869 127),Z5840,(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨Z4034,(R Z7297 u28 28),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4303,Z7788,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),Z4939,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),(R Z5510 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3384,Z6875,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5034 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5627 u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3595,Z7002,Z3595,Z3595⟩⟩,⟨⟨Z657,Z4674,Z657,Z657⟩,⟨(R u84 Z1434 84),(R Z5279 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5733 u102 102),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3854,(R Z7155 u74 74),Z3854,Z3854⟩⟩,⟨⟨Z805,(R Z4827 u102 102),Z805,Z805⟩,⟨Z1639,(R Z5393 u109 109),Z1639,Z1639⟩,⟨Z2924,(R Z6727 u108 108),Z2924,Z2924⟩,⟨Z4076,(R Z7424 u28 28),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4194,(R Z7508 u108 108),(R u1 Z15 1)⟩,⟨Z884,(R Z4853 u102 102),Z884,Z884⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5438,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u126 Z3203 126),Z6758,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4349,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1064,(R Z4968 u102 102),Z1064,Z1064⟩,⟨Z2030,(R (R Z5551 u107 107) u109 109),Z2030,Z2030⟩,⟨Z3446,Z6903,Z3446,Z3446⟩⟩,⟨⟨Z518,(R Z4534 u102 102),Z518,Z518⟩,⟨(R u84 Z1226 84),Z5203,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2472,(R Z5659 u102 102),Z2472,Z2472⟩,⟨Z3689,(R (R Z7049 u74 74) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z716 7),Z4736,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5316 u102 102),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R Z2769 u125 125),(R Z5796 u107 107),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3982,Z7208,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4228,(R Z7623 u108 108),(R u1 Z43 1)⟩,⟨Z908,(R Z4880 u109 109),Z908,Z908⟩,⟨(R (R Z1817 u97 97) u107 107),(R Z5458 u102 102),(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,⟨(R u126 Z3301 126),Z6801,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4399,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1107,Z4989,Z1107,Z1107⟩,⟨(R Z2079 u102 102),Z5577,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3517,(R Z6928 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z559,(R Z4610 u107 107),Z559,Z559⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),Z5233,(R (R (R Z1339 u74 74) u89 89) u122 122),(R (R (R Z1339 u74 74) u89 89) u122 122)⟩,⟨(R u57 Z2524 57),Z5687,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3775,(R (R Z7072 u28 28) u74 74),Z3775,Z3775⟩⟩,⟨⟨Z758,Z4779,Z758,Z758⟩,⟨Z1558,(R Z5344 u109 109),Z1558,Z1558⟩,⟨Z2838,(R Z5820 u109 109),Z2838,Z2838⟩,⟨(R Z4008 u102 102),(R Z7261 u108 108),(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩⟩,⟨⟨⟨Z156,Z4268,(R Z7723 u108 108),Z156⟩,⟨Z969,Z4923,Z969,Z969⟩,⟨Z1874,Z5488,Z1874,Z1874⟩,⟨Z3351,(R Z6845 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z343 7),Z4453,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R Z5010 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2251,(R Z5603 u102 102),Z2251,Z2251⟩,⟨Z3564,Z6973,Z3564,Z3564⟩⟩,⟨⟨Z609,(R Z4643 u109 109),Z609,Z609⟩,⟨(R (R Z1391 u89 89) u123 123),Z5254,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨(R u116 Z2645 116),(R (R Z5719 u102 102) u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3825,(R Z7112 u74 74),Z3825,Z3825⟩⟩,⟨⟨Z791,(R Z4804 u107 107),Z791,Z791⟩,⟨(R u127 Z1598 127),(R Z5368 u102 102),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5857,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4042,(R Z7303 u108 108),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4316,(R Z7827 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),(R Z4944 u109 109),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1992 7),Z5519,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3412,(R Z6885 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z446,Z4492,Z446,Z446⟩,⟨Z1182,Z5039,Z1182,Z1182⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5632,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3613,(R Z7018 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u46 Z670 46),Z4683,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1440 84),(R Z5285 u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5738 u102 102),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3861,(R (R Z7169 u74 74) u108 108),Z3861,Z3861⟩⟩,⟨⟨Z809,Z4832,Z809,Z809⟩,⟨Z1643,Z5400,Z1643,Z1643⟩,⟨(R u57 Z2946 57),(R Z6735 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4088 u107 107),(R Z7434 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4200,(R (R Z7527 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R Z4857 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1768,(R Z5443 u102 102),Z1768,Z1768⟩,⟨(R u127 Z3246 127),Z6763,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4359,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1073,Z4975,Z1073,Z1073⟩,⟨Z2044,(R Z5559 u109 109),Z2044,Z2044⟩,⟨Z3471,Z6911,Z3471,Z3471⟩⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R Z4542 u102 102),(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,⟨(R u57 Z1242 57),(R Z5211 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2490,(R Z5673 u107 107),Z2490,Z2490⟩,⟨Z3732,(R Z7056 u74 74),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z723 7),(R Z4743 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),Z5322,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2803 126),(R Z5800 u107 107),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3988,(R Z7223 u108 108),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4239,Z7636,(R u98 (R u65 Z68 65) 98)⟩,⟨Z917,Z4885,Z917,Z917⟩,⟨Z1827,(R Z5462 u102 102),Z1827,Z1827⟩,⟨(R u126 Z3305 126),(R Z6814 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4411,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,Z4995,Z1119,Z1119⟩,⟨Z2194,(R Z5589 u107 107),Z2194,Z2194⟩,⟨Z3524,(R Z6936 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z571 u28 28),(R Z4625 u109 109),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1358,(R Z5239 u109 109),Z1358,Z1358⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5691,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3782,(R (R Z7078 u74 74) u108 108),Z3782,Z3782⟩⟩,⟨⟨Z774,Z4785,Z774,Z774⟩,⟨(R Z1578 u63 63),(R Z5352 u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2853 127),(R Z5825 u109 109),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R Z4019 u109 109),(R Z7279 u108 108),(R Z4019 u109 109),(R Z4019 u109 109)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4281 u109 109),(R Z7751 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),(R Z4929 u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1919 u97 97) u102 102) u109 109),Z5495,(R (R (R Z1919 u97 97) u102 102) u109 109),(R (R (R Z1919 u97 97) u102 102) u109 109)⟩,⟨Z3357,Z6863,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z363 71),Z4462,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5024 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,(R (R Z5617 u107 107) u109 109),Z2261,Z2261⟩,⟨Z3572,(R Z6982 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z647 u73 73) u109 109),Z4651,(R (R Z647 u73 73) u109 109),(R (R Z647 u73 73) u109 109)⟩,⟨Z1423,(R Z5261 u102 102),Z1423,Z1423⟩,⟨(R u116 Z2693 116),(R (R Z5723 u102 102) u107 107),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3829,(R Z7123 u74 74),Z3829,Z3829⟩⟩,⟨⟨Z797,Z4809,Z797,Z797⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5382 u107 107) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2908,Z6714,Z2908,Z2908⟩,⟨Z4059,Z7332,Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z262,(R Z4327 u102 102),Z262,Z262⟩,⟨Z1041,Z4949,Z1041,Z1041⟩,⟨(R u7 Z1997 7),Z5525,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3418,(R Z6889 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R Z462 u42 42),Z4506,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1202,Z5044,Z1202,Z1202⟩,⟨Z2412,Z5638,Z2412,Z2412⟩,⟨Z3617,(R Z7027 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z686,Z4694,Z686,Z686⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5289 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2731,(R Z5743 u102 102),Z2731,Z2731⟩,⟨Z3866,(R Z7184 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u1 Z817 1),Z4836,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,Z5413,Z1651,Z1651⟩,⟨(R u57 Z3022 57),(R Z6742 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4098,(R Z7448 u28 28),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4210 u102 102),(R Z7561 u108 108),(R u65 Z29 65)⟩,⟨Z899,(R Z4871 u107 107),Z899,Z899⟩,⟨Z1779,Z5448,Z1779,Z1779⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z6775 u108 108),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4371,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z4980 u102 102),Z1079,Z1079⟩,⟨Z2053,(R Z5563 u109 109),Z2053,Z2053⟩,⟨Z3493,Z6919,Z3493,Z3493⟩⟩,⟨⟨Z546,(R Z4547 u102 102),Z546,Z546⟩,⟨Z1296,Z5217,Z1296,Z1296⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5677 u107 107),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3749,(R Z7061 u74 74),Z3749,Z3749⟩⟩,⟨⟨(R u71 Z739 71),Z4748,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1542 126),(R Z5332 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2816 126),(R Z5807 u107 107),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3994,(R Z7238 u28 28),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4254,Z7654,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z4890,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z5476 u107 107),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z3319,(R Z6825 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z334,Z4422,Z334,Z334⟩,⟨Z1125,Z5000,Z1125,Z1125⟩,⟨(R Z2210 u41 41),Z5593,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3531,Z6941,Z3531,Z3531⟩⟩,⟨⟨Z580,(R Z4630 u109 109),Z580,Z580⟩,⟨(R Z1365 u28 28),Z5244,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 (R u98 Z2602 98) 116),Z5696,(R u116 (R u98 Z2602 98) 116),(R u116 (R u98 Z2602 98) 116)⟩,⟨Z3789,(R (R Z7091 u74 74) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z779,(R Z4790 u107 107),Z779,Z779⟩,⟨Z1585,Z5357,Z1585,Z1585⟩,⟨(R u127 Z2862 127),(R Z5830 u109 109),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z4026,Z7293,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4291,(R (R Z7765 u28 28) u108 108),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4933,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1928,Z5500,Z1928,Z1928⟩,⟨Z3375,Z6868,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z368 71),(R Z4480 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5030 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2304 46),(R Z5621 u107 107),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3589,(R Z6988 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z652,Z4660,Z652,Z652⟩,⟨(R u84 Z1429 84),(R Z5265 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5728 u102 102) u109 109),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3835,(R (R (R Z7133 u28 28) u74 74) u108 108),Z3835,Z3835⟩⟩,⟨⟨Z801,(R Z4818 u109 109),Z801,Z801⟩,⟨Z1634,(R Z5387 u107 107),Z1634,Z1634⟩,⟨(R u116 Z2916 116),Z6719,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4067,(R Z7379 u108 108),Z4067,Z4067⟩⟩⟩,⟨⟨⟨Z270,(R Z4338 u109 109),Z270,Z270⟩,⟨Z1050,(R Z4957 u107 107),Z1050,Z1050⟩,⟨(R u71 Z2013 71),Z5530,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3427,(R Z6894 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z497,(R (R Z4523 u102 102) u109 109),Z497,Z497⟩,⟨(R u84 Z1213 84),Z5051,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2449 u107 107) u109 109),Z5643,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3642,(R Z7040 u74 74),Z3642,Z3642⟩⟩,⟨⟨(R Z702 u110 110),Z4704,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1473 u61 61),Z5295,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5748 u102 102),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3895,(R Z7192 u28 28),Z3895,Z3895⟩⟩,⟨⟨(R u65 Z843 65),Z4842,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1656,Z5425,Z1656,Z1656⟩,⟨Z3071,(R Z6747 u74 74),Z3071,Z3071⟩,⟨Z4104,(R Z7457 u108 108),Z4104,Z4104⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27960 ok27960)
