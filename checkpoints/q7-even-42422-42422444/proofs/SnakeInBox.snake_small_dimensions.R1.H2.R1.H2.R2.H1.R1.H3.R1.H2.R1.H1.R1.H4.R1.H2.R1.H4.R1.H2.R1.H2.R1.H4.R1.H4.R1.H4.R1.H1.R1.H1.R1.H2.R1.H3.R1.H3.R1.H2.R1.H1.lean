import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s36292 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539315) (lf 909834889216999492) (lf 548869)) (node (lf 303109) (lf 1035947767908483100) (lf 303109) (lf 303109)) (node (lf 14027448523) (lf 9371954907919625748556) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735787) (lf 111060070252556) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1400971) (lf 100064618414134) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 8855473083357955145782) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672326) (lf 9150621011627589025888) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523800631) (lf 87970996813846) (lf 8523800631) (lf 8523800631))) (node (node (lf 46731190509587) (lf 1035951068658057312) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909034) (lf 15301640264) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9371954918371161194702) (lf 5903624711100845686792) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260685) (lf 828759099197227040) (lf 3260685) (lf 3260685))) (node (node (lf 86871821664394) (lf 100060390408220) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217821735768159698950) (lf 1026932871938015304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 6124985642184786214924) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 855785095410728998) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 3506557) (lf 127558248497246) (lf 1597587)) (node (lf 819750800901554310) (lf 1117024657037197340) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750363153) (lf 9150548947436481200212) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855513644349823500462) (lf 7674539170375017906196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302667) (lf 13690830859) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 16643981370) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 720652914045222924) (lf 52232909905947) (lf 52232909905947)) (node (lf 206716307161204) (lf 7674728322658879438870) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 47832447000599) (lf 1008889885857382424) (lf 47832447000599) (lf 47832447000599)) (node (lf 139650796011678) (lf 117661971955796) (lf 139650796011678) (lf 139650796011678)) (node (lf 123709957996704) (lf 6125039683181291503624) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424537) (lf 1044942876427452448) (lf 3424537) (lf 3424537))) (node (node (lf 4228128799) (lf 139646432919580) (lf 4228128799) (lf 4228128799)) (node (lf 58829174317131) (lf 1117010363385823304) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803303) (lf 82472767504396) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424597) (lf 122056931524646) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 83572212318232) (lf 111063828348996) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 136351656640566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 9371999948313946046548) (lf 1728595) (lf 1728595)) (node (lf 132507124760752) (lf 1044925283435839508) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473609) (lf 16643981319) (lf 3288473609) (lf 3288473609)) (node (lf 1351829) (lf 981901273039798330) (lf 1351829) (lf 1351829)) (node (lf 6241869909) (lf 127554355683364) (lf 6241869909) (lf 6241869909)) (node (lf 958573) (lf 87971265249306) (lf 958573) (lf 958573))) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 123159932829786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 6494019600652427411464) (lf 15772442819) (lf 15772442819)) (node (lf 3391779) (lf 93469494558756) (lf 3391779) (lf 3391779))) (node (node (lf 14966841503) (lf 119852807815196) (lf 14966841503) (lf 14966841503)) (node (lf 8043708269824413548682) (lf 1053968763756265544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 7305631306099873546252) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408225) (lf 111062083518506) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1677860873) (lf 1116976279532273688) (lf 122059750096976) (lf 1677860873)) (node (lf 1351139265060618252) (lf 8486457137089800208438) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 8043744303020015894674) (lf 9372062999808240975958) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 7453367392674450538516) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 963886877818667092) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1117015860944044090) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 127556100464702) (lf 69825364451415) (lf 69825364451415)) (node (lf 140203706269886) (lf 1044942876024799258) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 101715094446217) (lf 8043744270026546003992) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311429) (lf 136354743648356) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909249589412) (lf 8191210127429340741640) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408183) (lf 1044939578160955428) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 1144026463994478620) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 96766418878476) (lf 893005) (lf 893005)) (node (lf 3391851) (lf 108863462883376) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 127556503666756) (lf 1106053)) (node (lf 125355399856260) (lf 1144034160575987740) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 9150611993433217990732) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058031) (lf 5682272796012252938260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5167620109) (lf 1116992772475125814) (lf 5167620109) (lf 5167620109)) (node (lf 16040452263) (lf 9150666024534118629430) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631447) (lf 9150639028225121796196) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800375) (lf 6493992586751244533782) (lf 17114800375) (lf 17114800375))) (node (node (lf 83418980732527781374738436) (lf 1117019160754192486) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 16643981384) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 1044916486537379848) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3260687) (lf 855785095008075808) (lf 3260687) (lf 3260687))) (node (node (lf 981871590588432522) (lf 981884780365135900) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1035941177349128326) (lf 981901273039798344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 7231790286609372577804) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490121) (lf 936849888703545382) (lf 3490121) (lf 3490121)))) (node (node (node (lf 872488965) (lf 3408255) (lf 108864402407486) (lf 872488965)) (node (lf 8486322024707295297670) (lf 981884780365168694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132505178595533) (lf 9150566961834990714964) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 6272613642368306118676) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (node (lf 1466515) (lf 117653516124218) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357895706) (lf 855760902866583564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 7674755344256643710998) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517546408279781031942) (lf 1080947480969052184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 126458065109076) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 87970057289736) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 111061412429856) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 14362001436) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 1053962166686400584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 828747003226963980) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408215) (lf 7010555475006696325162) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7231862348606289805445) (lf 918817896196046872) (lf 15570862148) (lf 7231862348606289805445)) (node (lf 128654538793098) (lf 963870381587365942) (lf 128654538793098) (lf 128654538793098)) (node (lf 5704933395) (lf 8855419057754612645974) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 7305676346494193844244) (lf 958547) (lf 958547))) (node (node (lf 5436219409) (lf 112159514787912) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 1144030862041055290) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321741) (lf 855780694075883568) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 828759098794573850) (lf 2089087) (lf 2089087))) (node (node (lf 18143619751945) (lf 128653061865496) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505183301) (lf 131956025983066) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162520133) (lf 828759097586614280) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424553) (lf 7305703376888051138596) (lf 3424553) (lf 3424553))) (node (node (lf 53328528777241) (lf 128649974579228) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058124478159274122) (lf 1080992560946430024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857655943338) (lf 7010501415318493364236) (lf 130857655943338) (lf 130857655943338)) (node (lf 3375461) (lf 855785096081817648) (lf 3375461) (lf 3375461)))) (node (node (node (lf 684626317392527492) (lf 9328721948) (lf 15973810286) (lf 684626317392527492)) (node (lf 3288719399) (lf 8043744286519220420662) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879316) (lf 9371954915616207143002) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1728691) (lf 108861583835156) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 1117009265149542484) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 1144039658134208570) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862875) (lf 1071971068376105040) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227907) (lf 6493992592248802672672) (lf 3227907) (lf 3227907))) (node (node (lf 828750302635278484) (lf 9371909843336049639448) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1026932878448541828) (lf 136354877866086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012121219142) (lf 107761266884616) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391803) (lf 114360215797796) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 1026937269984591900) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260748) (lf 9371909871923351961676) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856929871) (lf 909828289194442764) (lf 62129856929871) (lf 62129856929871)) (node (lf 3309935) (lf 122057602613296) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 127556637884486) (lf 1597573)) (node (lf 6912598055) (lf 1080987063388209180) (lf 6912598055) (lf 6912598055)) (node (lf 16040714439) (lf 8855491109851092566092) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 1044917586854330388) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112159850864778) (lf 119855827861562) (lf 112159850864778) (lf 112159850864778)) (node (lf 401455) (lf 14227767354) (lf 401455) (lf 401455)) (node (lf 135804653068439) (lf 9150666050922397696102) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 93468555034646) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235091) (lf 1144046255808168048) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705567) (lf 119860458373196) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348688) (lf 82472499068936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227925) (lf 999900283084193824) (lf 3227925) (lf 3227925))) (node (node (lf 18143888187405) (lf 1144014369366392860) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453701) (lf 1053958868151468104) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 81373255860236) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391821) (lf 104464745218086) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 114361960628286) (lf 4630618117)) (node (lf 3288637449) (lf 116560447045686) (lf 3288637449) (lf 3288637449)) (node (lf 132505178579089) (lf 8634085149367948017748) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792662171696) (lf 7231844334202947633172) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695919) (lf 14630871130) (lf 1695919) (lf 1695919)) (node (lf 12416606373) (lf 131948912115770) (lf 12416606373) (lf 12416606373)) (node (lf 122610245001371) (lf 936831193717538838) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905708339384) (lf 6051252716781923729434) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 100615985488019) (lf 10201022488) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624713411) (lf 139652204838996) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 828752500516749320) (lf 6913024035) (lf 6913024035)) (node (lf 3391773) (lf 122056528871456) (lf 3391773) (lf 3391773))) (node (node (lf 10805829783) (lf 15435874332) (lf 10805829783) (lf 10805829783)) (node (lf 120410416455883) (lf 1026943867054456904) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 7674539165976971395084) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 12349423658) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 981868290979348504) (lf 114362497499206) (lf 319495)) (node (lf 7315267627) (lf 8265060179407863906358) (lf 7315267627) (lf 7315267627)) (node (lf 14698586323) (lf 9150611998930776129622) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 1044931880505704468) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 128652189450312) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 1117010363385823290) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 11812167728) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 909828290133966874) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261025489527668744) (lf 1026904284635660312) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 46734412128261) (lf 126458870415456) (lf 46734412128261) (lf 46734412128261)) (node (lf 13134604257418382180388) (lf 882806691161735176) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260715) (lf 891813892295540772) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954585) (lf 963882476215304220) (lf 123705863954585) (lf 123705863954585)) (node (lf 42336231399437) (lf 1144046255204073544) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742821) (lf 91268860657676) (lf 7315742821) (lf 7315742821)) (node (lf 3506533) (lf 12349472816) (lf 3506533) (lf 3506533)))) (node (node (node (lf 83572548509830) (lf 119856096296988) (lf 83572548509830) (lf 83572548509830)) (node (lf 7449468971) (lf 9371909859828724056118) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 8634112174264247173210) (lf 117112149942421) (lf 117112149942421)) (node (lf 958549) (lf 15570468884) (lf 958549) (lf 958549))) (node (node (lf 14161191059) (lf 1117010364661170262) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1144042956669141050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 5682227753418909384712) (lf 123710025162911) (lf 123710025162911)) (node (lf 3449251) (lf 1044925284241145888) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 8486529178191163850776) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 139653681234026) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 111059801817096) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277119) (lf 1071984265669754916) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 1117009263874179100) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 8634058123372137234508) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574767) (lf 1071957875780075532) (lf 69826572574767) (lf 69826572574767)) (node (lf 3457393) (lf 882809992917844030) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 127557308973136) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1117018059967332380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 9372062994310682837068) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 828747003763834900) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187975) (lf 139647305891898) (lf 1187975) (lf 1187975)) (node (lf 16107577518) (lf 15301640250) (lf 16107577518) (lf 16107577518)) (node (lf 1108003719927611542) (lf 9372063010803357253738) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781943) (lf 12349259798) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295441557) (lf 918817891967795224) (lf 14295441557) (lf 14295441557)) (node (lf 140200551833775) (lf 128656551526476) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401323032608) (lf 828747002958528520) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3277079) (lf 7674701306558673305632) (lf 3277079) (lf 3277079))) (node (node (lf 10478164980977407000588) (lf 123151745237020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1477224663142154308) (lf 1008923970718318664) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9076870068535266164902) (lf 6493929530858903093260) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 108862791794726) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 83571943637016) (lf 130854635290686) (lf 11074084997)) (node (lf 162730942431240) (lf 125356540198966) (lf 162730942431240) (lf 162730942431240)) (node (lf 1080978823360118928) (lf 9150621005030519259220) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507191877809) (lf 1044923084412551188) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 15704342535) (lf 2214731789) (lf 2214731789)) (node (lf 12013838485) (lf 1053954470104891450) (lf 12013838485) (lf 12013838485)) (node (lf 122060489179290) (lf 101165808132128) (lf 122060489179290) (lf 122060489179290)) (node (lf 1007707) (lf 7010483408616565243930) (lf 1007707) (lf 1007707))) (node (node (lf 7895918115861830975622) (lf 10201137176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161600707) (lf 128657222615126) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603)) (node (lf 3522845) (lf 91270471270436) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 17046683676) (lf 12819095707) (lf 12819095707)) (node (lf 129207314784459) (lf 1035953265466703944) (lf 129207314784459) (lf 129207314784459)) (node (lf 109412288176133265261412394) (lf 6272613637970259607564) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3178845) (lf 7231979454286396899370) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1368199) (lf 1026904287253135384) (lf 1071984267951456326) (lf 1368199)) (node (lf 3288637453) (lf 7896161326730020814902) (lf 3288637453) (lf 3288637453)) (node (lf 14430134467) (lf 8855491115348650704982) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 7231979442191768993812) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 1026932874555457612) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 1053962166686400570) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701915) (lf 15570763899) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203773386943) (lf 104463939911706) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954929289) (lf 8265096191712208519192) (lf 88520954929289) (lf 88520954929289)) (node (lf 125907840311491) (lf 139653010145376) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 127555697967112) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 1071957877390688292) (lf 3457325) (lf 3457325))) (node (node (lf 123156108132504) (lf 1035940071326973980) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939107644646129676) (lf 8412670172889455689804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 7453250294686092181516) (lf 7584194637) (lf 7584194637)) (node (lf 3424615) (lf 104465416306736) (lf 3424615) (lf 3424615)))) (node (node (node (lf 352267) (lf 136347495137287) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 8412724203990356328502) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 9150666044325327929434) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147479) (lf 1044919786011836438) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 1080983766396960858) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 14227767368) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612367) (lf 6493884492663606050824) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211529) (lf 1044926383752790048) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 9371981900930087698456) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630151028807) (lf 954875276826345544) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777095) (lf 15570370568) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 7305703377987562766374) (lf 3178821) (lf 3178821))) (node (node (lf 15235113123) (lf 1117010363385823260) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 8486511192379956658252) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291535) (lf 107761535320076) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391859) (lf 12752191550) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 548871) (lf 3252619) (lf 936856486981271620) (lf 548871)) (node (lf 827429) (lf 1053962166686400540) (lf 827429) (lf 827429)) (node (lf 14027448519) (lf 8486529206778466173004) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 1044946173620207628) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1663115) (lf 1008906381149601846) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 9150620988537844842550) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672278) (lf 9150666047623862812768) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798679) (lf 1044923084546768918) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 1117015862219309152) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 15435874376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8265145767599913156766) (lf 6493920521460625080328) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162383) (lf 7010555469509138186272) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 918834384642424860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 127008023044291) (lf 1035940071326974024) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526599) (lf 6272559594774731063308) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 882806693175001126) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 3539325) (lf 130857454469230) (lf 1597603)) (node (lf 1035923583015338118) (lf 1144050653250650140) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843385361) (lf 8265123246295321624660) (lf 62127843385361) (lf 62127843385361)) (node (lf 9372026984762365821102) (lf 84672327663636) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433739) (lf 13691347020) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 17046683706) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 720652914447876108) (lf 52232909840411) (lf 52232909840411)) (node (lf 206716307161204) (lf 107762206408726) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84022336846697872777953286) (lf 1026904284635299864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 139650795946142) (lf 119860995244116) (lf 139650795946142) (lf 139650795946142)) (node (lf 123709957996704) (lf 6493974564656153624584) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490073) (lf 108862389141536) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 589852) (lf 2080595991) (lf 2080595991)) (node (lf 58829040083011) (lf 1144031961552699464) (lf 58829040083011) (lf 58829040083011)) (node (lf 136905372803301) (lf 6051225687487578062860) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473749) (lf 15570616358) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 114362363281476) (lf 11074183301)) (node (lf 129204361715875) (lf 139650191573046) (lf 129204361715875) (lf 129204361715875)) (node (lf 5839167571) (lf 9150666041026793046100) (lf 5839167571) (lf 5839167571)) (node (lf 132506722107568) (lf 91269397528596) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 5435957257) (lf 16643981323) (lf 5435957257) (lf 5435957257)) (node (lf 101167016476820) (lf 1035944469373550650) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241869901) (lf 792724801734443046) (lf 6241869901) (lf 6241869901)) (node (lf 958557) (lf 828752501724708890) (lf 958557) (lf 958557))) (node (node (lf 18143619768341) (lf 123155503644696) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 125358956118106) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 828755799051681800) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 1044928583044513828) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627843104918) (lf 123151745351708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634004080183119200394) (lf 1080990361923141704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 7674566187574735667212) (lf 129207851638955) (lf 129207851638955)) (node (lf 3440993) (lf 122057199960106) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899086345) (lf 1116976279800709144) (lf 15570960464) (lf 4899086345)) (node (lf 1351139264657915916) (lf 8855392018564662329398) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1744981) (lf 8486511200076538052698) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7674728321559367811092) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 1053967664244621370) (lf 135802505322647) (lf 135802505322647)) (node (lf 105784551419033653416149022) (lf 936857581996605510) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1148553160883421374) (lf 122056126218266) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715631349897) (lf 8265105198911463276568) (lf 101715631349897) (lf 101715631349897)) (node (lf 125908377182341) (lf 139653278580836) (lf 125908377182341) (lf 125908377182341)) (node (lf 127558718357668) (lf 1044939576281907208) (lf 127558718357668) (lf 127558718357668)) (node (lf 3424567) (lf 8781505953182282924068) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 963886874261880860) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1044931879968833548) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 1044943977012838448) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1071964475802632260) (lf 1138821)) (node (lf 1368103) (lf 1026943867054456860) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 9371972922318135263308) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735759) (lf 6493929535256949604372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81000833945388945089052676) (lf 475147) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 9372062982216054931510) (lf 16040583343) (lf 16040583343)) (node (lf 118211661586583) (lf 9150666049822886068324) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 90170020102166) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 1080992562758418538) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576148527) (lf 17046683720) (lf 34638576148527) (lf 34638576148527)) (node (lf 9371950412022486253726) (lf 6124994647185017716744) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3293455) (lf 882806692772347936) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 1008906378532012060) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035945575395639430) (lf 1008922871206674504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726941351) (lf 7305577262904345001996) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 12349390886) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 8191246185913173721150) (lf 1409359877)) (node (lf 3288653861) (lf 1116992771199549494) (lf 3288653861) (lf 3288653861)) (node (lf 132506252353743) (lf 9371927890719907987540) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 6493974571253223391252) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1695879) (lf 14362001419) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 119852807815226) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 855760903269236748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712122600) (lf 114359276273686) (lf 16712122600) (lf 16712122600))) (node (node (lf 100615582834835) (lf 1116976278524887064) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033730115) (lf 128657088397396) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1044923083607244808) (lf 7181475939) (lf 7181475939)) (node (lf 3293467) (lf 114359947362336) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 14630469660) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 1080983764853276744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080093924) (lf 7010456379322219577356) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424599) (lf 96768432144426) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 954846692946640920) (lf 130855037943876) (lf 1105927)) (node (lf 128654337392778) (lf 1035927976699035702) (lf 128654337392778) (lf 128654337392778)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 7010555462912068419604) (lf 1007735) (lf 1007735))) (node (node (lf 9731940489) (lf 116557561364552) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 981902372551442490) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321693) (lf 936845487368699952) (lf 6510321693) (lf 6510321693)) (node (lf 69826438225983) (lf 7010555466210603302938) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261025489527685140) (lf 131951596797976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 55531042054213) (lf 136354072559706) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426180) (lf 96766150443016) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457321) (lf 96768029491236) (lf 3457321) (lf 3457321))) (node (node (lf 53328528777233) (lf 136347495497756) (lf 53328528777233) (lf 53328528777233)) (node (lf 1679437) (lf 1117021358502264904) (lf 1679437) (lf 1679437)) (node (lf 129207784521898) (lf 90169349013516) (lf 129207784521898) (lf 129207784521898)) (node (lf 3391845) (lf 882806693846089776) (lf 3391845) (lf 3391845)))) (node (node (node (lf 684626317392527492) (lf 112159514787868) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449485359) (lf 8412679167994082541622) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 8855464095949909688410) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135255098540210) (lf 7674755343157132083220) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 1008923973335646294) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1053968763756265530) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195679) (lf 1900667) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260675) (lf 828752502127362080) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 8265123213309972791320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026937276495052932) (lf 139653412798566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219110) (lf 1044942874816839688) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473723) (lf 122056797306916) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1035944469373550620) (lf 11476967587) (lf 11476967587)) (node (lf 112713499443340) (lf 8265123241897275113548) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856929839) (lf 936849886958714892) (lf 62129856929839) (lf 62129856929839)) (node (lf 3375473) (lf 15570698288) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 936859785516154954) (lf 1204359)) (node (lf 6912663591) (lf 1117015860944044060) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 9150639015030982262860) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 6051225691885624573972) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112159649513604) (lf 119856096297018) (lf 112159649513604) (lf 112159649513604)) (node (lf 401425) (lf 14362001466) (lf 401425) (lf 401425)) (node (lf 1108007568553951430) (lf 9372063008604333998182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 96767089967126) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295408787) (lf 1144050654123114616) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672815) (lf 123158993305676) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457348640) (lf 8191029983444245594120) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162391) (lf 127555698163744) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521685) (lf 475164) (lf 51129505521685) (lf 51129505521685)) (node (lf 40136939708425) (lf 1117009263874179144) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 5682272791614206427148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440973) (lf 1044939578295173158) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630683653) (lf 83571943604235) (lf 8191291221909447508030) (lf 4630683653)) (node (lf 162730942447652) (lf 117659958689846) (lf 162730942447652) (lf 162730942447652)) (node (lf 132506252353681) (lf 9150593983432754987092) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792527724592) (lf 7305631310497920057364) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 7600842271574581133446) (lf 15033171979) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606357) (lf 136347495497786) (lf 12416606357) (lf 12416606357)) (node (lf 120410684874907) (lf 720660610626617370) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712007864) (lf 6125039693076896153626) (lf 16712007864) (lf 16712007864))) (node (node (lf 118209782145171) (lf 981868287690752024) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 119861129461846) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 90169080578056) (lf 15504023779) (lf 15504023779)) (node (lf 3440925) (lf 15570567200) (lf 3440925) (lf 3440925))) (node (node (lf 12819112095) (lf 15704342556) (lf 12819112095) (lf 12819112095)) (node (lf 129206509478091) (lf 1035951066443415624) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 84671790792716) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440987) (lf 999900283755282474) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 1008889888475185176) (lf 1044949476047454278) (lf 581639)) (node (lf 2885984269) (lf 8412634131997808754742) (lf 2885984269) (lf 2885984269)) (node (lf 14295916739) (lf 8855473100950141190230) (lf 14295916739) (lf 14295916739)) (node (lf 1007715) (lf 936849887495585812) (lf 1007715) (lf 1007715))) (node (node (lf 10805715081) (lf 954875280517398604) (lf 10805715081) (lf 10805715081)) (node (lf 135802505339063) (lf 1144031961552699450) (lf 135802505339063) (lf 135802505339063)) (node (lf 105180088500219139439820828) (lf 104465953677374) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 14093884496544365527102) (lf 12349292570) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88520954929301) (lf 1116976278525247512) (lf 88520954929301) (lf 88520954929301)) (node (lf 55531042021381) (lf 128657893703776) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425541) (lf 891813890416492552) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375405) (lf 936849888569327652) (lf 3375405) (lf 3375405))) (node (node (lf 123705863905425) (lf 981896874993221660) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388872717) (lf 1144050653250650184) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 1044926382410612748) (lf 7315742797) (lf 7315742797)) (node (lf 3539301) (lf 127555698294832) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1138699) (lf 123154631229468) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 8412697182392592056374) (lf 4228243495) (lf 4228243495)) (node (lf 14295908548) (lf 9150621008329054142554) (lf 14295908548) (lf 14295908548)) (node (lf 2023543) (lf 5903651740395191353366) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 1008926172627337306) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 1117024657037197370) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862863) (lf 5903588682303826657288) (lf 140202833862863) (lf 140202833862863)) (node (lf 3482023) (lf 6272640670563140157472) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 8855464059666025971736) (lf 32437673631771) (lf 32437673631771)) (node (lf 47833655337027) (lf 136355548954736) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643271) (lf 114358336749576) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309887) (lf 7010528451209908797478) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 1144030862041055260) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 8855419052257054507084) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 7231979437793722482700) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 891817192172601406) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 14899675230) (lf 1335435)) (node (lf 100617059360931) (lf 1117019159478976540) (lf 100617059360931) (lf 100617059360931)) (node (lf 62127843418185) (lf 8043744303011894837332) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 7010456383720266088468) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302673) (lf 1105992) (lf 1302673) (lf 1302673)) (node (lf 131953275027600) (lf 15435874362) (lf 131953275027600) (lf 131953275027600)) (node (lf 1108007568553853078) (lf 9372063014101892137072) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 104463671476246) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408773) (lf 954846689523630104) (lf 14295408773) (lf 14295408773)) (node (lf 140200551833759) (lf 131955086458956) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025113761) (lf 84671522357256) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293463) (lf 104464342564896) (lf 3293463) (lf 3293463))) (node (node (lf 10478164982626875768844) (lf 125351036928028) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1477220814650114056) (lf 1026938369496236104) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9076870067985174806694) (lf 7231799293808627335180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342673) (lf 1044943976341749798) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 83572212072472) (lf 108864805060676) (lf 13221568645)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 9371981933915436531796) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132506789224625) (lf 6272631656766815633428) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 15704342539) (lf 3288473613) (lf 3288473613)) (node (lf 1515685) (lf 1080976068271767610) (lf 1515685) (lf 1515685)) (node (lf 120410617757850) (lf 909815093511405600) (lf 120410617757850) (lf 120410617757850)) (node (lf 1007675) (lf 7231844337501482516506) (lf 1007675) (lf 1007675))) (node (node (lf 7896026202252887867526) (lf 112160387203096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15235342531) (lf 131955757547606) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 7305658325498614562824) (lf 15772475619) (lf 15772475619)) (node (lf 3211553) (lf 1044926384021225508) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 112155286896668) (lf 14966579355) (lf 14966579355)) (node (lf 129206509461699) (lf 1053967664244621384) (lf 129206509461699) (lf 129206509461699)) (node (lf 109412288167125515646877738) (lf 828750301761896460) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3318163) (lf 104465013653546) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 1035911486239457304) (lf 114362765934666) (lf 1630343)) (node (lf 7315169293) (lf 8043735279319965663286) (lf 7315169293) (lf 7315169293)) (node (lf 14430134419) (lf 9150639020528540401750) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 104463537258516) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 1053954472319729740) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 1080983764853276730) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701911) (lf 130854232744046) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204243271902) (lf 8191210137324945391642) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715631349911) (lf 8412670144302153367576) (lf 101715631349911) (lf 101715631349911)) (node (lf 125908377182403) (lf 126459138850916) (lf 125908377182403) (lf 125908377182403)) (node (lf 127558718603460) (lf 1071957875511640072) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506477) (lf 7231979450987862016036) (lf 3506477) (lf 3506477))) (node (node (lf 123156108132496) (lf 1053954470104891420) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344827939109294114897932) (lf 8486457149184428113996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 925805) (lf 93467883945996) (lf 925805) (lf 925805)) (node (lf 3457383) (lf 1044939578966261808) (lf 3457383) (lf 3457383)))) (node (node (node (lf 614411) (lf 136348770959388) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 9371954895824997842998) (lf 11879702695) (lf 11879702695)) (node (lf 14295793812) (lf 9372026973210245202010) (lf 14295793812) (lf 14295793812)) (node (lf 8121147447) (lf 6493974572352735019030) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 14362001480) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202699612319) (lf 76974940848136) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178765) (lf 828755800662294560) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 9150666008041444212760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56630687899719) (lf 963882476215304264) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 130851011411976) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 7674638259462424887334) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 1144031961552699420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 8634085144969901506636) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 1044942875085275148) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3424627) (lf 999903583229689918) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548899) (lf 3375481) (lf 13154844740) (lf 548899)) (node (lf 15369281699) (lf 1080983764853276700) (lf 15369281699) (lf 15369281699)) (node (lf 14966989007) (lf 8634103159368411021388) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 122055186694156) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 1035927978913873974) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 9371981917422762115126) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248573974) (lf 9372063005305799114848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986798647) (lf 6125057705276382412822) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509573) (lf 1080990363466727526) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957843482) (lf 15704342600) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9371954918371161194654) (lf 828743704423596040) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211535) (lf 96767761055776) (lf 3211535) (lf 3211535))) (node (node (lf 119857371897994) (lf 954863182198259740) (lf 119857371897994) (lf 119857371897994)) (node (lf 127008023109831) (lf 1053954470104891464) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526567) (lf 828743704692031500) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408201) (lf 891813892429758502) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 107764890763326) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 12214288438) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901283135817486237712) (lf 8486484175180238897236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762097385646) (lf 6051252713483388846100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695883) (lf 14227767307) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 112155286896698) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357961290) (lf 792710508083281932) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 206716307161204) (lf 1044942875756363798) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84023517438318590189256710) (lf 1035911484024258584) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019320927797406) (lf 123159530176596) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101198496) (lf 828750301493461000) (lf 15101198496) (lf 15101198496)) (node (lf 3195163) (lf 8191246169420499304480) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 13690830876) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 1008926169741606984) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 6125012663782550487052) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490133) (lf 1071984265803972646) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 10200743947) (lf 1044949475913236548) (lf 13221666949)) (node (lf 95668988559498) (lf 918834384642572342) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107603027) (lf 8486484176279750525014) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 1044926382947483668) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 16644137080) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 1053958868151468090) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 101166210834470) (lf 6241869853) (lf 6241869853)) (node (lf 893021) (lf 6494019610548032061466) (lf 893021) (lf 893021))) (node (node (lf 13745439023113) (lf 125354526933016) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042021443) (lf 126458467762266) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 93467615510536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309863) (lf 828759099465662500) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 125351037042716) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456714) (lf 1117019159478976584) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857656139978) (lf 87970325725196) (lf 130857656139978) (lf 130857656139978)) (node (lf 3490145) (lf 15570649130) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899151881) (lf 229387) (lf 130855843250256) (lf 4899151881)) (node (lf 1351139265060569100) (lf 9150539923744552026166) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 46734814781461) (lf 8855446081551400173658) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 107762072190996) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 1035944471588290644) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 1080989262411497530) (lf 135801968320663) (lf 135801968320663)) (node (lf 123710025195735) (lf 936859781019861066) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162371) (lf 15570518042) (lf 3162371) (lf 3162371))) (node (node (lf 6789122479188201341064) (lf 8412679151501408124952) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1026937276964839618) (lf 128658296356966) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 8781505937789120135176) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 107763145932836) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 981901273039798300) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260804) (lf 8412679180088710447180) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856929895) (lf 855785093665898508) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457387) (lf 114361021104176) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 936857586492899398) (lf 1204357)) (node (lf 3691307043) (lf 1035951066443415580) (lf 3691307043) (lf 3691307043)) (node (lf 16040714443) (lf 9150621000632472748108) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735727) (lf 828744804740546580) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79174300680324) (lf 1138746) (lf 79174300680324) (lf 79174300680324)) (node (lf 8781505959783715651750) (lf 589882) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068487) (lf 9372063007504822370404) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 91269531746326) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187332) (lf 1117021359777448042) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 34638576148511) (lf 116561923440716) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 6493929528659879837704) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 891813892027105312) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 1026920777309929500) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035945575865442438) (lf 1026937269984591944) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143297191) (lf 7453151215494289850380) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 127555698212902) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 3473791) (lf 1044943977952362558) (lf 4630585349)) (node (lf 2617548809) (lf 12214403126) (lf 2617548809) (lf 2617548809)) (node (lf 132506252353741) (lf 8412724220483030745172) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 828750302298767380) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433759) (lf 14630469639) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 125351037042746) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 909804098797781004) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905708339384) (lf 15570485270) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 100615985504407) (lf 1143997876691763224) (lf 100615985504407) (lf 100615985504407)) (node (lf 5033746499) (lf 131955623329876) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 6272631650169745866760) (lf 7181492323) (lf 7181492323)) (node (lf 3326235) (lf 8191291205416773091360) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 15033171996) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 1117012562409111624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 7231817308207136849932) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490135) (lf 1044931881982099498) (lf 3490135) (lf 3490135)))) (node (node (node (lf 73735) (lf 954846693215076376) (lf 1044957172494745668) (lf 73735)) (node (lf 3288686629) (lf 1116992771199664182) (lf 3288686629) (lf 3288686629)) (node (lf 5839151123) (lf 9371927891819419615318) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 7305703368091958116372) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 119856096297032) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 1053959967663112250) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820749) (lf 936845487771353136) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 96767358402586) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1261021641035644936) (lf 136349643374616) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 46734143692805) (lf 139652607492186) (lf 46734143692805) (lf 46734143692805)) (node (lf 13134604257418382426148) (lf 1044931879700398088) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522857) (lf 1044931881579446308) (lf 3522857) (lf 3522857))) (node (node (lf 10625473221738958618640) (lf 139646433034268) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535388921925) (lf 1144042956669141064) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 1044925282898968588) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3424613) (lf 891813893100847152) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79174032212100) (lf 116557561364508) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 8486466144289054965814) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726246480931749908) (lf 9150612001129799385178) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 114359142055956) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 1080981567373705302) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 1117019159478976570) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025162959) (lf 1071978764957499486) (lf 123710025162959) (lf 123710025162959)) (node (lf 3318163) (lf 7010501426313609642016) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635278472) (lf 9371927857734559154200) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8412670172895966150788) (lf 131957099724906) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400238163494748198) (lf 108860778528776) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506491) (lf 15570599972) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 1053958868151468060) (lf 12013838499) (lf 12013838499)) (node (lf 114362968211596) (lf 8412697194487219961932) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574823) (lf 12349177868) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408241) (lf 130853695766576) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 127556906319946) (lf 1335431)) (node (lf 30239724199971) (lf 1144037459110920220) (lf 30239724199971) (lf 30239724199971)) (node (lf 1712209) (lf 9371999943915899535436) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 6125012668180596998164) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81605370723245044590002182) (lf 128652189450298) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 925745) (lf 14630469690) (lf 925745) (lf 925745)) (node (lf 999917328870719638) (lf 9150666053121420951658) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783927) (lf 1044931880639922198) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268876933) (lf 10200776728) (lf 10268876933) (lf 10268876933)) (node (lf 11732696719070564040734) (lf 125358016593996) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12986944728738600452128) (lf 1044917586049024008) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211543) (lf 7231979448788838760480) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875818004) (lf 117653516009500) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535120453641) (lf 1144030862041055304) (lf 44535120453641) (lf 44535120453641)) (node (lf 8781695141208057757862) (lf 6051207673089068548108) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 8781505954281794551846) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 126452897726475) (lf 122058542137406) (lf 9463472261)) (node (lf 162730271342600) (lf 119858981978166) (lf 162730271342600) (lf 162730271342600)) (node (lf 1080987069898670284) (lf 8855464092651374805076) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192074449) (lf 7674566191972782178324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1187857) (lf 15301640203) (lf 1187857) (lf 1187857)) (node (lf 1466533) (lf 981896874993221690) (lf 1466533) (lf 1466533)) (node (lf 122060489244874) (lf 891797396467007514) (lf 122060489244874) (lf 122060489244874)) (node (lf 1040507) (lf 6272613645666841002010) (lf 1040507) (lf 1040507))) (node (node (lf 118209782210711) (lf 1053925882802421784) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 125358687682646) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 1044925282630533128) (lf 15772459235) (lf 15772459235)) (node (lf 3473693) (lf 828753601907441700) (lf 3473693) (lf 3473693))) (node (node (lf 14966595743) (lf 16107044892) (lf 14966595743) (lf 14966595743)) (node (lf 120410282221763) (lf 1117015860944044104) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609034) (lf 6051252709085342334988) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473755) (lf 127555698245674) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 1008889888743620632) (lf 122059079008326) (lf 1122439)) (node (lf 7315218469) (lf 8486421108292781178934) (lf 7315218469) (lf 7315218469)) (node (lf 14295916691) (lf 9150621006130030886998) (lf 14295916691) (lf 14295916691)) (node (lf 1007699) (lf 12349243412) (lf 1007699) (lf 1007699))) (node (node (lf 11879456905) (lf 981896878281670732) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 1026940568519524410) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 108864000188486) (lf 1826911) (lf 1826911)) (node (lf 140204310388959) (lf 127555698114586) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 84122774184073) (lf 9150503878454858579992) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681079912863791333380) (lf 131956428636256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425509) (lf 936849886690279432) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391789) (lf 12349374500) (lf 3391789) (lf 3391789))) (node (node (lf 88521290481808) (lf 1008918473160097820) (lf 88521290481808) (lf 88521290481808)) (node (lf 100344827939109294114947140) (lf 8043735291414593568844) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893035) (lf 828755799320117260) (lf 893035) (lf 893035)) (node (lf 3359079) (lf 1071957878195994672) (lf 3359079) (lf 3359079)))) (node (node (node (lf 106507) (lf 126453166161948) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 8634058111277509328950) (lf 7449468967) (lf 7449468967)) (node (lf 14295908500) (lf 9371981937213971415130) (lf 14295908500) (lf 14295908500)) (node (lf 8523817079) (lf 7010456384819777716246) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 1053962168632688730) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1144050653250650170) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862815) (lf 6051162634893771505672) (lf 140202833862815) (lf 140202833862815)) (node (lf 3514795) (lf 6494001599448057430048) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 9150611964845915668504) (lf 32437539397651) (lf 32437539397651)) (node (lf 56629748359235) (lf 139654083887216) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108608643239) (lf 1044949471886704648) (lf 128108608643239) (lf 128108608643239)) (node (lf 3350935) (lf 93469628776486) (lf 3350935) (lf 3350935))) (node (node (lf 15235080355) (lf 1008923970718318620) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 9150566957436944203852) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 104463000387596) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539313) (lf 909831590682116158) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1900728) (lf 1597579)) (node (lf 127005875298467) (lf 1144040757645852700) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 8265105231896812109908) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017742) (lf 7231817312605183361044) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1433745) (lf 589835) (lf 1433745) (lf 1433745)) (node (lf 131953275027600) (lf 15704342586) (lf 131953275027600) (lf 131953275027600)) (node (lf 9076798001593970114710) (lf 101164197519368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957162926262) (lf 8191210135125922136086) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 954846693886673028) (lf 963853888912588824) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015575691422) (lf 136353133035596) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101313232) (lf 1044919785072312328) (lf 15101313232) (lf 15101313232)) (node (lf 3326231) (lf 1044939577892519968) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 128649974464540) (lf 2214846491) (lf 2214846491)) (node (lf 1477224663142137864) (lf 1035945568885194824) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132506789404901) (lf 7453160222693544607756) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375445) (lf 1044946175365038118) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 819738704125280280) (lf 1044943978355015748) (lf 10000375941)) (node (lf 3959775267) (lf 128655075131446) (lf 3959775267) (lf 3959775267)) (node (lf 1080987069898670224) (lf 8855491114249139077204) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124957392) (lf 6493992585651732906004) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5435957261) (lf 15704612970) (lf 5435957261) (lf 5435957261)) (node (lf 1515669) (lf 1117004865827602490) (lf 1515669) (lf 1515669)) (node (lf 999919527894007962) (lf 936836691275677728) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1007725) (lf 7305631313796454940698) (lf 1007725) (lf 1007725))) (node (node (lf 7896026205551489900678) (lf 116558433779736) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14161633475) (lf 136353804124246) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 91268592222216) (lf 15504007363) (lf 15504007363)) (node (lf 3244321) (lf 828755800930730020) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 116553870278684) (lf 12819095703) (lf 12819095703)) (node (lf 129207314800843) (lf 1080989262411497544) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 7010483400919983849484) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342687) (lf 8781505956480817807402) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122313) (lf 1053925885017407512) (lf 15570911306) (lf 1122313)) (node (lf 1351139265060618276) (lf 8265096208204882935862) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 14698569923) (lf 9371999949413457674326) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 8191210134026410508308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 1080976069815566412) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 1117012562409111610) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701903) (lf 936853183950094398) (lf 69825498701903) (lf 69825498701903)) (node (lf 140204243271870) (lf 1044939577489866778) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 101715094462601) (lf 8634031073187070640152) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377247941) (lf 128658162139236) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558718603428) (lf 7231979435594699227144) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522861) (lf 104464611000356) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821472912) (lf 1080976068271767580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082885) (lf 8634031101774372962380) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1044928581433901068) (lf 7315693645) (lf 7315693645)) (node (lf 3539303) (lf 8781505959779352690736) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1155211) (lf 12214919222) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 8486529194683838267446) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 9372063002007264231514) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 828750302432985110) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 1144034161180262490) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 14630469704) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579599) (lf 1044912088490803208) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195149) (lf 7010528447911373914144) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 9372062965723380514840) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 981896874993221704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288199) (lf 1071984263790706696) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 96768163708966) (lf 3227975) (lf 3227975))) (node (node (lf 1351717) (lf 1008926169741606940) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 8855446073854818779212) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332299202606) (lf 108861046964236) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473779) (lf 127556101013566) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 999906881764573252) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 1117012562409111580) (lf 15369281669) (lf 15369281669)) (node (lf 16040730831) (lf 8855464088253328293964) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 15570403340) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42333143965709) (lf 1080963975187660854) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226791) (lf 8855491097756464660534) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631495) (lf 8855491123045232099428) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 6272631657866327261206) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 1117019160485757030) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104749883086422042) (lf 16107044936) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9371954918371161129118) (lf 81372987424776) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244303) (lf 1044931881311010848) (lf 3244303) (lf 3244303))) (node (node (lf 119857170497674) (lf 963870381587218460) (lf 119857170497674) (lf 119857170497674)) (node (lf 963883583311200390) (lf 1117004865827602504) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127008828350631) (lf 7010429357724455305228) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 909828290939273254) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1044942878440718398) (lf 1089541)) (node (lf 1035927981531652230) (lf 954863182198292534) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085573325) (lf 8855419056655101018196) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372022478413690945710) (lf 6125039689778361270292) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302663) (lf 14228217940) (lf 1302663) (lf 1302663)) (node (lf 1466531) (lf 116553870278714) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961242) (lf 792710508485935116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 25233924212) (lf 108861718052886) (lf 25233924212) (lf 25233924212))) (node (node (lf 84023517546408279848181766) (lf 1053925882802176024) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1144019320927797406) (lf 125358553464916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859683) (lf 7674566185375712411656) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 8781541979780278698016) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 14227767324) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 1026940568519524424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 6272586616372495335436) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359063) (lf 828759099868315690) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 918817895927611416) (lf 122058944790596) (lf 13221798021)) (node (lf 1053937981793255562) (lf 954863182198407222) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704933443) (lf 8634058128869695373398) (lf 5704933443) (lf 5704933443)) (node (lf 958563) (lf 6494019607249497178132) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 17046683659) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 1117009263874179130) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 101166881873968) (lf 6510321749) (lf 6510321749)) (node (lf 1711434936395595868) (lf 828755800259641370) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 18143619768329) (lf 126454038577176) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734412161093) (lf 128657491050586) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1044928581165465608) (lf 1876069) (lf 1876069)) (node (lf 3408169) (lf 7010555471708161441828) (lf 3408169) (lf 3408169))) (node (node (lf 53328528793629) (lf 126450682888220) (lf 53328528793629) (lf 53328528793629)) (node (lf 8634058123378647646346) (lf 1144040757645852744) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130857656139946) (lf 8781370831999322030092) (lf 130857656139946) (lf 130857656139946)) (node (lf 3514795) (lf 130853293113386) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 1138716) (lf 15571075166) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 9371900852629469298742) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262509879364) (lf 9150593986731289870426) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859763) (lf 1044942875622146068) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1080980467862077524) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 1117018059967332410) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 999913474338046032) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195139) (lf 6125057710773940551712) (lf 3195139) (lf 3195139))) (node (node (lf 720660063086346376) (lf 9150548914451132366872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 954875284410613892) (lf 131956831289446) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 7305793433487435923464) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 108862657576996) (lf 3359035) (lf 3359035))) (node (node (lf 87650737709102135901454371) (lf 1008922871206674460) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 936861435992506508) (lf 9150548943038434689100) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574827) (lf 882806691430170636) (lf 69826572574827) (lf 69826572574827)) (node (lf 3285391) (lf 1044949474571059248) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 13289062470) (lf 1335429)) (node (lf 3691372583) (lf 1053965465221333020) (lf 3691372583) (lf 3691372583)) (node (lf 14966972615) (lf 9371981929517390020684) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 82473304375316) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 918813498284261508) (lf 9328721978) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 13690830906) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 9150639029324633423974) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 6494019608349008805910) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 1117024658043895920) (lf 10268876947) (lf 10268876947)) (node (lf 69823216705591) (lf 117661435084876) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 828744803935240200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 12349341728) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 1116992771199516700) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 1035944469373550664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 7674512144379207122956) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342667) (lf 7231979452087373643814) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 111063425695806) (lf 1409392645)) (node (lf 3288653833) (lf 112162400469046) (lf 3288653833) (lf 3288653833)) (node (lf 123709085556881) (lf 8486511196778003169364) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662171728) (lf 7010483405318030360596) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1695903) (lf 14630469643) (lf 1695903) (lf 1695903)) (node (lf 1515699) (lf 126450682888250) (lf 1515699) (lf 1515699)) (node (lf 122610245066907) (lf 999876090942701580) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712122552) (lf 130851950936086) (lf 16712122552) (lf 16712122552))) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (node (lf 13356277955) (lf 136353669906516) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 6493992579054663139336) (lf 6913024067) (lf 6913024067)) (node (lf 3375389) (lf 8781587015776552484896) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 15301640220) (lf 10805829787) (lf 10805829787)) (node (lf 113813212455107) (lf 1144034160575987784) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355549880548) (lf 7305604284502109274124) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359067) (lf 909828291207708714) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 963853892201398296) (lf 1044946177512521798) (lf 188423)) (node (lf 3288686605) (lf 7822338321638029361206) (lf 3288686605) (lf 3288686605)) (node (lf 14430150867) (lf 9150593984532266614870) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 96766955749396) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 126452897726536) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1080981565829988410) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820701) (lf 11812118576) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529086) (lf 855785094605422618) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261025489527685128) (lf 139648178307096) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 55531042086981) (lf 125359358771296) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 855785093397463048) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162411) (lf 855785095276511268) (lf 3162411) (lf 3162411))) (node (node (lf 87046200935750735069642768) (lf 954875276826345500) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921869) (lf 1117024657037197384) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194667) (lf 7010510422517748121612) (lf 7584194667) (lf 7584194667)) (node (lf 3457381) (lf 936849889374634032) (lf 3457381) (lf 3457381)))) (node (node (node (lf 83572078723204) (lf 117656804573212) (lf 83572078723204) (lf 83572078723204)) (node (lf 4228243499) (lf 9150548930943806783542) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509764628) (lf 9371972930014716657754) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 958565) (lf 122055723565076) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 1117010364392734806) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1117021358502264890) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 5460866824533992112136) (lf 140202833862871) (lf 140202833862871)) (node (lf 3350935) (lf 90170691190816) (lf 3350935) (lf 3350935))) (node (node (lf 828750302635262088) (lf 9371954879332323426328) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1026937276964839556) (lf 136355146301546) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400242012120989734) (lf 1044943974328483848) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3522875) (lf 130852890460196) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 1080980466318344220) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 8486484170782192386124) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 127555697999884) (lf 69826572574799) (lf 69826572574799)) (node (lf 3441009) (lf 1071984266475061296) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 13960151120) (lf 1597575)) (node (lf 56628540203047) (lf 1080989262411497500) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412361) (lf 9150666036628746534988) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485231) (lf 6272586620770541846548) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187979) (lf 136348770959418) (lf 1187979) (lf 1187979)) (node (lf 11879694480) (lf 15033172026) (lf 11879694480) (lf 11879694480)) (node (lf 1108007568553951382) (lf 9372026982006338224234) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 855785094336987158) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235077) (lf 83567715778584) (lf 117108257235077) (lf 117108257235077)) (node (lf 96114251522628260181950494) (lf 126457528238156) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457250336) (lf 5903651732698609958920) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227927) (lf 7305766425083811184672) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875817996) (lf 119852807700508) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 44535120437257) (lf 981902372551442504) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076843046387410583718) (lf 6272568601973985820684) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490125) (lf 107763280150566) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 131950455947275) (lf 15570812990) (lf 10000343173)) (node (lf 162730942447624) (lf 123157516910646) (lf 162730942447624) (lf 162730942447624)) (node (lf 1008921229322190992) (lf 9150611997831264501844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192074417) (lf 87970862596116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1140957193) (lf 15435874315) (lf 1140957193) (lf 1140957193)) (node (lf 1466517) (lf 1026932871938015290) (lf 1466517) (lf 1466517)) (node (lf 122060489244826) (lf 936833392740794394) (lf 122060489244826) (lf 122060489244826)) (node (lf 1007723) (lf 828750302701420570) (lf 1007723) (lf 1007723))) (node (node (lf 6715326495144419672198) (lf 1116976278525132824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13624729795) (lf 126458199326806) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 16643981340) (lf 10671579287) (lf 10671579287)) (node (lf 129206375243971) (lf 1144037459110920264) (lf 129206375243971) (lf 129206375243971)) (node (lf 109412288176133265261609002) (lf 6125039685380314759180) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490139) (lf 1071957877793341482) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 1026904284635267083) (lf 15570878534) (lf 1237127)) (node (lf 7315218445) (lf 9150503894947532996662) (lf 7315218445) (lf 7315218445)) (node (lf 14698602707) (lf 9371981935014948159574) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 127555698065428) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 1008918476045942860) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669479) (lf 1035947767908483130) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034775) (lf 114361558278224) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204310257855) (lf 7231979445490303877146) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101715094462613) (lf 9371864807339775852568) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747289283) (lf 136354475212896) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 12349145096) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440941) (lf 127555698196516) (lf 3440941) (lf 3440941))) (node (node (lf 1008894837821472912) (lf 1026932871938015260) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114947084) (lf 8265096220299510841420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 7010528436916257636364) (lf 7584194661) (lf 7584194661)) (node (lf 3408231) (lf 7231979457584931782704) (lf 3408231) (lf 3408231)))) (node (node (node (lf 221195) (lf 128652189450268) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 9371927874227233570870) (lf 7449600047) (lf 7449600047)) (node (lf 117112082825364) (lf 9150639022727563657306) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147495) (lf 8191048005539336503318) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 1053962168901124186) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 13690830920) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202699612375) (lf 6272523563778688778248) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 91270202834976) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 9150620972045170425880) (lf 50031738724379) (lf 50031738724379)) (node (lf 47834058006599) (lf 139654620758136) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726957799) (lf 122054918258696) (lf 135805726957799) (lf 135805726957799)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1080981565829988380) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 8412724216084984234060) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833839) (lf 8191210129628363997196) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359091) (lf 936853188446388286) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 15973417070) (lf 1335443)) (node (lf 127005875364007) (lf 1117021358502264860) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192777) (lf 8855401042256591503444) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017710) (lf 7305604288900155785236) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1695889) (lf 1138760) (lf 1695889) (lf 1695889)) (node (lf 16107577488) (lf 16107044922) (lf 16107577488) (lf 16107577488)) (node (lf 1794139) (lf 693631316683603980) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 7453367393773962166294) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 981868287690506264) (lf 1237015) (lf 1237015)) (node (lf 139650796011694) (lf 139651667968076) (lf 139650796011694) (lf 139650796011694)) (node (lf 15101313184) (lf 6051252706886319079432) (lf 15101313184) (lf 15101313184)) (node (lf 3408153) (lf 107762877497376) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 136347495383068) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 1053959967663112264) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 7674521151578461880332) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391829) (lf 114360350015526) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 819738704393715736) (lf 8781541999571487998020) (lf 11074117765)) (node (lf 7181131819) (lf 131953610063926) (lf 7181131819) (lf 7181131819)) (node (lf 1080987069898653840) (lf 9150639019429028773972) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507124957360) (lf 90169885884436) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2214731785) (lf 16107044875) (lf 2214731785) (lf 2214731785)) (node (lf 12416491669) (lf 1144026463994478650) (lf 12416491669) (lf 12416491669)) (node (lf 6510321755) (lf 855774097408770084) (lf 6510321755) (lf 6510321755)) (node (lf 1007709) (lf 7674566195271317061658) (lf 1007709) (lf 1007709))) (node (node (lf 7896026205551422750854) (lf 117657945423896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 139652339056726) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 1044926382142177288) (lf 15504007331) (lf 15504007331)) (node (lf 3277089) (lf 7010528450110397169700) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 117653516124188) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 1117018059967332424) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 7231844329804901122060) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375457) (lf 108863060230186) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899020805) (lf 1080947482513244184) (lf 1071984268219891786) (lf 4899020805)) (node (lf 11068532859376584917004) (lf 8412670160794827784246) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 14698569875) (lf 9150666042126304673878) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 1044939577087213588) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 1117004867103031372) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 1144034160575987770) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701855) (lf 999903578733396030) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204243140798) (lf 107762474844186) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88520954912905) (lf 9150539907251877609496) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289221) (lf 131956697071716) (lf 117111747289221) (lf 117111747289221)) (node (lf 1044961022799544484) (lf 104462731952136) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359031) (lf 8191210142822503530532) (lf 3359031) (lf 3359031))) (node (node (lf 123156108083344) (lf 1117004865827602460) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912724082829) (lf 8855392030659290234956) (lf 114912724082829) (lf 114912724082829)) (node (lf 893029) (lf 7010555458514021908492) (lf 893029) (lf 893029)) (node (lf 3359083) (lf 107763951239216) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1269899) (lf 12214255627) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 8634103147273783115830) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 8855464099248444571744) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 7010483406417541988374) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 1144034161448697946) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 15033172040) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202699579551) (lf 5682263782215928414216) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244301) (lf 93469226123296) (lf 3244301) (lf 3244301))) (node (node (lf 120407194820755) (lf 12214255644) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768226848774) (lf 1008918473160097864) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 6051198665889813790732) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 1044931881713664038) (lf 3260743) (lf 3260743))) (node (node (lf 303139) (lf 1026940568519524380) (lf 303139) (lf 303139)) (node (lf 7449862223) (lf 9150593979034708475980) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 8781541968785162420236) (lf 132507192090855) (lf 132507192090855)) (node (lf 3506547) (lf 891820490707484740) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p36292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c1e0409380fa024a110c05904410f0e04183c2878f020c1e3422980b208a2112c0590449088e02c8222844f0164113424581020912123c081048d09260408248a10f0204843424b8102092a1c4c05b071104de02b8136827b015c09e413f80ae04fa038c05500e1023e03e808e812301f4048413b80ae04ea09cc0570271060e03f8182830301fc0c0418780fe061a1c5c05b07150e3602d838c870f016c1c350ef8d1643ba85fc337217d01b601c806ca327035c89d506f80b241ba8c8c28b2299073639e81cca31f015c0d8815b026d449e0d8805702a6449a8c6c5410049023603e808ca3171a34355472980f2069417e872902f501be02a816100dd46260a090cea30f00fc8c2c07d019a02321c7c05b071d460e0da850a8e531ca412051818a0e14248bfc45709751d4630086e08e531d44394478f8eea1e3a8bec0e10286048a8bdc02106d945e60f48208a11302048444709953e2dd41878a3e812b1c2404a517781ba10140595175810209e405943c581060f1289ac095226a04928b9c0cf22e10f2604183c8a2e3016413d80b2a2df1014285516d813e0a723ccc79908491c363868094a2d70afc17547038e0602523fcc81b0ff219728b4c2f305d5447605680a722391dc63f38770853718ec14d51678e2e1c9a382c007012a1c1437350a184fe189a3c1c63721411dce3ba87828e571dcc3dd872a8e4b0bf404a872502f51be613f863c80cf00ac02680bf0316019c37c8106a26307a48985165897e112c26b84a6a2ab01648aa516384fa0c8a8b0d1530466457e3a5880ca2a719b48a9515d90521da640d87688ea31f9c3a8515b819e0a5a8a0c07d019e45028acc27b04411a8e35191578d8e201c40d88188e971fcc3a540698136029c03446f58dea1e928aac27b2239454e33a86a2a2a320a43d8c81b0f61202640588088e171c2c04a479f90361e7a8a7c42d0c811b4633f84db0da14426151830f06052096066911e8e1f209c41291088df31c3c40a86f8a29b101c059477d81961df28a5c057037a0b4409b474f90261d3a8a4c039219d1d0e40187428ecf209c3b3406b806e01aa37ec8150df9422e32e86c721161fda8a3c6d1228b1b1c8458824a28741dc3e451218cba44843e45141807e02323bec07d006a0232377c783012a1bbc3864707812a0df438388030ef944fe205850aa27b039c899513b8072428a034c03700d144e60418401016544de89a8094a26744cc04a471790061c5a89ac71710061c1a899c7090e32048a88fc07d223d1c4e4098712a2630a1c02c82cf044144be3f38728a25b068c091512b80aa01a23bdc8130ef51c963928705902a1c120c2c07f030944a604d8296a24f03ac09b473b8e76449640a870ea243209c3fb50bd810244823a2c08321791bb63768744a24720a43f0c81b0fc144861418248831301fc0798188a23f00f4046511d83d208823f8c059050e07a411146f38de61fc288dc6750d9e41e683c86a0a23300ec84c511780fe062283dc67520f50c86207851c863f0c84056831ea22b02bc19147658c0e1b7237bc6f70ec9444e0f981f50cd51bd637a880ea223132c0e48512a21f04bc176510d8cee1a82885c1770329442633a90f8a20f036c0ed51058d060dec240510383820c8c0588508a2031a3c17a86aea1ff07b401250fd807e082287dc6810da11d7e413875ea1f31ad436850f7823211d287ac12105951fee3fd865ca1e71ccc3d0c80b0f41350e34486dc9a33353c6a182fd1a311c8e37a8722a1e31edc3e3876c8f5f209c3d750ef8b421aaa876c0d9052d1bc6378876305951ece253865d0f66202c3fd479d8f3a1e9e41387a6a1d719ac874c01f00421512873c1f9050a091a872c2830489438e1408246a1c30d741f250df8d6a1b343178825104e1faa86ec6a121b7144421fc80910161f0a21ac435013e10fa86cc6710886119a86bc00d00420d9a86acdf904b23f7a869c08103d60a0c12350d183d60912867c05500dd427619b909ca19b020c20483370791432e20781bf091e140a0ebc09f015e075a035c05501a6057c03550c98efe1c663f38718a18f0e24862c5730afa19aa861c0a501560092860c66f0aa207be36387cd101620720f6c1ed03de19aa24ac697092a016c2048388a17f016c2048386a17b102c1e4415981a606c40ac81d4a17718f4321827f2173104c05950b781e2118285ac65f0cca125a859c1b50a0542c6069805502c601a2857c09903bf029c0ed41d983be026c0ec50ad8d121aba855c51b2153101421e50a7815a076a852c5a90d161aba036c05501aa01b2851c05500d9428606c829ca13f09fc312509d810610241e0449b8936198424a509381060cc4849509b8806141602d832f0711140628280af0a01426602a80d700d9425e2028506a12b01542018388a1270f7420083c0a123100c1c3508f840e0814012508d894a1b1c3d7908b904e205a844c2850491421e0f88244a10b19b4351854d2107201c3e5c81b0f95420612e87598d8e1d643f9881ea0ff1ae426183a5095541f625f84a6a0f71a8c3679079900a41de41388248d4b19b433c86a485ef0bdc357418381f6060a83ac6650cc2165c2c8828904411a9e33686a6a0e719b433d86a4a0e3114c22a8024a0df07c41408228a0db12fc35c84d708961292350c66d0d4141ae20d841f17fd) (ReplayFast.packedGroup 6 0x11a2956c7bd0f914aae28992a98f8a20ba953c457096d4a962f386cea547114423952a1850a434294fc33707114a7615e86aea537152c94cc7c70fc548b6346928686df01d403c922c86cb0d94008836ea52f1ff43798632a52b0344047529386620d9a948c6ab251f197c2ae528d85761572945c2c30cce1582944c7a5102d4a1e17c86aea50b114423a52838772481a940c79f0f96152c32b84668b73173c2dc527f88a211e2939c6750a6a0ee425a92730b8949f6228927b86ba11e293cc69b093949de34d82eaa4eb113c23b52738bc649c626a86cca4df1ff43ef85baa4db19942ae855b008e0ccc1b3526b889e11d2934c35d08f5499e15282c2a4cb0d742b0526381da0602930c42d0a49497e34d812f05d5497626a84b68b73179c2dc525b8a6a171292cc3b90969495e39b8816a4ab1a6c0978496a4a7026c0c052518a720092254c4d90951493e3d08468a49b0a0c191524b900e1a82924c5d907ad491e29c85370049491622884b4a487198425a52418bb601d403c829504c148862609220a47f1834059523d885a147291dc28b0c4148de91b84b8a4730d0c1f252378cc21b7c91ac1b923f948ce3ef87fca46314d42ae522f8f2a1ed2914c07b00ea48a2916c20304c548ae40487e2a45310741eb5227880a10cc05952258a5616ea911c40d0c41488622284aaa43f1e5439a521d8d261b8a90dc07b07f21c0a90cc07d019a02ca8bec32f070d1d062b587db0e810c5e17e83169cef0f141e4833107d9069e73b81a3034d39de73b8e7503563b6a73bc1a9034a06b473b4e9d81b645f20d3c1a7034a3a72389c7130df5485e29d85c4a42b3f84909c3931fbd484613e91d8a41f01fc27984e90166004c88b44af836e03cc0c04183895e060a906c0f90301482e06a92098076428a903c45709ca12d2902c16f026d480e0769201835e06028ffc32f091e46aa8fec181030a03ec25a51fb81aa01c28fcc0dd053947de31c843ca31b150c8c651f584fe47b22c4c5830b1219aa8f9c5450cd547c606c81d4a3df02b40ea51ed8c720a728f5c6950db547a606c81d5015a0a5a8f3c33b067219aa392c07904de1c928f2d07d06cd478e2018388a3c3113c23951df8c161b6a8eec445094944a60569128a3b7035414b51d981ba0a6a8ebc40f071d4756067911ea3a7146c0ee51d18d2613bc36f51a78362469a8e7c1bf026d473630a86daa34303548d051cb801a44aa8e4c5350ab5471e30085c8a34300dc8d051c584fe0a5a8e1c27d21d947060588436a37f070418e51bd85fa06940bd51bb84fa07048bb50b9838242e28dcc53b0b9546de30180b2a36b09f414b51b381d604fa8c8c1bd00ae46428d8d07d06d50b8e17182dd0cd542e614590b8a35f14d42e551ada24a04228d5c40f070d01be01b806ea35300dc8675189806e4622003c1250e32001a8d3c15b03a946960118368a34707b410447998e061e628d0c1612255467e092916702f917ee3dd85faa32f465c18e519d882214128cdc0392255466618f831d0d26465e14586da86fb0ca41be517d8a36076a8a3c6930db544b62eb8790a23707bc2a751098ab20daa87dc7ad0f71431e3d784a487c703441f1808ea0fb0cd4199866aa0f706cc0ea48278d2613bc36d4823806e44aa177c18f05dd208640b87c50a21207e0a09148903b205409c481b828e032a40cc0d10119205634d82e885df038c39442e785ce198c1774813819a0752405c6b5228d200e02d90c6892b125424b472984de1ca2033c0e300cd200635a907a8ff7067c8be47f38d7644223f4c6b522351f9e35a90fa8b731adc2dc45bb8d6e16ea2dbc6b70b6d16d635b85b489531ae425444a58d7212922a7c66f0a9d05ee03b817a82fb01dc0be437d80a60df21d4c07b07510e06029838086ff014c1bf421980a20862094c04f025104960278124824f013c0934123809e048a1d3c07b074d0eae03d83aa811701d4045446b8ce211aa237c67108dd11b6338846c88d319c4234424180f209021d6c07b07591b3635a86cc86031aec18044ab8d7212aa253c6b9094d1f9635c907c860f1aec18343058d760c12181c6bb0605119e33884668d9f1ad436746d38d6a1b4a2a8c66f0aa1152e337854a8a9b19bc2a647d990161fea3e6c80b0fb11eae40587aa8ec7202c3b1474990161d22390c80b0e411f1e40587cc8f23206c40041e79036079a3c5c81b0f211d5640d87548e63206c39846e990061ba2388c8030e211c0e40987028dcb204c372477790261e2a3b7c7770edd1d763bb875c8e9b1ddc3a647398eee1ce23e2c7c70f891ede3e387b68f5b1f1c3d647a58f8e1e923cbc7c70f2d1e263e387888e6f1f1c39b47df8fe61f923edc7f30fb51e563f987948f0f1fcc3c347cf8fe61f3a375c8270dd51f5641387de8f7b209c3ea47758eea1ef23cdc7750f351eee3dd87e88e7f1f9c39f46e7902a1b9a363c8230d8d205e41086c69003206436347ff902e1b1a3fec81f0d8d1fde40e86c68cbb200432e47b98ffe19723a0c7fd0cb91bae3fb865c89a71ee426941e78e82079a003c6eb000d1ba637480068dcf1b9c00346e58dca001a065c0e7009e44b201ac0cb006a44aa8acc05922b1459635c91648da31ad436851958d1a1aba873c08121cd438e04090e2a1cb020487250d181024342848c05b212142ae06d90aa8783)) (q (ReplayFast.packedGroup 6 0x2a404c91ec9e0f3c1c695479d8f3a119a9c4c0651a494e0e02c80551a6e4e0c7bb53878d0a1eca467c22f045a3d12440c8810426233a9c2c5330b2d4e0e1188f34a703002400a8208a1f71a0c87d9104a67702ac04c933aa6ff003c11045c38b82170c2c8537d80aa428c038800b03a202ca9bdc6650cd207ea9bcc03b219d4dd60088017003a008c99ad07108ed4c662088388a5eb14ec2e6519f8b024bba783cf07045e3be2893c3310781316634a86dc98a7444c11041298346039c0944c4988b2309e19f866a93ef054c09c421984da08623b6c1a301ce062c0a1919e8ed72a7c3b5876d23a20c24328864b0cda4bd43b688270cee2d9c3078b6c8ed71db48e8830909de19dc33c86510ce6193436282dd13ee4a9c0b883030ed61f7c9ba4c1f881a16f419f83c2959f12bc24b42dd89de209c8e8926b261e4cd428e912705ba113c24984732136160c33549f793ee130426289ee93ef309c2678a048edb19dc33c867318a61db462484e90dbe1b6c18485e30c1e2b3c62c93190d8a4de42288c1f099e27da9bcc6510c9a12dc25a8171073e0c0c98b85b4a6331944325866d25e91db633b867918a61944339864f0c9a4dec567876d0db6178c30793188edb0c2426a937906061db43db84a7098a27da9bdc6790c9a19cc328867718a61b742f1860f26322b3a3dac7df0f694c6662c931926f305dc4fb537782720bc29bacb3b104e178c5b3860f16da2a7c9b9c23f0b6d4dc602c8223003602ca9b7c8070f96152a3d9c4c50d720a8c0bb87b2a6db181c9b5c6910db54da62f083d4a6cf113c9b2c69b0cd54d7e2ee935ea6c70d2c9b0c52b0a954d7e1a4854aa6bb114428d84b724064a129adc5b522461b329acc34b2501119632b84650a9d4a8629a91af254217129abc3b907d54a4e2ae855b008e4a4a9aac5e101124d4e3fe879507b54a6e2eb85e70a564a6c2da517b801a45ea9a8c041012546e6041808123714d3e3e387eea69b084c7c6534b8d6a1adc44c931311294d2633684cb0d454d1e7da8def049e3f4a9a2c4cf02064aba3b2c6910ec94d0e1018550a6830c249804ea1883618ba6cfc5290cde422a6cdcea11b3e0f346cd4ea1879e0f44750533f8d161ab299ec32d0e094cee31a843ca67310744105337a59e144a99ac44f09de1a4c24b53338f724cc63d28466a65f1e943dc48d98bc223628c7c5e30d9d38662ff863e9b0b38b470c818d1b09382626884c511a9360e6c1918f05fa3822385c5fd0f761c2a6bfce25031a35fa400c66d061e2002704c07d00fe38248c7532d84a609346ef532b9b92093c7a35329810601f421683e89c5319b43514e178a5615326dcc08300fe13a425c4d838102385c6c1818d031e38a26c1ce1700fa02046c1818b1b71236604180810baa177c46c5327874a1292992c44508d14c76041807f263943d634390f4a6471aec944531d88a212ea704d31d058e382473981911b254c8608f82caa63f168c355522d8ae219aa12bc2570032028409b813f245a231298ec07d00fe3acc70a81911b494c6e3fe86f30c5d4c662ea823f060e16dc98bc7df0ed548ce3fe8eb58f9e152a70bc07d010201fc6d38eb50322385a8a2d2330b6d236e8a286ce91b3236c8d788d8897b020c03f845709ee12f2989c0830102471a485c5d50bb6242a980c6bb25e94bf69808ecea31f01f403f8dab9b0e36aa12bc0a1003204fc8bf8257116138be72d818f1be9361e6c38e2f031e36f212bc257111a219c00c81772626463c97e46f18de220aa6d5cdab1d714c5640882caa62701f403f93131c45204637b8810a6273b040c88db2a61f13bc28f42578032028409f917f11620064050813702ae2234433817704ae028400c930f026d4c4621e83e8a61f04640508019027e45fc45880ff111a219c33686bb098a229c222924ea2ff020c03f917e84af01f4040807f1b52095c763530d8dea11a26d8c191031636c2985c6f30ff9493e92787f6a6134a2423353078c02190297ec07d00fe4bf2982c66d0d42201c3e587910ca6153270dc8110d4136ae70d81911b55361e0c5818d1b0d4c0e0c78dc4a60337940c68f08a5ff1a4c36f52fd9caa3b4c0c78deca5f70a040f88222a5f309ec97752f7881e200a97ac5d5047e1ffc3b38300a5e707dc0fc866aa5e31ec43e08512a5df07a411152ed8a12026c21d52eba54e0f2205dc0bb018a33ca974d0470a1e3c7a973c67d0d9d4b960d980b2a5c70364970c1b501654b7e208838ca5bb09e486852db83664b2296cc021257e41c408e52d78bae4ac2387c70f10094b562a892d3a1061a82246c459091a0cec33543ab80ae0eaa90dc52b0a9d454602391b09b130f3c1e68d888eef18c43a7c6f310190fe68a884a68757016c24d43a988221b6a120c3cf011505e61cb8ea2800b068c073817a80070fe42d98271017a0f3c04586fb0e9e1ddc1d483ab0006001490d817904814b46143831ca59f1f1440b52cd81020a0c05950cd8b8e4332965c28704414b2613e831ca58f06cc18e52c5813a0c7289ac04f22694b0e0238024a58313bc18f52bf8a7a4af634c866aa57702c404f8223001e428a95cc1b701e604fa95bc40f07194a7e204929ea26f067c89b8126a56b06e4141831ca43f134404483db243e066214fc0cf011d0a6614f809d05314ace83b86cca56314a42a652af8886) (q (ReplayFast.packedGroup 6 0x35a4009808f09c6077c0708055009644cc03a807b19f635c41f0938089c701540648dc11a95077e02a81a32756346a047c05500b234f405480a7058a0b1c18e8d5e8027016402a8d3d015209a413a8d4b0f0635ea004c09919e6108437d81df01c2029c04c805500260024286851b075635dc0d583fb08fe4ec438e877510de138c24f91171a36063c2518cfb1ae20f7c04746ff8cc219a417846fb80aa33cc0a08143275234a2374c08507d50856017807501c2067c9d780b90dfe1bec38b86e90e060854091401580aa355c210839500b6016400480150ee6243c7c49019045a23b47a9477388420e4c054809900b601643b989111f0608bc14d8fca8ee74ecc14e88f90ee54ece02c8f8d045e37047e953b1835611fc092442180b610848075381813200240474017802e00241ee9093250a0d9a7a4c00907c534ee81e839720a5105e28684168843108415d8dc12702016c69d822d1e91105e2878416a75f06449d746e780f2079437353af8172022a9d6c02f031e04229d5c0a7002606029d4c0a7013207529d3c66108e94e962ad93a38cca11e23c4c78907350a7631d829ca74310b468b539f8a66156a9ccc80d0d4d4e4e27187750e394c9631b829c9f0b17b42b44e6d8dea1a9a679ce6d1f0a4c949c982bd19e54e4e02c82bd1c854c967c28e6d00b233c66788f8a9f0b01546ab82bd1f0939b69928e6d015247647384e6d80b63e1473483951cd94c969c982bd26494e4e05482bd23b24072992c05b264a403c9c8c395202d22169c68884a71f0e4c824538d872a418a9c5c22d1f454e0e05491d920914e06147822f1a75240648090608e1f1c3c8a9532580aa355a93dc6890d550a760548099053944262609324a20b170412350af845a3da27ffc22f24253e1602a8d069e6f0abc3354ea78a5617442a64e7d8a661572707c6650cbe12626e0c0a901320a5a6d7d38f1a7d1e263c4880e9a2f16bc2d68d138a661582685c5290a953406680822d04623e7c31d8f7c9a033ce47b4822f0c763d2a2ccc697271516562cc865f0b2933ce1178e4e99e308bc7e84911a0120e4c808490fa01a241e1c99002920b005c00491088ee7233c9c144178ee6016c20b80551aa621f402a805b1aa6404402c8f85045a3d4447cc559270123b62ac8208805301d4014808b0dfe1bec38b8703041e048a472c4b5222d1dce15e88e50ee520d641a8ebd031e370241ac191031636ba3b9c2bd106a1dcc1cb8417107a02ac053805b00ae3cdc7538e690a0605149428861109e212c35384c70dea4362473c1471c1d239602b805511bb42bc0b3485f889e49ea41bc3b90b8920d63b98397082e20f402d80170012415c81d883706d620d41b4483780b601647cc8559045a3d9a41ad38b06ba1a5c2d54773882e108602a805b1ad9105e20b8421083e20f41ca8391106a243c3538807100a203c3cf90770f8a239446e88e7098e436423784670a26193c2248447088a23e441b81430ee6217a41bc8ed106e016402b80550096344c68584f7122243e436681a104e6159c37783808ee705040cf81250e3a1dcc1c085650b59237620c841f106a2374472883d07220e5402a8d6906ba16ba472c395110b01546bc4835872a015441a8d7890871a449c64835906a01541c883951ad120d600b800919e20dac2ac859d072a105c210841f107a02ac053805900ae015479b8d111a7a34cc41a93910a121a6c4218d5f058e22146799398908702a40538324906b015402c8d3d00ae344436488431a021b649cc88e5106a241c38586a7033e203c3e289049a03016402a8d3d0dba33ce31b822b1a9533c61ca80ab014e015479b8d5719e633fc67885028e17016402a8d3d009635ec9cc82750e15210e02c80551a7a015c68886950daa1a4436b93991086357a67fc693271533ce05580a70a0e33c615e928499df33c46808cef031a33fa678ccf119e6063c68b4cf18322062c6784e2d90fa354a3cec4430f3a4412482c4c70a25221e36c82f091071a2435648818bbe4d0a43ec395072e3ffa421c2c7110920f644d888310863cdc73e8e2d0d560bd4053809903ba016c02c805700aa005c00488871a2235b469e83911ad220f443e888102420dac9c988a8910f016c02c8395120a3e6441ec88721de20f279bc05b00aa35dc1ca9054920b016c02b83951d4e051c791488790a6107c42f488391060be480d488385f239f2440c59f0b462204441841f110e084c4824d3b80b6016402a8d3b1e6e08c47bc53938d1a4e2a440c59f1101210e9c982f910854e76115822d1a954e6602d80551af6159c6b64843a732210a9c8c0ab014e016c02b85092722141a9ccc0a7013207749c9805700aa0bd49cc939f1a2235cc694814310fa341c16382bf1abe4e741158d4b242235e29cfc0a7013207749cc8057273e051c0a4822d1c1e0afc9ce539fa732015c74081451c6e0afc116939d80ae01549cdce8b1a66051c777539980b2015c02a8d3d272f3a340a38ef6a717016c02b844f093138b605580a70d1a38b2480d06723b23fa2441c8830426240241ed38b10794e5602a8d76a72739f480d539188ae126273ec0ab014e1abc8ca8e2d8d121422687c1431a1d3836716814702923832716ce2d028a39f2959d2b30f7d4e3e1158d4c9c23051c0a48e10a71b016c02c86070b314e2e109885aa3db) (ReplayFast.packedGroup 6 0x19029ebc6930cd54f56200843ca7a7027c1e453d18d2e166a9e7c17713894f3633f84e110154f2e9548510a7930f2420083ec802b072400a521fa43e26ba21fc513087e1a823f1c7e30f8e4d8244dd2030a3d0026004889aa78f345c2b153c5a1e20c1a351c6790d454f0e2eb938ea44b174491253c1867e0f229dfc6b70a5a19dc3fc924aa77b1a44299859aa7771e943e853b3881a0a149d94e2f9c5e191c32485bb0f6a12aa717c7ff24de1ebc71753b98d22166a9dbc33f0662156a9dac1f903d615729d9c24700460f22996d32d10554ec6332865f092506260db8188a71f1e4440386a6989331241e452578b3e14cc9c7419ba4ae066a9d7c7a508d94eb629485d724654e7e2cf939ea7571f849d4c7ed0c5d4e5633e85ed0d994e3e3458590a71b2db42f68b649787179c2f98bc29837136426d8c1aa707119c24083910a214e0685b866aa6fb116c335536f8ba22d3a477c8ef02d94d8e21f86a6a6ab0dec2b447d98fb21f8c2dd534b8696436299dc3870b3520e641c8bc8a65b20248a9532b8bda4b9a992c1af016544de0279136a4df1adc93753038d6a1e444039152a5db175c36352cf8b9e322a914c6752109487e0e48944a4370a1431f52138d121b7a908c5cf0ba2285a907d15d0d9d481664a85d7191147b62689354a3d706fc9024725834a1c927c2c67d1f0946b6069937ca24b4cb49955117880a4bb2885c5e1243d0c5e1378316910b17444424847882a211a873c0e327591b9e02886e6a1c74e3c82b50af8ba24d8a254c4bf0951421e2ec922880cf05240335079819e042a7ffc02f275d27de0d889f685bb1a4c16e40bb818202ea7d0c4c7255d3a760da8e9c8ff7013c3fd41df8aea077a7c4c28321a13e0e35d934a830706ec0c14f538b7e439a7a4c281210d3a361e283c308a20cc423c4e2f8cae12aa6e0c4131b670a140594d718dea1a9269dc59f0d5534860f4822099ff080c2ef92b099e709ec1134c3d81d60034010926b06d5243e0f48224920b175c2a549018c661d3c35348f98cd20bb2477c13d236605ba475c0d1012108660f2821891bb13dc953485b8982216a454d015204616cc7da4885869e486a437c86f110a17642eb8c04910b21bc64385dd182121be2e785d30ba2301a430c5db1879216e26784cd13a5214e7178ed8805300a49818ec0909f1a0c33c867f1925212e34d86990715211e1ca8d3a907b20e45e385e5179920e62f685e7178120ce34c85330b211e0e6bc938d20ad1dd634d848f05d91dce2eb8551269e18c239fc03701d6055408e470b83d6082237dc06512f9187e22884b68c3b06ec9314599898a442a28bc66b20fa138e29f8024809719d40254421865e424220bc57926310eae0f890e286ef034c0384373864647ac18e432585f21ab214ec541076e171214dc61d0162187a10ac5ed0d9e20ac3b187cd059219642b541df8cbe1994889827b0445042e020808c815701dc07381a30e0902a603890cf013e00441c340a78bba152a02bc6770a524dbc350400980b2015c2108009014e0e547468eab1d5a0a741178e92814f015c02a8d1081330aec2b0408f824a1c54892810a80b713042228466809741e436640178456348200ad2cf0a31004e230866a8013004c2108009072a00540548525002e43b47f2401780b208bc7cf4015801210841c98059002e33cc0048015015201647a4804b1e663bdc8ec822f1e09012e0a293ab00aa03fc02b8167107200a60c8818b1b65005e7cb93831ffd0056009851b07561084004801508fe22a200ac421072a02a402c8fa1045e2402009ccf3001205142108015002e00a426a847f0756004c4274029802e0024679814501fe015c02a883d11ba218200bc00919e6051407f80a70132015c02a801710a6076c0b340178156026402d8437079610840048cf3028a0e5407080ff00b2012c353880f0f8a023c9c78fa3002e3d2482e8e0707ee0cb405b82150a2e14640d584cb0051023e055809900b610f400484210726016431d808f242608bc7cb408f88420024353880f0f8a02ac04c805b086e0f2c21e8cf3028a0e5407f80a700b2012c7a4808f250a49ac28181df06e611fc1bb8fa11c0a085428b408f80b22414680405b99e600242108395072603fc4429043064a0a6c02b805b093602ac053808e8537016414d8f9e864b108400483950726410c02c8f9f110a33cc07f80ab014e077c23f90610a064a1414dc905215d077e6798009028a10841ca802b01c203fc02b805511d6213c3538167101e07143e285170a324ec426384cb235a1c52047d28519fe141a009c2f911dd002667980e1084203fc02b80550df600246948167033e004c1f8837906ee0fdc6b9885b109e04946b885990e2a005c42586fd1ad20d1c0198847275e0f7c67d40138df6015467980ff00ae00240b388331a52016469e842100260b141638d5f03be023c6bc41df80aa33cc07f805702ce34a46b984170a4a214a047c19f00b2015469e80e10156029c04c804b2422352c13480c5012a44d439f847d08fe4e54047843d2676142431486c90e15023e05480a70132015428681cf03160c949078d1a802720cc0cf805501c202a404c804b002644cc06380c51ae6352c14d8d788027016402a8d3d04d209d46a58d7b23da4c9444240098df610846798055001222146b9839107e2)))) (q (q (ReplayFast.packedGroup 6 0xc8aa94c0f50931548e20c9522aa4f130c9e64ccb99964a5a924c41b2491315e33b8c56aa4b17647145523868e410aa90c45d07850ebe1f48e77075e1d12a8fc34b29c5547622284c12965546e34b8592aa3312648e78492aa2f2bec51681211271545651e894902422ce2a89c52b26bd3d16197838a9e6b14ac2da4d319a623cd41178f44aa230e945f3550f82423a62a86c44508862ccaa85c66f278554061a79500aa1313bc9b653a98612474286ac7cb27513d9686a8f64a96752cc3ff55078cfe1a045375505813e142aa81d5030982130c5f05503985213345fa52d7a2424b5aa80c34b170d53f61a794fca9ff4b5c5b454fd86962df2a7dc44508963082841c5e5210541fe217842701651ed63da907ea9f319b435154738d6e130ca3954f78d2e19ac271c53d09c553d6a2a8024a9e719eca0f54f186ae11e2a77c44f08f253b6023836929d7008c104541f8a561744a0f54e5a45e1532996d32d0da1507626a941ca833011c23c4e178ba2385a915c047234548969159224a7bb50643e453998c0e4db431f91bb0c7948be3e79398a107177c33787910ffe4f743f687d50c620934a7247e38fc65392442c66f0d6e221270bc6a12106385a1ead22f07a9431e86387c887f319fc22584e107f243e2a74c7c725ad4aae95590f8a8171a3c17a940aa5e312fc978906ca9cf010c8bc4c878baa321a959c67f0bce4acc289496189b2136c4b054e58a5616daa71c6b703de4d82a70c75d0fa5537e9a78632a9bb14b434285e529b7084c2b554d98816140aa6bc40d184e0f22a6ac7b50b69534e0118460a9a311b49dd9360910b22143fb4c058baa3012a67d1e7071d533633793dca9970d3c9985041868e410c82083cf1bf1314e1448c52a82319e4a0854c9813e1422a63c0af086d53162f184d5280d530e22c908ea98303dc09d54bf8d221b72a5ec45927ad1d3e3a78632a977102c1e254b9852a18c2a5bc4590cd5240614a8900a96b0e7c91c54b38f5e129aa58c4db272952be26a8309242552b61a1805aa95707a42cb54a98f2220a436654a78d6a1adc64c54a588160f0aa51c34721b1528622b9468a83b178c36d46e58dca1de41aa455f8a66157a5ebd41d17ad527e22283a5068e106423383d50f2a1e8aa4ec5e10baa2f72a4dc4450fc95266007802306cd525e244866a97af2f5c26484bf17a92f5e5eb84c3184552563279308a57b14cc95e549389aa508aa48c5d50bc22fea430c5d510c1523e33d867714c1523614a825c842b1a0410a4e6d9cda11aaa45c40b0a114c4603e8083012e0294988548988864c22a08c52d0bca5042a43d0631e66143c83353b58b5a4ed2a42d11907d12a1633a867b0cee2a12a41c52d0bca16daa40c44f27ad51fe04f8502a8fb3c6c818850f206951ee29c81faa7934f241f5547981a210f2a3bc279048d51d605885028213042439dc73b039d51ce3ff87af20fd4ce62649338a8e30cc41e14c158baa178460a4c978baa325a608c5d5182144f6027913ca8bf1754a2f546f8baa1784609546d8b3e1ac2a35c77722a551a62cb859328cf10441c3546589b6012aa31c4e10d99508635c9420a8c30cfc2ad545f8bb6325264bc5db192d517626d91109823176c2f08c10a8b7132c26489daa8b30cc41e34c878bb6177c64354578b56190a02bc5df00ad515634c94538a7e19aa627c4e109b2313aa28d45118ce13145095451897e132c503544f90124432a26c06502a1511e3328661288d512e20c8510a89326ac25f89aca88f08742cd5445868650d2a21c45108e64a141989441808a0da2a1fcb57099626daa1ec5330b3a156aa1dc089163d303e33a8677181d50e62969410a86f1a5c3354bff97fe277c2648a1297ff13442658bfe97ef2fdc26484cb13ad2c4ea1b8b1309a226b2a1bc4c9099626925fbcbf709a2282a600d4371802134450a54378992132c4f0540188a2011c0218478a24717cca00912325cd279ea1b84bf098a279aa1bcc230996279286dd0db22a550d62e892d326c150ce3e78cfea863177c3c8542f86964cc63e89360a15f0d2c85787d1a6621f42a16c4452857110c6255427899e509aa14c5dd069e4c22a13c4c1098e27f2a0dc40128355096023836aa84717cc33e86cca8431114984541f84064212a0ec4c1099a131c5f5541b885a0f129efc6f927bd506622186eaa7d74fac3e85159801e4562a0bc4db0d9950461bd9410a82b131c4c55411a8221a82a09c7bd1009504640687db0ad14e0e294867721094d5629685f326a949462b1855d06c2494237cc6f90c85428685086428f5b1f143d687a50cfe110c26d9382a81f1a64176531f8d1a4c7a984c671261150362168520a81716843565409885a18f2a03c6890db54fee9fd83c2a80b00fc0494c27867a309aa01c5a30c794fee058809f27f5500629685f30b690f6604483d8a7ff18f431f827b84f64ff606e8296910b1f1c4424c058bbe178460253fb852e4f9a9fcc75904c54fde04488170f2e0f629fac3670ac14fce9f993f5139e13244f353f5899613445eb53f3899a131c26789d4a7e327c42688be0a7df2c3426889a6a7db100428e53eb8f4a11ba9f4c5330b3a15729f3c401081a19029f2c40107854a26944846ea7c70cdc20483c2a7c340c4814839120494f7e2068626a7bb1adc29585d127b707bc2a653d98516) (ReplayFast.packedGroup 6 0x427ab25c331294959261dc84baac8f13a425b564581d604eab21c289044d59060de813ca7db139c9f684b4ac7f04bc0b6563d8c0e1642b1dc2f50d1e1ab2b1cc5332afa4fa2adbc2f3054a56dc87856378bae4c1633793050c9a192c9ed56358cea1ad471456338cee17cc36656318cca12dc25d833f2949049616482cd03520492b17c6930db613dcb16c40b078158ae3348663092d58a629d8592ac4f178c3f45625a7ce180c2e256238c06171ab10c7db105955e62628790a60719b42689302a837179ca0d53aba75616d2878c2f32af1129e87884a6802b1aec00a561f8ace4042378c6810de21f9ab0ed11304493ffe069852483f3092412281f90b891c4e7ff87130ff5382e0a481471c15586e29a85c6ac33180431f56178c02171ab0ac2130add1e163cf8784858f3e2c1638ff8889b03842268482842f085c2b556138b820f0ab08c17722c903a607480e108d1583e15182c8a08b0e4c822560d8ed20c0221fc4c7087d582e0a281431a5558262678e289a6f34dc2b38d52a61b4c3435056078f3e4362a35d3a30ac1506e14a85db28d539dea0d8e76a84f1634a9f4f358ba23cd24f3d42713cd4ece2e093b2a6c317449b050878992421a56fc6b515bd56be35a95ae93ef03ac4fb42f78d1e0bda96cc02325b144ce02791329a771a2c69d5605807243faa18c66f2861580e28892a921f14a263389288ac03130c3fb55ff89de1482afec5950b2614f41c355fb8d121b6c1459212abf31a4430d86dc8e9f1d3c35055f78c7616b2afad36d0c0e1d942ce91bb0c7d57ce9cc8764a9471334a5155f1808a0d9aaf7c689250d57b61e68f2aa29b036c8a655eb8366465a963c6db0dbe0a2c963523f8c1648fa879c4c5088a040c23490f30b314b8e13f92e2abd313a429050a1a14218f2af3d5e7192a176460955e78b9e174c60b55e59caa355c0a28e98abc713643f355e1815a02bc31155df8b8e3d242cd55dd80fa020c1f555db80fe020c25d50e3a1c635e2aecd29f23c60f92aebc1331c1d575609984992aea125aae9c13305d95746aa2954e85a70b4c33555cf82560bb292ac12f24aa19a493b55cd8cc2198c07e55cb8a6e0d6c2ad55c98ac6157429b8366a8431304a1055c7960617cc5824d0d8292050c68655c58cce197c175458b8b1619aaae1c52d16d15706a9581649edf1a642cb4f6b9eba3dac7b74c1b989e306c63355bf9f0208b46a74e818a723a02adec213162d52de34d94b698af213c62b538b9eda4e2c6bc55bba77e1902adcc4db104156de0f48c22ab6b0a9495f55b385b219aa706c6052b4e190212ec23f04b9343e27292a69a0b38346928d0f1a090e6e032839aab630dec63055af8d761adc5784adf8d721aec56f537586b64dd2ac5c5ff0b8d55ee2f085d51631411e34b937ca01708ecabd4fc39f863eea803d04720493d067f890070d96402a6ebd1251f52375c12c8f3e9bb7020cac54dcb9b963eac6f082531e95372e6e5824d04b2376a6e5cdcb049e3d027b5c6cb1ed556b62638518a097025c0518296a08f411c365904aa9431984a5055ab8b2a546c85f55a984f209229b2c45726c946068c084b8ab2b02c4aca55a784f209fc2e355a58a6a4fa42ff92dd0b8d568e949925aab4309e4122559f84262d12acec2fb1ff1531e04d94c6ab373d546f682591fa106de0db8138ab33011c2ad4e198b3a3862acbd555236947169df91c4ab2b027c14b559383d6092aac8c1b701e604daac7c4370c815446625951118b5563619e8460ab170cc4012558989aa1c3aac3c3c70a6e0cc42b04e81801e008c9fa48e79d0238dc4738d06ab0b03840924e81ab0a34440a48e80ab0b050c0a28d28ab070cf41e0558185da0ba40de8138aaff19942b0557daad6530eaa794c299e333c46ab550581365412abdc5e30b8d12863b487f909420c0aabcc12f184649dcabbc2870445522ea4584baa37b4a7ca5284928e570a2c313431781c646f43958316aaeb103c1c455739af23fac1178fa29f873f1c3658fc2aae302c4191538f8cda4e3aab7c397047155b629a925b0b9607acaa6556b854a4d92ab4c3bf24b5207640e82e6aacf28d426c8a36a9f7529425d542ba9f650ac61453158cea4c548a9496392c6396aab2c6992a8a19aaab1d54b0cd555862f08264aabf1f542db555d954608fc5b8472581c61c928f5d1eb02c934c6125954d24b5233e4678d30aab73f647ae824d1f755566176955781ee19aaaaac09d01360c8aaa9cfd11eaa09347d85551993208fc57a554f8d364df2aa6c5cb0c0a0912aa5c2a705520092aa2c2ab2a890f8e02083e2aa9306fc0b653bf813a027c31352e78cda4efa467d2e7119d551e83490370d96419aaa2c2ad0049550e2028436aa833f6c6b1822f1f2554fe1448222aa7b3f1481b82fd1dc954ee550830f1481306e26d8c4a92d7306c4b555399f163d541168d56aa6f28f42f98a3aa93f174ca4f52e7846208ac69b510f9ab23f4c1178f8c9eef1a6c22d82ad0cd5320626a804a8da71b4c9738c7309b23202611c69b221d307633482e892c7258c74d496b983a13846114963828a357a4b0c96112d613844b1496992da135c4b448cf9eee233c6a4553595220c3c5185279826a49e2a99cb4b09b22d5aa98c763105554be54a84e1152503be07780f10cd5541e33a9506aa5b06d4284552b8366)) (q (ReplayFast.packedGroup 6 0x23b2b70c05905be19ac83e80f720e211828b3d1e7071103d607a9556a12b459c84a56df8b024aec1c456dd80aa035405956dba3ce4242961d07d25855b660df8138adaf027c8515159a2b2428ab40c40b2d015b5609682eaa8e30f74a385167802242621c0c56706520ff41c040058252459c002522d8aee48b2b69c0b3247e477c20286409b5336a46b48395208536a61c883931ae52b6635b8ad88da71b3c33a86d29b0b36a46c24e8984623db2735ca39061e2a62731d53b16ed2a5e51b830f152d36667318253049a3662731cd95049e3a226c7c1350d36125a56cc6b90d762b626c4cd891cc536366c68e6b07a2363a6c6c3d3079a3632b68c5ab0c795b3e20894270b1a008c1c756cd80220e22b65c0e122655b2627991dead8f011c1b656298bfe58a2b62cf571f1a08b46ac56c383a2147a6e9cde319fb374c67e56c19ca234241178e44ac7b0aec064555f84460bc2411c0d7104512062258480a9ab569ca39c6050c7d2dfea398b7f09a2270aa39c4cb099226ea3d1c4670f461f3c0534d6b872a0e446b5533da5260d92898c00f00460daa855c2bd08e9389626784d117b537667048dd89c3f174ca394e01874a02247004e098a66181c3488e250b213766299860726da1a4489885909b4f113ca1b48f385e6499a44ac6bb0d6e2252471c07f010612e403e90ab07d1234e33286612c7922c622288a3820611a2446c867117a22c4451888d10e308fc041807d010201fc0448dd91b4e0e940bb8894805300a470f486b91a623cc43884c3097e21aa469d31d1c12133c26884cb11a64ca44714e0990da1334263886b90d64ca443948f389961314704932911e5235e1ae95dc91ab4cf446b84bf11a94cf626184c911e54bd608c926aa303188436d44a5874a174ca6a84a4a2631a4429985930142025c3b2943d27d218fc89891ff00da076c0b64ed1814a0284041807f230138f6129824f1c793896052801d0c0e209c1c34e1382ee3b426dbc08301024bd26dac6630cce16426c5c25d047e557c3a943db81120f6a6bfcd7f1c2534be6da8eb1031e389267cc3f7267905d60b981750e0933de0c78db6906b20d46c54cf599ee34bc67a824d19f134be12782531a5d350617c86b29a5b028c050831c99ef33dc69682591a81583e348853b2c1d5afe05180a106455af694f91e307d14e8e1ae93a324c95aee35b85d309a21e42a29c69128a55ae633c9434ad6f008422e96b58976382c25a56b3936a26e499589b0ad632c9426589a6ad5f27c42638a12ad5b132c26389e8ad5728242658c68a893512426584c516815aa61d884e709695a9e0408083235d5a9627b9146ad474bec0ef85c6ad43132c3c8512189aa49623eec6f70fb91dee890854a8ef31dec3bc569f8a5248ca9c3c529270d5a760e884f10a3d538e2e894e2ad3713f48ef496f886625ba7bfcf7f0c7925be0e9852492d325844b4896ead331a641785697847e0c1ab4ac5af2a355a4e29d85c6a9b71a14a6d410d8b46500c086863ead23590c679863ead1f14ecb46c60f0b8d5a2e0e08502ad1354a4a8c568788364a5ab42c2031d4d5a0e18d8138ad030cf425683c8acff0ba417681bd2ab24d9c09c566588a211d4940c4bb0c3a12d2925d28124950b6e335859b22260b6ab07c60f0b21469600791a485b70a1c16d8220abeb00f404955f38b4257ca917c203245e3a9aae8c3971fbd537e1ae8472a5c7574401250e78c0e1674afa863c9eff104c9714f3ba9be154273ac69309fe1b7a408c30f0cf6349c40891529b5f1a4430785929a4f084cb07473b96ca08fc54d40c9819236bc69a40c9819208bc1168f4c81933cec1188f7e818b030406280c91a4d073e2289648821b501c8dd8d42821319e426b90dc8173118c0c8850d005e04340e280ff0d92143439d80b9005e0644084926b0a4a4a1428f9665080a142c0df81c11ce90426070819f0211043605c81a1021a073a39dc1910172439c0ce873aacfb00fc94a50c789821114295834f014e0e948635675a4d60114239558b861e0a8c180532788964c9a82fc53b2b1536a682f96751b5159ee2f6867d21bd59e621683e4acef17fc90b505f832236a26d2c1910316369260ec6611839413e5b58a9b061e28ea7cec1e905c24b2a75dc29b0c42104c36f4e31850a091a713c4030719388e7ab8fd304563e3270ac51d01b6147a6dfc671099e1e426ddcf9d209e159c82f4dad9b5a063c0c58dbe9b5b36b40c88eba9b1738546c54d819b76360270fcd911c46063471b4e1d9c3a06347184e159c66063470f4dbb9c2a06347134da99b76062c6d45675831e3ada6e9c22f1ba559ce6ab81471d3159c6113822305ae444ab37c01d06d11cf69798244821b1cf4388810cacdb102c893566ba4d606fc23a8455027159a619a8368accf4bcc87256658a3e060c23a5663834239d2b30c09b015e10e2b2fc0f7027d51c62009470acbb0e7c25a565b830259560069654acb30a8c1814e0b83760602686c1bf0279340e7058d0d1a05595e4aa8be70242295ab2ac02106d1594e88c8524aca3035c0385097837e425ab27c5330b3e15720f8c1f105020882034c0eb00d204da8e5cd210072027489541b7ac3a089c07b80ad026d03ce07981b6881304f409d809b23950cde2048337071d593649f81c9135145b65ac894f039226e284fc27f22da) (q (ReplayFast.packedGroup 6 0x5d9632d8302aec7131ca4a8e28ae9f14a4b5793bb014d580e26d9602a83b040c71b4d278f22107c3e0931b283a1442372c5290a621b92388c6851a4d11362ef81ef19fd10fe26d830f101508de2ef8e28839b13e48ef4107ae9e4362063c213046d00ce2218679098e1a8421f8807100a203c3cf87a70f8a4abc86c8483089a1444019819f0286041c06387110399075e0da81d68f5b131c3d65761843a07eabafc65905915856343837b2c295d76338924eaeb70d2cba7934aa367597c8d98474aeb313140bb94b28eef1ddc35048938ce2224ababc10326195d56951947124895d4e2ed87f6aea3101c0be574fa776152aba6c5290ad15d2e1098f9a9947328c828574988a250048d1548d8bb65232ba3ce1508721472ba2c5252232059aba1c36506d601041f44fb79f6e37c41278fd499235d0c64885f319295d0e2f385ed191d5d066498c9b0bca32628fbc40723ed5cfe29685f30ad55cf605984f90eb347f425c4265811213443ac8264ae77183c90b56838d2a0ba4b4182ecae7319bc3388b8cae6f1784b5050d587724a0422f811d008a00f49ab4f7f8bae179c86a93609b33172c2e282850c49365e7bf8642810b02146cc8d96892b12bc24a54378a6650dab9ac49901d65462b99c5a30ab95bce17582ed050e5bcab98c28704514a7615e91948f6b198494e45b5874a1ed42da557d854a55f2b97d1132a7d1fe635d82a30ff15cb627b972b88ae49628c7c5270c9a463c2e35729a7fa18f2a25c4c928955c9e22883b9250211e2a8fc5d12a3d5c962bd9642ae471a4427997218c321b6ab8fce4f1a0e08bc7214e9f8302061c0dd84b49d0f366c74f4085810a366474382591d1d5c768f38386ae37003c00f811cae330a1c8df51ef813a47bab8bc01f00465264928836aae2b01148d85713819a0242b88c0412361450e8a19360ad3b1aec3c856398d221b7a8cbd1970dbd3bce13782731de54b460de92d0aa9f0c3c585551b88020f0267cc07b19f14b160d992c503b553d604b80a103b5520e11f9482a9a31fdc329854aa6fb0d3ca6847dd9a4e1f74a6d53178b6e4c5c18053738ab6472429b93c8a5e30a94ada94f4a4bf479c1c551b788be1174847515fa2da45360ec8f0e9f4b18047a1c6930db93bd660d8c849dcf008c122824b050a0a7268fc6910d1216aa63dc3b9238d31c66a48fcf072e3f2a00bcc71002e348c1168ef4802f08c400b4c719dd2347c1178ee698df007c006820898d31aec7144c658a0207043b24c479f4a3dc41168d7c988b180436e46058c0a46da053c34f014d3096332820706c61582599c35f08f12b5e329908494ef0a94179811505851e2615282f324bd19465a087890ca219e44138b3294eb193c32584cf249d1e26328867518d219d43c48c6f140319344b6c2030bbe539247fcacb043e23f615282f324be5a7419148f7808600e40b547898cea23fc33b8c750cf629dc33c8c4d11fa19cc29987890416087c15288f7025e0bcc92f896d070616042ae820726f925b624d84f1064523de4b688ff11fa2ebc0328a0118f60a54353915f046d1e2633a867b14ee19dc63a85330cf23134339859b2a360dc41c18baf11ee29d41a18acb12da01943c486a695970a941798c2294eb19d433b8c750b3a1a7c68b48f78cea23fc33d8a7711fa0a9484786750cee31d4299867b14ee19e4aa78c4c8ca3194447b4a299ffa3ed417e8ed494030a94b1c48f78cea2d32448c2bd24d51dae0328d588ca3319432886070ed622445a048f587da0fa419883c89123186430d86790cf6224447b88f5188e29d427791d1063638540594893899e3d0a448c61b0cf2280444891d11595224633c8acb0db2147433d8a291122224c18d914d261d28062f185cf0c9a1a9c40387e126e51946632867718c631c433b8679188a2b5c8e8830905ba3094328866d14024c02970c4cf13813d0e081924e98cb19dc3078b449403133c500476b8ed631926f1c08308164b826eec4d725e137367a18de31b9a09346ee570f8d320baaa6cc1bb29b1075e0eb8508ae1b198433482eaae1754fc2e356f9815a088a993cd771af61b2c6af4ca39b520e5c6b6419b9942328c0cd43d58986174c1d283d5264d59a692d96690b8925beb64896f0165016602c96f8ace759cc787537daa964df48475709889e537a9fbc5e127ed5c1e2f0808909a24fe2a41c5cf29055c162f1961aae0716bcad55315861e0a8c0909314ae0308fcac5525d8fe60c3c0b8925d0e1d5abe221834f099a119a1cec231073954760e08508a5cb0ee42e5512fad5e133c2658c329f5b0f946c5c81907d51cb6338951c8e07199c32f82e88e03176c2f2852d1b150e9e1f981ad0e0505f614592e4811724bc4a7830f126100061f980bd079e128c0be872d225e1e3c38083a70002022a7a1cf431f5a094c7a64f4384b2093c7a1529587be4a5400893e4adff0a6c312840d0b955bf61d99216adf7027411056f983d24b0ab7bc2b125855bd613c8296ade7444c11152bba1464aecb6656f1881a09fcb6e437d87e20e441be56efa53e478c19d85c4addb14d42b05105850a4412b75c0f901f65b9ab74c4b707915b9e2c3858f0cd5162e2c2858aadcb1b6c32f85c4a88f0aaca239454ab670ab407b95b2adc7060c16d50c98b02088a093d0c9024d0dfe23f837e871f10441c748ed83d2) (ReplayFast.packedGroup 6 0x5d042b28141058a02d403692790efa0b7c018832907220df4093877f0f021c643dd812302c237b2091c56502820b141048d910b3e50f407087fb0246371c0d4862d0bfa1c3c5e7432980621df46fc403183d200e4b7d914924f2428c05a809d25de1594133826b00ea00c41f88141058a3c7c0cf913301c239940b09004806300c42a3917885bf3fb47828de11fbe067c03a83910e0d09ae01c90a3013a4bbc0f496fb2e8201b413582df06fe3a4a018c3d300620e44194837d0ef20d521bfc0392146027497781e92df65d0413582df0072428c04e92ef01ae3abc755862d03d208242ac943d1d460e4458342df8072428c04e92ef0aea07a4b7d86992292035c04f809b012e01b493c805d00aa3e748e582df025e08247438559287a5f547e8901f0a465db43168b0716aa0e44974426b80da3f843be8f491bfa093c7df426784d63d24036837f04cd09ae01c81e92146027497791492df601b408f97d904d607a4872426b84ce09c41358faa84cf3fb41338fc686ff01b413b827104d63a3c7ce8fa8824f06ac23f812706fd3c660cf81a91e3144f603b913ca07f12b420595829bff40fc1e98dfeafc3288c50384e113f10fe60bb83f88bfb0fd4135862d0bf95f7e3378671186d29c633c8a70afbb0c3c54f470786521c1a971d4b725c55f6e81a847f20511c1e02983fd0e0d5f6634c9168afaf55dcadad53f18b145a615291689d53112c5914e878cd6367622f845d00490cf619e95b49b37366c7438d9d07a63aa2beac6dd0a1527464e789df13a2216c3515741906645e27e0c07900f63f02120c02f031e09028e5c15d05aa472a8fcd1f901625d02b9ad1950d1a43bc8f0926b089e4bd417a85052e695f4e29281b50a395f4623890b6adbf1b7c28f96750a39598e05783c09d7310cc3204af58d6a1aec57a4e7f86f620d26d9c47f1b6539ce73981a3033e06a475c4e739ce606740d28e7e9ce7598c7394bfd9e9242f41744a11942227742658bfcac271034b0952bbadbe160401192bb013a088a6e0c0811b812f6e5c18bdb0696300abe7c09b015e10f25d1c4d909ae2e8abccd79921695beeb7d90a2af9b190436d80d72a855f2e26884cd13795f265c084d11389587e2d2901c9f1b408cb0f8f8ca7e34fc426784cd13bd38f671e8d9085a7551416946ef833a1bbaba0c0dd087932466489740af8f10b432183e9019e5f129f5c4cd069e4fac05357c587d2042c1f257c38bbe178460457c18bbe175464445b5889605dc2da47858c6e586a1ccd0d90f0a0e62bdfc52926bd5ef634a84e90dbd5eee1dc9216af735c742cd57b7a9be199493250fb8896135c87d57b58b5a48c26cfc5d71b3d5ece0e490f2893b19bc2eb969c8313061c0c2818901f60084057838909395ec60ad81d8af5f19bca7147e58ed21ec4181865b0fc95eb60dd8184a49f111435d924eaf571a4c19783a907115ea651c85dd145d5e9e1979574af0706cc73a527981a644ea07cc18701f6008434d80f9030a062405781bb24f206e4bc18388acdf002cb37530f8d2613bc36f95eb261d363e2788d8ea7b30c8c13e93d88643100c19057a58bce173c98d57a38cce1994bd0c13301f95e7e11d905eaf3b264c2628a94af3726dc2628b4aaf3355d470757978a3e056c0d8978e8c27184c90b5795899e05dc22284a7894e5962bc9d70d050e23e2bc8d79113254b069609198af2326e4187897eaf1f38540ea851eaf1b15cc28252ff8612135497f5751aea249aa9a9c4cb2d39284626484d114212b3e34684571a1e13945674e839b7e1f04338834708324a2428c819126a538e671c960b1d0543ae90690eb0301125622b8494ad635ac426784c713595e2e01a93792f1359441f65787965217cc59557858ac25bb4b185783adce0bc2bc0c42d0c854dbe9b78b52892b125425a577f89ca48f246ec45709ee23743498aceaefb5b9c176577b89ee237434997798dbe5dde0dc9196aeeb5954b5a5767aece2d4a24ac457092a4a9abb9cc1f09695dc60dc920cade3343c27296f0aedf14d42ae9293254139ae7358b62aea3343c272889aad4b1804b5243a989fa0ea230ec61d2de3480429140f981f2061ab5bc30f0fcd29c633d867514e15a6ea8386871515313633c8675189931f660d8c7cacf7044408b8024aceb036cba848b1898222c2b02c67d2e7d0dfe1fd837ea82f19fca0b4dd98b3a3762704c59d1c110ed61da96b684bb175412e55858bae59ea8e9c1b523a54e4e33293929087210c3b251f781ba47da968c2e125a1456606a9158aab3020cb7851f581ba47d28b9c07d22e536be29d8dae80d3055403454d984fa54aa62bc69f18ad532e349969aa987113cb3a52d9803a4b62250c6bb0941528615294c2a93f0154b0246a38ce21a8a999c671266538be35c8e2ea8ab0ab4aac542f8ba2532a9ccc4c7285d22162ee8884a663174499840ab8d164cea027c04f01550c5e0d28316a7271174a5050838d6e420a421c8432731315e33a8c568fc717443f152cd8982527a87fc2ab28a92ebe5cb8baf09b62e926d9d3932b0910462e285cb082236ca472c44f11c940ee25894d8a01b010c87f4da983724b3247cc66111f1328e6d48ca3207538b6716900caedb355c8c99016aed70a1c11341078a52041abb4d36d2e321d92bb3c949039226ca925c4c9069e492a9b1d3632221))))) (q (q (q (ReplayFast.packedGroup 6 0x48e42a54981a2022602552c1772eb252bcb2c4951938a2ec4bd995ef12a12936020918494972be457e8b09149629342608eb5154a2f242e8938e954b5ce45258b91149b13045de8bbb1d6a173c9c78bbe94975ce45528a4b17562eb49708ba494972a942ef9739154a2aac5258a4d239a2f143078ab0974b3ad49e14b919d6a2e42526ca4d16112ac634a84451d6a1b6c26a9759139529362609324949713042228eb5149a1e444038a4b20e62c22525ca4b2e76183c1cf918d1c91293626084451d6a14a452682a30d0a422a526ceb5208a2932555ceb515562ac45598b9189824f0a552cba7155a2ef45528bb90bb63ad49e79158954b2e9c5de8bbf09823ad433b85db1c510b6e16d8af68dd71bac14181f920de599a16dcaf905b6408cb9c8b01154a2e448e58ba897230d3c2ee84cd218e414c8778bc0954b1a243008c45280e0704375828322020c72375d1c71de2585a16dd0232e722e445bc8b7d088a2e045528eb50dd64db426a82db170a174491a42db8eca181c348853b05b659da375cb8709822e045c186770dd62e142e890648dd73ad45c38b81088a2e0c3758a45119218042d59619257618f2375c6770a520a8c3754b91a0465ce475a8b91174e2e245d694fd0bba13343fb87a12d5e2e5c5d294e317512e96a7e8eb50c02209cbb18ba497234a64b9c84c316021774986924b17220e94295823f24dd4c3658085dd09864a6481197391d6a4c345c986c70ede4c945c7936d2cee1d9482f84d5073e0c2411d8e490cb60c02992ceb5289e1fda16dd09d20de0b6a986d24b16014ba600486010c7a586498996e50b8a46ec32f8c44a577002434a8c5923761b6a94ccaad15562a9c925c34f0bba508291ad7591375431e1a783a5218e531419351cd9d6a13049c751cb869e1334a71518d89aa4daa8acc72d09aa3aba899c01f29a54236b07909d2e7541be3309583207e4732829ceb52d3d1bae37588052219408e57b8af916020d3c266902320a5419675a8e28a0a73ad410190c0a0a3185c12250458cee38a2389c34f0e25408e2ec85dd1779407e0499351007a11e27e3c09326a200fcb764fbfa4da12d27d5c3b9246a12e27cec5ad0ab93d462d692929e5f2e4ca808bbe9e5b13a4332865f096a16f47834f278d123c62792c00923193c6600484e91b725b7c7834f1783a657a2783c4e90db53be61de973c9de31504b164ebd84765c1275ac6bb15193abe307936a9d4713a428f4ea18f1e0eb2747c4f7092d394e26294b29c9b2bfc2748b0a9c931ae48464e3586ae11ca719c0dd22e1359e075813881eb03d409c4d399a72159c6b34dff8c9619549864dfd88865d726e9c4d72eb10856109821486171b2c164420f8546083c18582c89b8f11144494dc3857e239a6dac23f0fc524161a5852926964eec4824da3a74e1aaa695cef11a5608b477c4d7f9e0e06446e9449985e219a424c4d758cd211e26b8c5a7019135ae35c96009a5f0fc486e4c538bba492a476cd7111cb133c86c48a98a523ad2163c2c71d31211e7a885671eb11fee2e9938e8f771314b4e4781906e199492c46e58a5e1b923bfc2311a791de6bed8e9a8e33046494247138cde4eb2383c62d180917f62fe8d75208a414a2cbc6670cc619a42cb8c531b6918b62e285cb050a1cf22fec8471ad635ba2e6c35d2749163e85f925a8b0b034c904847a87fb1764750437f86aa08921bec0ef08e240321aac53903d21572194c31b1ce90c9e9b092991e69049e0938d7e84d709ac0c7818d1c6909ae6c8818b1b8507ce03f9324824f34bc0c8818b1b4504466f781911e25015695d803100760cbc02a90a3219e027c0b0838904d60e1a02ac03b065e4aec0188055024e04448378f452aea0e2494f919d014a02c40578229003e07cc0fa971711ca173422793d7064e28a48108ffd204622a43658af082234de4093915900764aec01880552dae0cbc133858f070e113c13581112226009404082df80fa3732135d26b04cf39f41b541278076428c197803b00aa025c04f954507120e1c10e858725c500c602a803903d2428cb7d8097013a027c97780312576161c133832f2a8a4b8c1c3403183d200e4b7d90a3013a4bbc018857b0b0a049c01c90a300aa025c15286991d0e4524bec866b20e2035c04f877d2aaa583c13388f523c9099e01c81228353412482b839120c5067e4d1817715f9049e02a803903d2428c01880972df602749778585054a4b8c34c8e870af65b84091c55b041100c68a4803102460584807412380621df46fe8123006209ac133803921460274977914903d25becba085750d32050416280b524f201d40938e331e4e03841fa9133034606a40d58ebd1e2e5b8c7924127824600c413580390efa07a4b7d914900da428c04e92ef2e8223b41338141058a02d40938e4d049e3d247244127833e01d4070871322660fd46ff4123806200e485180d720a100c601c81e92df6452417980392146027497781e92df65d043be80d711da00c46f5803921460274977914903d25becba09279016a035c16286990aea099c476826b0062048c0a08075024e38d479780e107fa44cc0d181ab1e323afcb718f2c824f01d48a4814103d200e4b7d82c52146035c05a812707fa4192093c19f22660384729412380ba0584bb6403184d6099c01c90a3013a4bbc8a481e92df6) (ReplayFast.packedGroup 6 0x220410183431dd20afc23d44a78cde2a3444f82dd1136489c57d8afd09aa112c34384c502ee129c3d983090a56350c3078b04a14f2c1c58085d70cde268c0308eb51612429c57f84cb27854b5e22790baa14f0b7444d8afb214e201c35252c38fa611d295dd1770db54ad62628e2891371144942964709d2226a5bec4c509a22df24ddc4c313754a6634884e30cd549be08c88f2a4a3178c783524b88a2591a923c479288a2722801c60f2005490e0e094750639429e75a89a32af22bf2809d6610a41400e14e83872c1d400603582c29bd70a543bb4de9813a429a6f3c57b0ae259fa1b9c6e103660dca27ec6910c1e1b8a1e9c09f015e07521e8c4fd01650f3e78f95ed1e510f361e883d3079e0f346f343d3a0020f4c6f443d19bd6404c1e89002a47f13d436f52398d2613f4b905235863257e2913c68922ee501a084c4bf0211486684490bd0dc5473607a82f0a397199433497b8a37702bc31051b7819e02421beccff138d0026004837ca31b002499a4dc1801237020f9c00903e53a1e0048e869b3b00246ce517780125b7a8bac00925c54036004900ca2b30024b3d42d380120b4a208c009082144e600496749b5300246d44d978012365a888c009236d378e0048de2a1cf0024b8b44e38012138a85dc00929ed42e60049562a11f0024978496f801225ba302c0090c0941fe0049138a0eb0024961507180125bda0bec00902f9419600496d2a0a70024ab250458012491a811c00921cd0436004810c9e5b002491f4ddb8012376a77cc00929413bc6004957c9c630024aa54c7b801241fa5edc0092a892f0600492508a2f002428b4bb9801245d25d9c00925b12e860049218973f00249134b8d801242e25c1c00923752dee0049176955f002485d48cb8012423a059c0090165009600480248fa700248384747801241d2374c7e10fad0b6e2a094bc847b13a492c406195f20b6c46e8b01151a018416d823d0d1207344658f27171e1d1c1da83870fa61ba457d47d38c0e16843b28aaf0b2a0b3c44146e98886177c5828b030a564cc41a1823f040633fc3e487d30faa1d742dd8263073e1ba23a3d73905b6018411e8b0111963c9c5c790ef0e8e2dec5cf834f29c51d1e3a384432e723ad43fb93090f8e0d3c67f8bda948b13a4b2395210971232e0048b0100c20b6c11e931302961e8caf985df171e5ce475a87f70f8e1e8467f8b8c847b2be416d88dd05b6018411e88cb148a2c245c78afb1d6a177ca7c4a4585b6018411e88cb171e3ad45df8b9b0cf21e8c5dd89818baa38a23d1c601077231ec41b81f90cbe1cb61418c44847b08f457c471fa17e166a138d60d100d08f60308a8d05b65ce44c0871f148a08f413884f726da3ad4b9c87470fee202439697391e5e538c5e5472da21a2e0c3968bb284e31d1c4c08270847b5ce416d8a8d00c229144c093130f465a943008eb50bbe08f43fb47a3801202c404f80af1df108f63d0823d170e5abc5d0423d8f422024839910d047a1a543d18ab1171b2e0cb578b9c949318043a886db0cc2197c34a84b7256a585a522c981177e2e0452288dd1735291633c85e118d11c7e4c08061151a0b6cb9c84e902964db446e8c0504e21c7a3a3c5dd0ba22e1238fcc0509d23ad4be48bbb177214b411f914524de178c1cf8353a4863c1a1a2c34f020d09c675a8bc0847b2914b578a48829718042748f071e5a1d4433086952c2e4ad4b23406195f22c1c5c690ad1c622e3c5468b8d2e723ad458089a315fe175c24e86c70ffa1c7c3a387c10fda1ce43ae87cf05f224e40819111039222041018295291a08e40a58015032a0fcc1a283530c6209c411e8061009d394e294868325ad38c65c68f2705b5314e168964096f32604be58b7897831fdc3d08af72d5e2bea5c6cb8d1611152633c84431c521a84403879f0ff2152486c4b8d971a2c1a5c7c4c7099e270a5c6caf916023ad4a8584cf13452ab62748f192e8e19849f64981899e13344dd49518d2a3c62465c4e924791e8e152971c8e5b13341a78c530c9a193c3d1444d898e38a216dc72d13025ce416d8b89171a00244de84c5119657cc5c78eb508990b6e16d89e70e5a2604b9c8aad22022abc57e8eb5088a25445818a2d13461d0629482a30d0a084c3d994c50e812abe00495f31a5a1d92556c0091d6a223c55695f3089a2aba16dca8d05b61cb44c0973916022bf48808009088a4ca4af98bc109aa2c0c516938713452f0634492132bd650325ded04b0c7d2ec60f596169757198c33382a7188a4394b0b4aa78a5a4cba396c9812e723ad43968b89154e2e345c985df137a13145d29325171d2e9626287ff0ece05dc9b6876509aa0c24bb28e528e5b26045468ba513ce2bf4b9c872d16012e9e40384d5174d1cb62ef872c9753091c71882830db91cb65848eb5134605dc39687f709aa20245d3d36d221a2c0a5d2c981174a0b6a5c8d7c5172202325d2caab019b10b491e8525075e03348c297c5172300443a24aab885a180414e88270c7a190455584f3070e16ac68f8ab18a76577a555c6010a421d4436d869525b52a9626092e0949708ec2e3498195f2292c16d9739151a2bf45808b071302175c26084451d6a1ffc3b38aa5134526062eb84c1088a3ad43fe87ff0f9e1ebc3b3898102ee5d6491084d5073e501c90985e306124c6c18184150cb2)) (q (ReplayFast.packedGroup 6 0x17542ef8a7eae2f2a44b808b2aa9572a3cb808b189317177c2ea8b5c8e8f52ac3a34983930613244c55711a8b6283ab56c00d2d69293eb568a4f09a22612b56c4cf099a260a616cb1509a226ba5c7d6ad171e30b23ecc2a30fb129b633c867b14d95bde04496f698c7130c2648c62ada710b41ae978107da45042b14bf38cbe5b4a5ddc45511952e162ea85e1170928162ef85d5177527765f989dd098628125f9c4d1098a2fcab85c4e92ee21b7ab06d60d10515c165ae823f153127fe4ff84c313ad5bee5ae970115312fb62628becadef040c6c84bc98bb617545e456e3899e13344ee56e18caa119a8aac4cf098e2852210c63f22aa10823a0c2a30e81108631e84210b2950562679414adbf165c1c18e30adaf17544ed56d5ac521a5491f896eada7199427497731e0d5abe1ac855aad3f0c6cb6a569dac3646bc30a83c081df03bc08e567f843a0ba2b3dc533270a0cbca345675889e14ccab5565d8d2a226cb2e86dcacc31aec35b8a9cacbb0a24178565b88b655e2b14c3190c1a3162af5c35b2bd5583e1ae855aac0f178458d51598fa64562b00c4d52cb957f6b29816eaa8b14dcaa255838cbe199c33296f301d604e405681bd2b0557e616c813101e957ce099954a88770274058843aabdb0bcc87a88caabd714cc1b193acabc70f4c2905159a2b211d2aefc4c509a22fba6c7c44f1b1d572615d95c8abab14d47bb4ee38bc22c32702ce051dc6063479855cfa5f65c2a301c603224d560e29c82230e0555f634c8609043e164aabcc69b2ba9441ea639106aacb081c53b54f78cce53daab1cd571caa052478753ffaa7e4ffaaa7d14926f2158aa7bc65f29ed552e46585371de12f062b183591781551629c918eaa4305ac93c8168a9ef0bb4a7b82ea8b9b572c1ae85cd0ab614e48ac55018a6e5e62a7ec431085202caa7bc3552aed076e04f80af03b5538e2998ef0a47f1a5418d923ea9a7110ca1449d9899a27629efd409085a4f7cbe354c98bbe1fdaa62c02300220822a59c4d117b13aee35d8ebaa95f187c2059444a94307e42e4547582d205b401b9098a89f49fcb2d861ea88b114494041c3826a070a4f2c4c313c94fb604d94c8a79f0af417653c588e219aa9e1c5ff0c794eee228866a9c3f05dc70f53ad8fa6414a9d3d60710514e96174815d05e14e1e06a8642a66f417c7a49628a66b31bc230533188ba117c1e1920109712ece0088bb2a31f046c8c7532fa65e11d4239835722b14cbe22987d322b20d7c23d49978a1206ec25d4995932a13844cb532587ca5c441f4531b8cca121c2c8530d8b1a126a979d6bb1ad62792978d1f10a494b8e8768524a5c348f46cb9260a5b7530c1b491e0a5b3040c53a5247a2f23932921c0ed030d489e35d9430a44b074c0be521389de4aea132c5e104c9463e0898024a1eb0ab4ae750a7843a3dba793cd9d211d3ba635a88da9d771adc5714e8581d60bb2726d4552b0137766d78bbf9e925a3a5c7d6ad099e282a5bec9a309a22bda4e0c459217526ee076811c8a932e3c2a489bc8fcb2df44dd89c089b30c3caf184d902ee1f944144b8b833e2c222a4cb8f09962e2a0cfc549177e28b403089c522a6201c4028769151a2e740cf96588a9328b42a48b010cf61a844038eb52d6250c22a4ca2d177e454c4038769151a1fcc58081710cda3ad44d18af902ee133c57e85491a1e2bea5dfc06116152e9e1df85c497332ebc26c84e117312e9609082a3061e2e9487a4b9d861e41dc3b38b9d0fcd2e963b086f10ed22e7626a965902e2187a5c4c177098a2e225cdc1f12b552e5e11d918e97131ffc3b387f2954b2a944de84cf098a2e224e2ca2d2a9e2a320a3ce9b1abe051c78d471f8e3e485a3a0c23f13891a96979824a833702240cd44a7a3ce200a030c6a522022c043528689094e0184af7874108a207345cb977b2e9204f45cd961d160628b4a8b821304063a125cdc6890c0e1684bb495fc8e831a945ce8b01094e2a345d28b9b0e812e9635284a700c2532cb9a4b9d8d4a440458086a5094e01848778a8d1e4e0b743a0c9a315fa2c0c3a08a2c97374db49218764972f13ec90981b90c3d2dfe28191968e8319bc75a874108962bea554c6350a391f6611f87d8938b0e942258177278a12aa352c6a51611270e207971c937f13d4b6146a59602177c03089bf15522bfc2658eb50d4a4bd4a7c8afa8d4b1a9449c49bf938a01843528aa9122e04642538ee9172e4bd44e18b7f137e12fc33c89c108a21e8c9234b9780c2046475a94f924d626fa555c3a51bb91a9658489a30d4a2aac2658afe955719b44d186a5094e3ad45808aff0bbe50c40e48ba7266d1a964d186a509a213140308141094e2aa45df8bad170e052c22884e91796591c922940d073e47bc901837308f2178c193c343064d2aa64d186a5098a018428684a70d922aa45828b01151a2bf411f8e4d26da4914581839f244a4432554c4a702962aac5be46a59612018416e89a31736177c253866f1d6a1e4440386a5221a2aa45ce8ba50d22181c7838b969737018416e8eb5177e2e6c33c8e29094e17842ea8eba9dd3177c4e246eb988a1bac36d4ebb97022aac5dd489b9d761b723d9c52b1609129e25395ef214d129e49c8b071602175c33789a300c23ad485390ad24f6440451685a9094e076457f81c909961ff43e78299052a) (q (ReplayFast.packedGroup 6 0x58e45b8414d93665d9c5a984cb0329031e06386b70baa48bc51c938f12fe505426884c5145e080451a40c387e6030a063c0c7029a19ec350880d0de61f6c40486b70cda24544a585d529ba506c14a975314b2251c4a78631098a1a442f18f07128105360a680c705321a7c17d87fa94c31a4492847fb852a3f420a7c5331b4d0536063867b0d42203c39188070ed21adc4da85d5297a1a7c17d8b0700ca5c1459d8121029a053c0c59429153d1cee14a8fd28beb264cb5d8a8e86eb5ac47144201af6e0d740a8c2c124fd031e34f82fb02a219ec350880d0fb61adc3fd93530402031c49e82178baa5822063c0c70cf61a84403869f05f605443fd880d0fb64d4c10085d50ed21adcb048c2e818f054434f82fb0ff6382406384ef0d26209cb21919701365e0c89480712bfe18d488742018d3e0bec33d86a1101a1f6c0a887fb26a6201c3b4820112625c84151823f129e0c1c0b8817724962502100c69f05f605443fd867b0d4220343ed9353100e1da40ba80c70b3a50f470496d326a229840448dee82eb478416e970926a229840448dec818f054434f82fb0cf61a8440687db0ff64d4c4078723100a1d7c3a588070ed2031c581873b15362cdc03282a302420c1c0a6818b029d031e33d852d042e084ca6d856d0bea014ca8b806506ea0dec063823515260a4c0ff8201049a0a8c0ba8306aa2f2a34a8b9710a6a7268c48a8065164a5bec4d84b258a5a084ca6d96050ada178c4dc837b104e26a23fdc67b0d6e1a7c17d81d90ff63c3c9a997e703922bfc59280650206355c8d48e54a6a719ec35b97e48ff719ec35b87fb2fce19ec350880d0e961adc2ea97db15fe01949a98b13271d4d4ebdb835d03fa50f411a821316a11fee34f82fb122a4d4c22794df0ff55f9e2ea8a58afcb26b4a5589a6afc70d6c7185705a4d646a46ab55458a5a5512b7dc59d2a9e3562aa2c21306f615b29a9c1d90812551478747fb96261adc3fd89a482a319eca7986a1100e1da40a889af15325c14b7d82a306020c1c5b1830902e205dc5a1964709d21e6633086de82a353cc33d86a1100e19b44d7898b169e4d4c54c40c382a251340618798afbf08bc7e457db89964e3ab44d6611c5152ae2ea844ca823198cb444a63931636fc4d74a61a9562c7a52cd34912850f4627f83d09047208c1c98d58948f291c52c8a612822298a5cac0611729558e2ea8790aa1f39c46bc81491e651026ab184092a1d558ea87813d2c8a06c4ab145f78baa5a8210bc52d0bee085aaa2d64d13e927564858c1124ca55149d149d393aa274a90fd21f169d5b8e1c5833908e5540633496e2a63714cca8052138d2e4c6a120c693242502f605e8240ad3719e4b4d57abaf563d1235ec64b0d79439e00d90e6ae17198cb8557d98bae342abe8c42d07d95abe19997d087531a4c1d44dd99bb2408a704ce092045474e06d91d2a9e314dcb5754d18cda5f7a9fbc45329e105d603b8174a28b1adc8a253ab8cde53423eec6850fb90056265801499f3014c67c537d8bba4df253ac4d127ed19163228a749df3173c9d54ad78cca3be235ec6bd15ad439e00790e6894b130c25250f1854a43c2a17c4cd285d4e662e89398910b1334442536faece174490f936eaf974024808839120315f265a98b2b1f422ce2bdcc66123955e66285978eac57474427792c1037a58aabbdd02d1ac60e4c81354afa88a0f0c0579263295d2f5e56c8bd7271d24d649a938eae1719a4b859646aef341f4bb9c04506d9513e057944eaee310e43c1576d8cd641f423895f0a5c310b499492e0aed3177c73554c389a226ca85dc44f24d6530c08990baaecb26e42688b1eaec754d459854bd965a58244da4c318a7a52f24f6cc31099627b2b55d6ab097e131450a4989aec6133c2608988aec7296c2628984aeb319a4a7896e2aeaf26bc2658b4eae8326342628a72ae6b114427497792c8d5c5e4d784c516855c4615182cc88b300841c18458adc70a9c8c78b331c615a5e7728e711e66019c6bc545b964236fc4d44ea9899e26a25fdcb39136623b45954a039d522c824cec4e9258e57a249ac6bb0c96195435b899d158a5d5c49a49db97f6280c26189da97f713142688bf094d7516cb8884d117f5188e33687f71c521f1c32686790cf6152c535443b8876188a96cc66d25b25822a59c5e7282d523e3488e86a8530a8cb4b523b8226451e22988ca9ff7115423a4ff588961384bac4e2580420f0a5f6c28906aa08824ffc9ff09a22fb2617d71716612f763488f1893a3216c4e884d117ab13145ea4a0d97ba131c2678a0c97bb30bc26589ea93ab12fc4ea49d9ae8238944ec49e593ca27b426689da93cb133c2688bdc93a31afc42d89e513a127beb7189ee94f329e4265898c94a7294c268898c9d67474491d882693df2f7c26889ee8c47101c31140019fee3fd47fd8ecf000237926d2c4ff228d3606af2808b1ff133de6c08da519ee3aca73ace751e5a3d0a52aca551c5127a6b9a89e894ab193c33d8677291e2954a148a7c94db19dc53649e9a96627a2ba0ce2513d55cf688c8562aa33008422cc4592a315a26334968894a307040de849a9307260c26584d114a15ce6b9c89f3099a2782b9cc4cf09a22f8a9f7d3ef099e13344d2541592fe133c5184a5da82a29742658984ae6b133c26689d6ae432524b80893094ff) (ReplayFast.packedGroup 6 0x104c2844beb8832305a43ec87d07223542553cfa1088619c434382a3154d2f762078387076a140a5eac66f2a3d2eee26786bb2eb92e466ab8393201d2db633887fd0f9e0d2c2a586572611005620f8014907320e45e64399868e0e625b2d29d24d52c96081852927d52c8e8228bdb26cd29fea0986a094f359e41e4874507a650324fec9cf274512fe6318bef097e2fe24f9d76516fa27cc26889a926aa26c24e9c9d30992130c26889fc93a71b144e997db098a2faa4f9cb1f161e2bdc9aa8b16939f0d749ba93c9007e023404f80d10792438245cc8b917aa273a4f5c9f3098a30aa409d261085a27acbe9881294d348fc34a93292c5225ba3bdc77b162213144d2499b956e13444cd4a67a47e1a542748f070eb210341e18a4500420602531c6951e0d29864d384c51645297e4dc84cf166129767548b20949f1f2c3f09361296a3cd2523d23f2e4648d463d8f17016527ae21683af247926364d7817716850536228814d066212ea4c3d2bf09c6414a4c1c6770cf22cda322c6792871113634a86de81d3191471440c381d2030c51e43c7811a00340c040c3889a030c07494148187260c07480c30c121c6408c937508f60f1c9a88a2f12fe380451a498381d2030c4f58987131a030c074898313d6261c523930f149e296633a941e949f299c2678990948f030c07489eb130e291c4c6ca5f099e2632523c0c301d2260c4f58987148e29c4a0f4a479312293c2748f1917ba48f43399435033e0d2c52349878e324bd408c847b06865d04b5c8a69098a261a507c825011a10bc2924a0385121b724f6ca2f09a225fa4c1c9ed089a260c07480c30c1229724f6c0e9089a48bc53c49eb81d21adc53f938e930703a44c1844d8d6e0dd62ea938e82eb35d416140e9818627ac1ba860901d205d459584cf13650dd607481750186279438c89da81d3280c0ba867b0cda1a8440480e916da5984ba940e98cf61a8440687db100e030c4f5860902ea03a44c0842d16722fec54e8b0506860dd4be8943d22822d9432085e32c2903a64f58175018603a45358609081327b426384cf141d03a64f58a0302ea19ec0618141117a2d4c4d99661153a0a8c2048b2b089a1a842ed880716da1da43d880e914b22d1c26c961102ee2dc459c830325fe526a52cc175018622f44f5867b16a659842048b2b089a176c5b686a1100e1da454e911124ba2dc46ec8b65121e294615d830d84263e2a074c67b16561a84402875f041e20343ed88070f3e0a8c45d88bd27d22d9440882130e222dc41668309061a03a41ba847d0d263d0c73a86df0bc602d426a856f1a5e44d21bacb2b0cf619b459c8bfb08860d0c1ba87f8881304642044a038cf655ecb4449eb82ea2d744c5867b018627ac59589b3099e5a224f5c11908f60d0c10192d493c71a8440388090f964eaa4dec4570d263a3a1bac5270ac105d60ba86b701864bd42ea83750d6e19ec71486a1100e1da44de84cf10ce264c1209701137126f64538241185d0dd633d83748843133c2104981a4c210b4bbf923d03a62e441d748d58a5a17cca6d48b98ba64bca451c6932d9254248e884ef233258ac8b38a508ef7134426189aa8e47407480b863b1fa1182608c92688beb1b144e843f38a66523a165c2072319085e98e88d4832b278c4f5837b137905d633d82cb07e605d410b86b70d42201c40687db0baa06542fa8dbf0baa1adc5968e2928360a542628b310eee298459145f58baa1adc4d389b528360a544dc874f0d2210544ce8e29084313044d54195832a175435b8dbf0841085e06187190232175423d835d0cda1a8440388090bea085c3dd96bb1621108659694dd1651085e4d28d6b135505d633d877b05960fcc35088070ed2085ca1e93e91c1216742108343040a1824110967b0cc230bc0ba879f00b61da447289b9132649744d542178cf61a8440687db100e1adc45182170baa516a10bc67b0d4220343ed86b7042e1c8a3bdc3f30596030c38c81190baa11d49ba847b088211541ae888d11964fa435b867b0cda1a847148807101a17d43ed82a311464b9caef458588f61dec2c295fc9147268c59289b087e753cc1f98b270cf61a8440386b714c51feea868a0287e7030c08c847b0e3219ec1a186b7286a5c5c1f9477b88ea05bc0b5845503a204fa2fbc6b70a561dea165c6b70cf60b2c2fb96b113011c8e57c9545165117de06181190bee175435b8e288bef512493e8b1288130d74bdb93f7177611e2165c67b05965ac435b83f2859719ec06181190d6e0b2c1f9c98b1c510b2ea24927f068650d4bab42018d6e17da0cac9b529ba26c20baca932e022cfa0b9d4f111962f020a6c45129f6187a063c8d72f6e537c1ae923b08f5030e0638a3d018e2524063867b0d42203c3e28723100a1d7c403879f0ed220244d99661153a083c0ba8b2b099e040c9a288b108d22ce45a384410186343c0b8925d2cb24ea45b840c39366040c26788bb11721cc4336976716a60534ba9973726c656b40b980c282eb065406389b30cf61a8440387690d3e0bec100817508122ce2100c0c70d3e0becbb3914c832b031c4d9867b0d42201c3cf87cb16ba262c44082030a9a0d0c32b819523c22cac26788a2832b031c5ae82030cf61a8440387cb1316153432b8cff16ca2a7415188050f4e1d7ca8a8b390596120c98a830909aa)))) (q (q (ReplayFast.packedGroup 6 0x3d9e29a81fb1ecd420e8418b6ea6572ddc995866f16c14cae7318a1715ea2da43c8882926562dcaaa4caa30546290aaa2d383097d4ea69f893a8aa47030c5b78a412e022a82a8fc4c11411545e8dc8ef51cc14676363876f060a2a82476d7912ec640cc4768e6299eb4a7c8ce85c48827104c2854085810a051467a5515803e5ad2a86c53b1e92162c2e340b9817224b2981d3032f2153ee871847308061984b8e53618cca19848e5859b081e0f4c2018520a60713145a68a35061e5e7278ed303289d25ee9b0897a92fb31844be81211515384621c94bc9a2b384468a8d089cbf358c78e81491cbd53ce78f8f2b072e34a27a1cf432732410a746ce8d2ee953ae96f8e270c79534ead4863ea8734a7c97980232871523e83a82c2a55b523c4e248d198c62342454c7fd11524ab2969d04f1cc639acbb48d0b150a4b4aa5ed7d303aa14920bfc17f096d03a6074808aa96b030c5bb54a9a7da1d62190c32107194a7694e9024a61346c49848364a9375524477548f9cd6413cbb19769282a40cc294975aa9170d8cbf151eba3d61482a2dc53b0c2643442e55459973a2a3aa27ca2f061e2a3a9eac23f15cd4c261b5865f076d41fe1f683eb2f9e035c83f5035a7aa0faa786c31f20693c2ebc889c5206639fc8274d6192d23582746d4592c96513c7464ecf827e0592692d1e72186533a0d3cd251e1a3c2a000c1a71d2e3b3c07380009f733ee47ad82531be5310e6218dfd18bd0b1eb3982c6a55b5ebc64745918a5215a4956854c8a7b30fc11f8ac6868314f41a08590a513271441c903888cb1ff494493090f9e1192773c541076f3b9c1db4625813a027c31254398a824b9a819d033167d50d606b90e2a06728cc1878a92a0571ad4a544bd98bbe2f625c0c5df0bc22e026b0cd6120560e5481954299eba3e449cdc22b1fb14e669cc939b186d2f662f08bd8a82b5e44267976297f32fe461484c513e129862108a60a827139424a53eb82ee27c29d5c65f25cd4ea661f8c1329a6316a655c6b50d7632ac9d1c9a101122afa9cec5cb050a17129cdc347069630229ccc34906962f82835cf5d04b637d25dad06b17693b6eb768ddb0c5939764b9850119be3b6c72e8df7031e27e451193cd140d4e5ea8388da99a7334c714495b8cde19c44ad539183922d5a074d7911cd6398cbb185df099e040c07444c7898e246a9b1cd852f2103a66ff80e8a6c32a240908c5ea6a740c46af839520513c361c98f0ca62f04dcb394ef59c623b9c77a52ff8cde4f6a979c38926324a7c05894a0a5cf55342e252d59bb65534b3442c7858e24ba6e3c0211b8d40d60459034a53b357c1c99028a06b14044b49034a4bb15ec2e34d9393e22b1c5f08c2914ca02240bb8d92a4a30efca22524b8d721aec56e485590aa216277ac667076e38c256ac6b90d762b5256dc6b90d762b6a61acc351c513aa61228ea88b6b27c46148ac717c216d46104dc7877e5ad263ec50118f92266a9e954711310ede1db85ca99170a8c11f85f3262d31fea4584b698fb25cc80d4c6b943625dc61c8dc718e530d65c78e170811301e2ed85df0bc2301a60dca21188631e4579897b2f66320a50bc5db0bbe322a4b9cc1b1dea31f426b8c6090b3176c2ef897290ab176c2ef8a1718fe2b9461a97b318d5213642a884d10b24e6442e523b872a355a8ccc5590b5545362d6901ca1f70e0c2cb48cd919a352a870c405087116ce82e85b31f8941a64e58b8717265bdc4a94cef81125582093c12719dd38e69cd822d272d35460238d509c23384471c44118a6a104276fc18f1dbd398629d89c09aff35fcb604d8d840a14cc4e0d04713820092047c0e1011d36266c68d891cc13aae29d8da6849b34d46a6824d1a8d17f61f2929f0bf93446010836a82f33aac0bc8d109fc3352c7f283951fc1406629995829f97412483183971af12ed65e78b87083a2ed268ad60b1a292e6e2ff96771736417a165c2050ab20b2a7dec5ff156133de29c8560985f41248718c2f1af1049e093822d19ed3e7e10182649d433a843864f99ac460f027cbc1f12e4a586a7bac04706d120f605192ee907320f441c4b99a54634bc0308b990a02419a7b4c3572622463a1a0c66106813d9eb768ddb235d3d0e8358c171886548c6414f39a0be586c2d5470b9c5a02043858f2502e6568a79ac70b1c593c5e80793911aad3c1e0149067123a247c270892c9d535bfc2e34e8fa17e15e492d4285850a091273ac783171538b62e385c901063c923bfc77f273a34cc1178f4a8eff3df43bf8f389c0301140774dd18a5a0a8c87d4d459a663da41ca8f6699f737441168cfb04a635126e8cf391ba2094c7ba48d1808a0daa466d5d11fc923267008d3c911f2344464888f10d221c44664e019f2e0e5c7cf4d758ab235426b5cd3d1f320e547cf42739f9a3f2c1c98d4884db09b413a82731f79355650f8c3f15de5e5463b4d51a9d60daa697d0491af2438c1cb8e2720c516ce2d9906898c70084008811c985f0e5c848906282132474084891e976f0e1c6514baf81625f525d1d1e721865c725cccb99175e2e8c5db4bc3871a328a41ec83d17851d1e33286610e8d241e80c8d59072e402243ece2d10fa241c6aa4c2b9ab240641ca901094cb30840908a6497f759045e8cd0d0dbd2e465c8900497872f0c5e84bf9899e13045034befabc2) (q (ReplayFast.packedGroup 6 0xdca114c22911111ede925912f0fee1edc40b48f191e237f44744ac780261582509d4d1142e1ff43e78cb48f6f1e843db8ac715c227c44fc8fa114252b86570924f18963e846334ae1984230a4b088c32958f2b1c5688fa115c132d65b994ff16c111b60308bf929a2492c3fb87a116c22cf49a58b2e87a3490c07f8bf906863d141e8924b0fee1e84597942d08d90f463388ac7187230846148b9306f64fac65a41c381660f4418d81c298d731ec1d74c1ba9a2285c9258bf918362d8463594e90fed42ce77092c6a0130f243a295e29047404480488232f95420e3338e3106c21582396d7750e5a3222306c82723a213bc306831d03665032310c3d30c413e66989854320a1005650b89b7129a2a845ab801516e53d0ea1f90828c4347bc31083729e5f003c0464f219e3213a475186612f1e06bc25b4ee1936e25340818b2e9d0719c45934e5386ca018421a8f429c5f4a041e194a5015e498c25b4131895e04c463f459186f6164263acc750a3922a633788a89bf74e647974d239f324b9a639c66f223531565ff89b7163a2d5c5978e83161130364f89421140d22168e793a9163a22145974a83af0a158403f90449437198432f8561250252646ed474195da286c62a8c7315061d046064c898c02348c622415fa7e201849cc815e831b0a8c729415f8b4a37ec9988ee1031a3c840af8d2e981330146048c8915ce286463690b302ee0e9471750b3a7aa3222746c4511d1a49fa2dacc390a5a16d20edc1db21654ebe5b08b69163a2cf4ba78b2ea663286c4fc89f11432241451052e98b96171430b90d09c3b52bc61394449b271a5417596d90dbd360e486887b112e237c43888fa8c2b18b42e381750c2a449a389cc072496540c5b994d116c21c4c6c98b1d102e50b41a793ae907f20fc41d8d8310810eeebc183ba92ab3f2c030471392aa25dc389895e982f305c4a6488984ae22225f0cbe1011227c2444cd2d10f6225c6c188889b5b36b470e8d90a58f2cf49578b2ea16742cc9634a039c4e438a114c2292e62280a712c14b1d4613a41e99331148a12d47129200a3774ba4540950b0cbe585a64ac9b714822c7459e8aa10ef62d2c3a08b6e982f26dc58e96f7165d04f609e86e1015a46ea0cdc1d917fe066a4eecc95182e2a2462f8a2113ba31e43a08af28777198432f96e508f2172c1b483bb224d5e0e330865f2dca11e4b2a91a51bb6091430b85c4aeff1984b234aab96de2c7459e939116ae2aac5a54f65a73257d47b2535f8cde51bc3fe87cf163a4d7cbdf852b191d473e35d86b715dd420e5b98b6121062da28a5d1cf22955dd684490bd0db9226e18e889aa027343409e81b120255d6e0c281af0376404ababc9b7129a2a845a58b2f2f662d5aba9c24521ca02b405886172ea53d4e12290e51ea602b40589753afaa1b8ab82c2b32ed9066e4db8b1d2722066a592c9b7129a2da458e8b25165d5b96008865f2e0a5d4cb7285c7237e1b82ba9c011001e185c30a82450782172aba3c45b0912452e8a586de97a3314c5e85663830a06e40dd86dea37f4394141831d0046598a73dc5e10bb6305a715c3bb0c2a1712691d1bf0db5340e6818e2b1a46051473d5711a79200f440c808d07ca027c9e048b998ae216e3368e290d42279442d8807101222e2870d7112a0a4384a5e5741887221f2b9bc35b231d5c9ea4594809c7738f471d4013a0fa004ab90c6690cc618b4198970b078259b40579196ae235d1c057978eae0b1b54b1685c4adff254406656fb811a033cad656d3a65210b434a9629247e5b248d883e50166309c0e98e17abd20f2225fd38f13fe29ac70b84beaa3f19b440b8e290f4a193c33b951ead83438c03056bba7e638a2b5cc63b19455a26b5f8702acd318142e349d7868e0d2c4eb4c0b8bbe302ab25c01d06d657721dbcf25076e00925d3ce2d01023c945d38024a75718049d58a810c82197cad09616ac57180421684292c46585c32f8c452d161b6ab11d0d121ca02b4a8dc5030ea14eae540951b27554946928918eaac30a940879561058557fe91f84ef2f1d558609590f5006205aa3dec7bd0ffd41467928025184e171482885ca98eb5414a5e435786ae309c7d64c3ba63a55824bcd30515aa4e3a458c66d2c6a1fdc71487a10cee31d44bc8c3b11622872911d2230d4d385e33b8e16aa2b54549ce551f93ce11a459449eb93d6133ca8f522394c2488a4e8c6a70d3e19b460389d124472024afe87f694fb5ef491f84e914c60c64911875894b75c2c7518f190586289e33092032c8d2616aff95e10186261411e8a6114fa38a24c2cc0727de2952255ca5b144e26140bb84aaac13030cb04972d13ce57f4b0a4ae58bbe2b92b0aca7d2c175784714560994da57fc35088070cda5ac4b02d5e10f212b962ed8ae4abff1a7c2d28cd8abfb1ae435d8a94aa171804b0c863d2b42008ca8d46eb8c021a4cb5286ea9f571aec52a4a818c021baa11ec4e9047a3eac3cc4a7d8cee19ec53e864b0cee19eca858a80abc3176c2ef8b5e9917030c7318b6916de29045bb8c8b1541015ebc880c32c6a3c7402b94152606577e1a19726aba32e944fc4a8faf52562c54c85dd151d2a5e54b8b58ab5b4efc75c55a381862d82605c5e11815558679293baa72325349c889b6a41f030c5b78a412a46179c340920eaa9b2f2c5c383a51759) (ReplayFast.packedGroup 6 0xe8c1d0875d0dee1dbc1a8826304c2083c166830703fe0a4c0274db39dfe3bbc1298dc4877b180429a961b24b6367c1de8db29ccf030c30085352c36496c1de92851b3e36ce04e84371c19367e8688e810489315609e809902fe3154634cc69250a44bc5b08b2f14822da459e8aa116e6110c15186850d76367a634d28514da1a8440387cb2d6257846348a9919fe2a6a62ac13d013205fc07e80c328be473c1a98609165e44bc522c6710f221f5c0618a4116d22dcca6e8b6e86a74a1406191cf28be31520bfc49f02821434274928502fe052c06193b3085610b452292b906a6389c1b28dfb0b5640f4733904d1d4a0fec0d58db286a710b45f984e9057615742b0863528e20d4a9d9c4e90a3905fe942817f155a08f4030890581862d8459789b716d22cf45b984cf12094ba63af871082ff13a46dc8aad0b5a0aec0b9855d08be197c0bf40fd85765ed204cc0fd01324ba49d4d39901862e2c2d5969129d629045b48b3d06f65d2a9ccc5ab26971804b0c863d2b2a44a406e91b52a354cc648886011502197cb0b85c5237e1d44205962d0a06008c0568244a5d3026407e8dd1019a03f404c92cf922237463008ac10b565022560c5ab2375026607e813d01322b040618ad9259e18245a58b2f14822da459e8aa116ae2c245b786711ba14b3e04c813d01fa2444560c6011c5614d4b76961b24b6424c706864121da0914894920b003e04fc0b3409981fa0264066842d0c0214d4560409981fa4b3c04c8c94a59f030c3008535013210b4560ce0d0c8243b493040998c02496cb0d8535237e1d44b36809881fb03f4560818da4962d2c5b08a4116d22cf45508b73089619bc0c652c7a4962d844db8b1d0cde080c13291d7852a2dca0c6c203031939d623a866108a611ec4df91972366475cba281631d3a39d2560c0fd158229b4afe8f52a0db1b14b0a4f53abc251247144ad5980e2c4c7144ac194da04f406180fd0b4e2b0456a866d0d42201cafe8a612c092b5677384750cc211ec4df8b8b25e6465c8d9974502c63a743c14ac1818603f460383bb156b29b42fa80a78d4238a440386b90ca61aec56a87cb1582029c55a43bb88ea0eec332906f08f6172c8d297529e872dcc2ed8dd29cf3279c0618a6d0a6a4ba41cf86a1100e1ec4afe8e290bb62cec5aa906d1691374e9258b4b165e26dc59e8aa116ae1fec3388dd281fb0aec09e8299059639e42d693c70aba439c332865f1ea60894b318f4301fa0b7c5e04f4382ba032273cd7b51223030c64a42cb88ea06463328f9c827b39e416582fb058604f4790819101864a144884191921e1e8c0c84f3598de3cd2682d2012efd04f617d82c31cf20b2c09e8f211a0a39560618f429a0b31bc68283b92d6a19949744621a9da49fa09ec2fb058639e4165862103b234148a080c3027a3a644a68e5502863c3a8a0c3b9254134164878191a80a07646f68f8b1caa3c3c0c8897f042626c2310c2fb058639e4165911109d2591c95c91410186253431095e92ca234128a0c2fb058639e4165911109d2496455650b38ab2443a73cc07f001601f404b80a104ae075489582fb1a0a361441d425d84ba267a2dac5b5187d31e6a4e85e10baa016c5f8497b95e631e4510897b02ee39e209ed6411a1a04f2380c2950e012ec65ff954517ed0b2e17d82c305962ec4859870b018624467708e548e1718047158c6f298a244488d962b001e16ac385511b8c82450496e83ed008e38b2715c601040a14d4b0d911b1c56588a902d19307d9404eb4e962d1f124ecc3704bb185f6404c4e7c5ab2039244654093ab0cbe2ec2444d37529890b2e17d82c3059653149ba888901861e94409901d229250142ac906906422e42444c2cb05f60b0ca628021027614dc4878ee71c564a8489391c90b5a585c7c490d1229247bc16342cb85f60b0c16589110f4a222406182fb0586081c8a4838b019a50141b38b9120d11e960618b2f28be19c43d2491185960bec16189cf240a222617d8b8b0b5645241c58d59111253b4488520585f60b0c809c205040e4b0a4e7c2fb0586243c14c89cf0b4e452488749cf840a081c46589cf0fa6404cbad80fc85970bec16182cb0a6a150c1048039008e00fc90297d1275548162d38df9985e2e2a165c2fb05860b2c6fc90b322374eac879d62b2c2e383486850b385f6453276fc5ad239139fe7ff94bc9bf3003c00f81eb040a1184b0b85cb0b8e19ac2d386d51bf22e2c8678c2e9bf3424c28e42cb85f60b0c16586650cbe14d42a1847918de523a165c2fb058637e416582091ccb011c23d42cb85f60b0c10388cb231a1f4c165835d0cd646ec809975b2b9937e617d82c3121e003c0f582052c2e169c14c90cf221d32d608d92d6802b00545c54ba7a3a2343c0dc92c0802b2d84337801494c7183c5d3417f82fe465a523cdb914c6291c3078a6698cf14ec30782e327720ce423047a597f2473c40b87a5216530a6b9186911851312e34894bf2e32164a619c451250a4c74a29918e985313a452297772c7125c690f8945168626bc54c90f3164d259649189711cfe2592499c6b90d7624ca610cc7b07d1303690285d1259d2996532895e95c356c45e948a98d2a5a7a444c3732f8d1d168978b612f822cbc9258061069622a2114c2a704525d62305ce651bf23b7c60643738e8a0f24a0680b10c16))) (q (ReplayFast.packedGroup 6 0x1c043a8874128be2da45b9813d827a2dba3a0c5350e811d4607f8701225e39ec5ab8b3d15422cbc33893231f411d161128f9706a91c0606185350e021d061dc92e5276a4e72380ca6d27e61b5c71486bb1bfe2a4236bc5db2c0d066e2fe814b09f600cc08c944503b2066c36b870116c20b0410193911dd51c0601984fb029617f4a22819b0dae030c3d194428daf04640ec9645263a046c089904505824eecbdb856123520d6c9fd84f914921b5c163419b8532066c2d387010e762dca380d44501860ee46038b1319b24e3a36ace2303e2590c716419ba63a044c08c86d50186517c0cd83b511965eda0cdc0ff2bea066a36ad31d24a20814bda45fd8296057c2fe83730bfa057c0a584fb00661b5438080c30e1617546e9470b81862dba380c5350c020e8c71596ed2c2e0f747068641048a44a4876920b11de5c6a36ac14b2662057a2fec15f029600cc99882c12f6e4ea2217c2c12f6d057e27d914c829700cc0a58ea3144e3c620a5c15f029616ac217842d28125f1c28e86010daa535a217d1bb12210f466038ab482bf00cc1e8811902962e2c482803302960f4408c815f1716169c08a9309085e1df440c85fc885f00cc1e881150232052c0af8ee707164c245c585a707da10bc85190e282bf490cafa8c0706ca2ad40af43d180660b041e8458598c623442d591a91bf10f460a5803307a216ac2c2978128125f1caca91d50c0239da2c2c14b05321614310c0c30319161601991a9029616ac27d85852d8a07c4b2185c687a3052c1e88ac112210f4601984fb02960a642d385851222169c5c591a907a20cdc3c1909310451616332865f2c3a388a1e8cb8b0b4e172c2e2861725be09148d28822829713ec0198585022a0464087814b0582296c31083d1085a4ca428e9045075e2b1c8ea86d50c810f4631080c30066161416084fb14b60464a2f83d1278d1886019814b0b0a0b0408781152d4e48c41db8f970b5a3d9c216860104864b8c320414b806616140878119022a052c4888bf305822a0c50d976c8b0b00cc2c282c12f6e5c6c3108f2110261e92310c5352dda48c49ce83dd0b5a1494be994bd0c0247c475c45858296161471289108b0b2ab4488414b806614d42c2814b0746585c8df87512cda0b04b76458580660b04bda44fb857a00ca236cfa31eda4e2c11591a11fd50dce9cc84fa847b281c0448bf482cb2ffc4ee8741027b0a542f286310fda1fbc3f087cd290653745154099a25e2cbc8e7945f148900ce09e80330586026411e837329a211b40b280c30743473c1d044fb81861d120b2cc6f0c021c2c5248f3509f600e409f81651bd23a74876864088db07f42d383bb2c1244bc66c8a128777169c9d793f3180e29b466c8e2886e731bc1b983bb0b564ea4228927f2d6a0f7432186f9225201b48768ece8777188499843738b4e0a64637890f221e44ec04d813f2a410d4653695fd15a908f604c8033058608f41a88373077510de3be918502dd0eee48780c31f160ec6520821316d10dce30085351c5620dc1de4351847a00cc1618207040a04f43048351250a24421a8d3130a6a585c8c682450ab2535211ec09900660b0c0fe813d047a18241a88f4322822dcc5b48aa10e022dba1a8c0c3228239e211ec23d00660b0c09e85ad06e65dbca9084af06a258c47a84373a50a08f601982c30b5a2444950976f26ea404a04cc033058604f404c8c6f047a0dcc21683b1133a3414af443b19ba203321b9c13d00660b0c04c823d298a31bc1b984e902964fec91b96b486e704f401982c301324b3c11ed4c5121e0a642d3823d06e64a14887877d284a44ec21783ec86e716144c28a1708d908f655694050b4e0a6411e9593268d08f660383bb156a11b204cc033058604f41028207013208f421693291332282c1b984e9222257a41d88885096d0dce21b8372941710b401083312fa21df48c291ea933359e42ac97c6847b08f46dc84e92222052c25b84b525724fec01092010302059404d913a847b08f4488488583a6461c0f983ed0ab21be221bc53521e508f62c282050c0214d49d5961b00423e246cf8751013a02b4706913b027e146c0b2409980660b0c487813d0532026411e85ad29e2443c3be92792276025c04e809b013e10bc70b8c20847b02642c289111b7213a48888bf31ea212d204cc5850a6a4a8404c92a10532243c2d691c9221e424c0ffd2790a49026611e8f508067026462a81ff00661e8c06191cf250a53441d0cb2f16c205fe5208b69167a2a8415186850a524f7467f403383fe315409e809902fe0e8401980c316c2080c4424033827a02640bf8c5503fe0e841d184371492135481d86010fb200a44db93f314da1a844038999134e00cc4d449999416489c4cc47d9a36e23ac32044f9844a07c40fa9616886f18049628de921da1d4474e8640874718048e385c50cbe1cb21d0ce8d149216ac30084f92c3218f406e843683ff315409e809902fe07fc30487a30186473c15d826307420e7c5978a4116d22cf45508b6f0ce21a1429684430baa1f621d0c35102ce1df4a4283ea86a312bc25d84b909f6597a131c1631bd243b4107c2270efd07fe09e809918aa05fc73389b7013204f40bf8c551cce4a141de8bff009f473ca378b2f14822da459e8aa1163a2dbc338823f05461a14109852d088602243ec865d2666) (q (ReplayFast.packedGroup 6 0xdcc061810515420bfe4db81d927223adc77d8cb902ee0bf417f930118ed0dce3498c891f4a180413e8f390c7d0ae64db81d927223adc0bb8b4a827b030c55040158066005415c813d0706030c5b9413d85722dcc0198015027a14cc34980c30c1e2efcb0d83730b3504f615c801500662dcc06183830a661a4c3078bbf24b604f42cd42b9802a00cc27e82b90706473c6068b6f16c24c3ca1f85fc870714ec3078bbf2d290ae627e801500660e0c8e789b716de173c30a82b916122cbc33884cf261e2d5c20f8295252d185630a84fd07060a5430d461589fa0e0c0198693174e598cbba8614857314cc932885f0572369a30dc29917fe579c8e7861a8707005429980330d26183c5df961b24b60e0c2cd44fd802a00cc34980c30a76183c5df859b2d2a586c92d8383827a0dce1b982831b4a0c721b9c3830c1e36dc29d869309fa121c9eb90b9040e420a09ec3830c1e58ba082c8dd28a104062ec85d71629005600a80c316e60054061945f027a2da200ac7e116e61f841b980330bb6208c1e5972d28a22d5c925829515422da452089b71182230c5a582a30d0a00545978671088a493c3fb92972116041408087a1083e1b9402d401580661f841b992f50e760052411c7e106e6176c14c8bff15422da45ab8a41163a1aec1098295083a4a5c3378cc30e8a2d823f0c373006619b43f088232e5a2b6c477888528921fda477c03310465cb43f088ef16ce57845968a3f169226d454f910d02ee0a8c40387690f620c1c910823b073e46ba477c7e10066208cb968adb0e7641b2411c3730fc219b45088823110a1fdc35d8a9e910b20248868b669047581c3f0c03311ba0dccafe85db28924e3a39dc5352d4e5c9c76f4373a61e00ca1a8c5ad221d0d161a28a070986277a1a2c4d1098a2fd2130d12f186e28646288975020637f2019c37300661a4413087650e5a34b482f902301860d14597912f01862d84be091cf16da2e2a1a2c76526da1a44396905f018634b4811830909aa13a45b0834528562fe45c590af165d0d166aa8a3c84c30dcc01983450e760d445b9945f239e44bc59782950ce226dc5208aa1167a2dbc36382a3047e110c3ae876f060e09840c78bba8f4b3a3c2d7473b8d22030c3078bbf018614ec38f4631abfa4e3a1a2c29900661a44b9183452eea18c4b858db909d226746149639232e06e4b8e964709720f741ef87010b5e1d1c6e647018cca44442b04631868a030c34897752cc62dcc0618615853213ee14a89b715422dbc27d8b4a86e700cc1b9936d0eca070418e80b12e32181c34886150232472c23a461586e600cc348936d0eca070418e827d01620274b8c8d2d2046181c17d91cb00e2233ca628c6f03da4034a0c80248bfb14ac1ddc20325fd0dce2fe83bb06e61c6430a4621a63a14cca4593ba86e717f41b983bb28be51443108b6116e601848e7866f0ffa1d2c3e7829504062204ab792968c4318543048c948c3710d45da8cca8c2b0a6417d81d916e60a549c88f008bfb00cc3489723077617f430a8119137e46cc23a847b232e1994ba281d30c3616bc625461b8c3623140594615ae6a598c14c82fb17f616bc39d897a8bfb00cc34897230a6617f49b594bf2e32166c1c3971d056e4dd22fec0330d225cd4b9183730776178c30d85fd0c1204644df847b23665d140e98d83016517f61dd837300661a44b9a829905f62dcca2f91cf2f360a543188cc7261513ee11f81771d8913e62d78ddc87770dcc06143a188165cea1b9c0330d220d44396905e86a300cc30786911bba08a42d743459d5e13d430794bf063a0a0cb494229a4b642fc55841db958a2b8c55c8aeb068a2b320cdd42f1639063668592e90f9102665368b4f0d422d0c59a88070f6245944c68a98806702640198669031a066c06181db076a576ca8094d10741076e0198663013206340cd83511caa030c1b981db056e08a21a8c19b031a00ccb8580cd00665c2c0cd80990c41066e019866301322eac2d382990cd2587415782b51c4506360c6819b01862ffc8e7809916c24d7c030419b831a026401986690cc658745d5819b06a20eec2d382990cc65d247114351856631a20cdc18d00662eac04c8351258d0636019970b122200ccb8580991756066c0c643d1abea37320cdc19b013200cc5d5970b07a1066e0cd809900662eac2d38299054e5c2c33197530cd2587433384f90572388a27cc4790c2a22247ba419b813200cc5d58c070b4e5c2c15982fb1cea2ad40c640998066026415a819a874749f44fe419b85520a9c33386630cd215742b0836106b2376c71890c30b5a01fc050932909762dfa04cc033056a066c01982a90cce19a41d180990ac22444b5a835386624fea04cc4f9018602620afc35302bd13e606186670ac2522c98e8d8282bf030c0af870a87472eacbda419b83360ad4019419b8066066cb8589108337199cb9096ec82ff16b42b14165ad4e522cb76415f9cf605920a5c6bb0d6e37fc5624033829613ec01980ff0bfa066c380815f074653445b08aa1165e1aec0bf43a381861e8c06183a3066e4fcc27c860114da1d4452a8fab19b6331466a85671bfe2b0a3a8cbd90d42201c3cf92af0bbe17845f2474184062b9a380c19b0bfa052c01980ff0e020ef406191cf16ae29045b48b3d15422cbc5538b6e877b1e8c1de470181fe) (ReplayFast.packedGroup 6 0x514c34a81ef1026185c5538545104658a49b687650c0e0c6c509806117ba0734aed80b329fa1904b6e80cf19f63512411c2990b5e208a2a2c015054a07b4a298aa724ce4afc34a866b0a7607bc4a880cd05321514064803511464f22553c015054a25544cc4545802a254415286950cd607b429d81ef019a204c2d741ed83de204c00a82a50d2a19ac55381ed0a892ab6a72912e8a8b53141048545007200fc0238aad0f461722556d7d10dc92a9e409801510de2864b148aa70b56476c4114aa7802a0a9434a866b102607bc4378a8314321e8c874962903b21dfc894829721d604e40678a448f471e8c9cc4a83802a254491f978f143258a4066897505b928662d38299104521be00a869522260db6a9f899883df00541b6886f0eca0c6c9b6881303de28640ec82a528a6501463782092db2060401c8a4591ce00a448a486f9026005415286950cd60db429d81ef08ea4afc0fe852718de29144374a6d80c216bc6174a45ac625ad40c080af078528461529453041200e4637968314224b446c94a27976e018250cc01510260db40f782a5257e11d4b63923f18de04e4a2982090072284615286950cd60aec176977d0aea5b020f7c015054a0db495f86950cd614ec409861708ea28440f7962926da1d9430393fb06361f6450995db039a5ad4421800d22f601841c390cf194647646e54a13933a140c14b80a520c907be29d829903de58c46e58093012200349294a11802a11d493382a50d2a19ac1b6853b102648fc91a978f12ea27443b28607059e3ae4038877e93a325440f7436d90260db423a80150d2a0a94a628c6f2d8e1724b1492ef110f0aecac0436d802a0a9434a866b102611d4443836d1422151400889d09423221c00a8695054a19ac409847506da003c4e8d0cf0b560f121b6d07d06da003c2a24887802a204c443926708ea282cb1481d9054a1a5433586170a8615044e895db188a18048e381cd14920c6c62987d909620b7401496dd11ce2452505d3f30b4e301c675938f275d221e4098015054a1a54335895108ea221c0f694c504125b1c2a2803927561b92443c015247e254440982a50d2a19ac30b92672f1e24144ee9629150225d4874813913fa59c444349fd8b5618fa4eec5a705323732437cad910de17d4a68938f27b62d824e8d3ab13b907be6028ad90bea53444e88b6116de07bcb4249dd93a22c945b049bf808e45e24cec09b28fd266600a9267059e31624aac58b2a7d204e00a82a50d2a19ac95e85392fae204c00a82a50d2a19ac23a8535257a26642aa8557040e452492f90e30a923ad44aa9629137e0a5c06780dd07da26724dfc1d90c8620646bf89a29333204c00a82a50d2a19ac23a8535257a185c4cc8563131a58a492f89bf006a01c406a8dca937f1dfc8ec8297019e328c1f685491d6a26765c2938f20d126669bc8015054a1a5433585532715263614c877f130b00d46e54813802a0a9434a866b0a724af4409897baa7e23beabb86dc902714d400a89510d2a598c91f82a511de15542ab914924be438c4aa96292d92204c44780b3086638546cb969692ab0a64ab948ef802a48fc933978f09e623bcb1489550ac6228c0648975a09647c45bd852492ab25543bf91ad2ca214924aad1d925e12416b8988eb0a4923be00a9267053216b42b180c9114700ec8589652910b23649c7485f8bea4e3a3d2c29901911cf649589232c6e24a230bc6170e77005434a97748c2f3d2400a8695054a185c332873b03d6434487280ad23991cee00a86171e921cf439d87a505321f842d388239fd63e8c1158f6c8fc33abc256973a8f4b58a43d18a490c0240fc0fc473b802a185c3328f490d2a1cec3d2934b0c02502454047a59e92005430b86650d2a5d4c39d8daf001e433c306473d802a185c3328f490d2a157439e8f1908a20ef42d6860f0f4a4ef239ec6650aba005434a82a52ea6007c5639265150241bcb9d85ac8e77005434a85ab0c1e1c7a30bc6952cce1cf430b8c588dcb16b4348c06121c6478c4aa461b8406286230ad12f0bfa2d82306c2991ae117f6a668b6e8b93169c25144ff84062d8227ec10f022a00921c7c337071d128e030838b078a464c0d443c59a5e01821d0c5db1bd50e3e1c785c887072c749be8b2e86e7268c4d389a92946269217fcb1d16de0e945a542b983da47ca14fc435176a0a547f24283807e0a7a11ec6910c1e3abc36e83a12d1504162ed85e117bd00ce2f085db157500560198693002a13dc36f919703724a9a00ac105002a00cc451823d15b2030ca2882831bb24bd45b08b8b165e5f045b64283847a00cc08292f5002a228c34980c3165e1c2c5508a410ce251441518283047e1754a2895c322890a0e2f193410db909f606189b6847b0054019869319123e941b9828320bd041601988dd00660054082936d09fe1d9417d831d2e32027413e807119e10416082801500661a4c1b980c3047a183455080c317f20becb31872d05fd08f61b980c305f600cc349966305720dcc019801529960f1406182fb0d26209c8e884ef2582590c04d83830186598c39680910e1608fc7d78ec71baa3ecc251823c87072af45768a2b15ba2bbc10983a51f0d0dce00a80330d2632247d2860104fa0a0cb0d82dd8b565862082c03311ba041215cc2b9154104160198693002a598c16e82fb0e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9e4a184c70e79060e12e80150d2a185c0f6817301f60764933882313320b3c2bd86df03063ccc7388ee52a7a062c4c9436d85321994229847b06be4de42d794691fd635e48bc8e8881f707b40ed817304ba0a64435885f02e6097430b81ed0cca076cb4683a3002a0a6443582072292076434a82a513ce2b641b680fb01ee239c4a185cf0052023440c809f133a5c74a4391490ab2328c5e483e68b9f249c494892b123a173ca7c436d8c2e07b433281db02e65a3456c83a304ba279c00a829910d6081c102914903b21a5415284610026061c5d1833d06da023440c809b194603d45e488e707cf4e3c4a9436d82e6097430b81ed0cca076cb468015053221ac8a481d90d2a00a41f384152f9e03d44738927125224ac2e7890082e709740ec829903b607b4332861706da05cc2d38ceb1e663fac90f888725ca321cbb3852b124607f455694cc92470054152926714320b54167965c910f21544f3938f23ad05ce12e81db03da19947ce817310bf4c44888417383da19940ed8f9d040e09741b680150c2e1a5442f81730042221c046809d013e26748c048879f3a0a649e48559110905ce43485ad02e5217e0f686651f3a081400a8695054a573c443436d802a0a640ed86170d2a0a9423d835d26f216ac92f8061110a0f8c3c1425d83b607b43328617002a254491f978f09e60974b4692352d020db40f681db002a254491f978f09e6185c332825d2d1a48d4b4089230d2a0a64152845308f60d7c9bc80610b5e5c743c1946907c645e442f492387460db61b6886980320074230436d98f630845d0852484bb00544a881ed04ba2ae44ee81ed002a254489981db06da2a0a12ec0150d2a48fc0ed978f09e60a94a6781ed0cca03d44a896630c2e11ec55c835f0b560184867878307c6424c28d85cb2cba0c641c18c2083b7185c0f681db2d1e199400a8695054a0974434936d0eca181c0c1831b01ea282c4e881d927e6270c4cc803103fa501447380291246533449349c38c0e4db44e193b893a307b400a895113ba2742505c01503b621a43b2831b26da58a40f6869508a2284c0ed886904ba11eca7689d18c0e07b44cc936090d3097443489d1298a5b1c8a48a6c93a3274412e861703da076cb478a6b08ba07bc9a8877d14d9274630b81db2d1e0054434825d13a121a630b81ed03b65a3c12e845114d607b412e8665002a1a54152847b10d20aec023924690d3241414c825d0c2e217e2d78dcc84bb076c12e8607204616745de425d84ba00540ec81db03da199434a829910d650141038869222201fc42f48698c2e076cb47825d10d20a64435940518222f5c60b486b83da199473e856126f21dfc2bd899890d309740ed81ed002a1a5422888692c524db46328a1290d307b4612809308a211540c38453002a09740ec86170cca1a540f788cb10bf025c050912b01ea0e0e01488e71075097600a81ed03b619944a88e09070621a4a0281fd0c2e076cb478c11002a0a644a88ad90d2a598c42f93f116e62dbc14a8e4f199e378476686c7031e1d7412e485f8c2e076cb47801512a2217a434c0150d2a0a94555438383b63824b9181ed08a611541c188cb012e38421c1c90503b6382430b81ef8532372a0edc1ef10d221ac0f686650c2e282cb0b844127e630140ed8b6116de3b841c141dba71e1aec35b81da90d700540f686650d2a0a944359629114611ec9a8886903da199430b886b2c2e114422a818703de076401485ab1eda12fc30d497583f61f4a435c8690c2e0a642d3886b280a22167f58fc5049e381a435c8690b4e0a6430b847b26a23732434c1ef002a07b43328695054a21a49dd93f310d625d48888f83110a23124bac86b002a58a40f781ed0cca0a9434a88692776117422f81d91d024fd42b0822300764d443bf912901ea0604522486b83de07b43328015054a1a5443493bb27e62aec88888c511b25a9c49a486983da199400a8695054a21a443596291556228e977888785763932435c61703da2b0443481ef18222f5c6e9486983de07b430b845308aa3094b4e809310d2221c46588d910d5221e6128665219e0054152855d110e07ec3bf904b0fa5221e4cc86371b9521a60f68455030e07b4612845508a600540ec86650d2a0a9492f84350b5a433c014855d0f0621a446541ef83da199400a8695054a254444396c9299e25d445181ef0b56018456296511a5d2b161b285ab158706a40304aab958e435c2b04975914611ec00a923f2f1e1a5415288872c5207b433280f512ea27f436c82f1234a088a451c0150d2a07b4332923f01ea2aac4438015247e5e3c48296290c2e25d46e54887802a25440f68ac3110e228c4eed4c52669228e5618617120a2772443c0150d2a07b4332923f01ea185c15284552f1e40fc2e5965d110e005491f978f0d2a07b433280f5054a185c81f85cb2cba1b6423d8ac324ce2664306c8a30c192b0e55c81ec958341bc8d74abb832207b255cc0150d2a199491f80f50b5a2aac2ae485f98222b6442f4ab58c1e586a443c7f1110d2ac66088ad91b061dec9c74aab840a0aec33282a51c9a5e4c1114a6b9556321c3188a6b245e2fda508c0352f1112fe56c8c05097e4e3c1018bf690d72b64409c86b0a8b4e3c6c141efa2f6004a0f6c015102607b4152945303de082402382bb142107be00a82a503da) (ReplayFast.packedGroup 6 0x18e43bf41a1a06e3d7431b939a812b068404a4211962e2ca45818b45259a2d4204ac6770d4220343ed856b0ad2014410883150ee202541f883f720b5078e71b8eff1e523b0478d8eef1de63c8c0f180e3034a33e218dc01503de033418d81fd06d22374aff83e686d30c6c00a80cd06d226f425e95f286d30054066831b04c20294b538eb306d10f9e42a8c1b13ce25e21b4c015063607bc06689e704c2242c31888c484c30a94aa582611de10c6e1b4831b0b4e0a64bc580c886d30c6c066801511ba07bc60395ff06af0d5c27f8c1a86af279c318431b9f3a14d439d898c84c31a54bd18133030a0c6c17841efa4d60332084d7290c7d03ee59994ee819b03ec1608015021258a407d8695054a0334631971b03de088c3b293e906364b44167824520be09742ba85810cd603bc8d48061216e002c78c814b1c0253f4651414ba7d20184a68936d09aa318c07f9773180a328c20a863b220e4fcc7b29673029620844a1425d8c0e2ef442141ef802a03ec34a82a523521dfc89481ee82e72af41d28adc819b0054084962901f61a541528113023605ccbdb82bd06ae5a0c6c98f4906364b44066825d26da30cc509425d802a0a9434a811b06ae0af4b1496f304461e8c22884710036284c9e494fd23be1df451340cd802a0a9434a8357265200940fa93bb2c2e03320b9c0fb0236044c00a81090d2a0a940b9876517664fa4130821d059e463c861809722560da4030971d172105ce07d8015054a1a5408481731c3a490cb1482610446006c011911308e233dc12e96290d2a48fcb6491a92f1e2e7c5134261802a0a9434a80fb02260af4ac0425d897e2ffc60481d9154226dc9c88b4b040605dc758423d92ea19aa0b9c11b022630ec540410981f60b0400a869501f6042412e817306da0a941f380ff047a09848978409245e2e3a130cc87053224d48e782611886080c14a8f4a847b00544a880fb002a48fc9318173054a1a54084825d07ce0db4643823d075605fa1f3cc630a7643549c0417fa9a20a64911817e82e705cc07d82992bea0f167a48dca86db14cc700856082e7005407d81092e361a5415282992bea372c12290e502e5097607d82c1002a03ec084971b2fae08f614c80fb042f46a43bf41ef9ace4f3a0b9c17305e1076e29a8e012dd905fe27d8b7282e702b46b3410981f6046c00a8695054a04240bf81db02e607bc3328217057e491a10bc0150d2a0a9407d81db176604240b98c33047a085c0f784710cca5d84aee918e847b05fc27c81da83df0054152847328a63da20b9c015054a03ec0ed8bb302fe042434a81ef0cca114411e821702e60874bb082bf1c9905ce0b9918e842f422412490bd243202b45d741ef83b605fc084801501f6046c0898695054a19ac94c853b02e5076e0bf8015053203ec08d86950b4e076c8d1847326f207b67f58e891af1076e229847123521b920bfc0150212076407d81130d2a0a940ed817f17664af4299845108e207b40f782bf119639340508031027259cc424885d10762144438884083df03ec0898015054a076c0bf92bd08e2344a0edd4df2f6e235c8a3417f81f6046c08980150d2a0a940bf8c3b1c3905fe07d8113002a1a54152817f0cd6114c0ed82bf119620f472641db81f60054152869502fe19acb57856082ff042407d811b022614d48228ad91822085c2a24109802a0a6407d811b0d2a0a944a8923f2f1e13cc8d4810902fe076c507971d00c216bc80190e32eea5abc8d18dcc83b7005407d810912a20a6434a95f503b64234bba82c11b99076e2d7817f802a0a9407d81091766254408d8113257a5abc0f6817f141e4f220bfc0fb2bea005434a8113054a04245d98951257a5abc0f69775058207ba084c0fb2352005491f8113027225440bf85a702125abc22986908213042400a417f82fe2ae4a6f417f81f6005434a923f054a044c09c89510236076c33296af08a607b4b2e817f057e1fc472641edad4e232cb7641db802a1a54152866b0a6a2ac48224173a63a29aa084c695054a0af4b7940fb83b607b43328617002a1a5415280fb2c52585cb7f810926da1d9430389c32d020c6c10e899914262f749dd83b511a616741049425007e0faa084c1db01f6005434a82a502e60f9c084925f00c24de403884310351042600a81ed0cca03ec0ed81730212131c933825d07ce185cb0b96ff03b21104473836d0789131eb1486650d2a0a9445143e782e616aa1b6c343122a060c4a6410982e600540f686650c2e03ecb0b81db2dfe076434a82a508a211ecb3193790b56497c0308f331ce23b946bc9057031605241ca8921021224aa0b9c01503da199407d96290d2a0a94451817284bb1a5407a81bf05a211320b9c1ed0cca185c07d961703b60054b7f83a303b258a42208695054a499c2ae856106860d849bc817305aa266416788e70bc6113426a825d0306249448b89270c8a247212ed12f12ee254c4af879d12cd060e33686a7100e1e7c0c184cf08cd060e4ac820112b905ce33281fb0efe412c14b86371b3a267436d40fb8c2e0a642638885030607f412e80150d2a07b40ed81730cca03ec1b681d90efa00fc2e7808d07ce026c07a88e68b9f060c0fe825d002a1a5430b81ed03b605cc332968d01f60db464381d90efa00fc046809b01ea239c4a184cb126a1852263c0fb0b5d)) (q (ReplayFast.packedGroup 6 0x53d4014829710f5048e00a82a50d2a025417990f511e6081410380df1a4a03340a585ad11e6081c1028123208a57740a7c0a5012e428cbb8888e8297155c00940dfad4e4142066c095002a23cc34a82a5019a4eecba4855724fd033600a809505e60a6447980cd0b4e037c01c910e81f7082400d869508f653b495d843718d5037e04a801511e6033434a85a705e60a9414c82e90632434421b8884819b005404a82f3054a23cc444869521ea57b410282070c12025c05296a71a4a10e42d6888f21461e0a04ac015019a02540bf80fb029e539c04a8015019a05fc06f8f4920be03ec0a78765059e4b44a8481d90652087c34a82a504ba15d42c0956b26ce380403091a90882328c0a59673109a53f207dc015019a02540bf80df0c0e1d94167821f054a30c44cc803104ba15d42ce919f26ce0184a128b9081bf033446e81912486005414c809502fe087c066923904c2076407d8037007a076c00580df0385076e0c880fb007a033400a82a5012a30c40bf8f492d1e01149e48261086903ee00a80cd012a05fc0c880fb0d2a03bc08e85872bad03ee00a829902fe3d240c88095043a03341528c3126ce463c07d857505bd053e34a82a50a66053c0778e01040e15820c8c1db02fe06448bc803f1e920a642d7888483b705fc00a81ef0322025410e80cd154e266422b860f2bfe0f9a0c8c1ef002a05fc04a80cd054a4af422b845b1e92061c55a8ad903222b5c48581db13ce028404b81d500fa00a49c7887a83b7209c8e884ef0b1a4b4424d4191933215ec73e417f8322033400a809502fe1a549b6860706ae14cc33291a3008e01848a49629054a0aec12e877519e24764651417f819a02540c880fb11ba076c1088c8718de061cac9817e83b7033404a819101f6005434a82a5040e14cc6c680ef00fe01f404b80a103aa00a443340fb802a1a54152814f089e468c08d80fa8323076c0c8809506ea08fc00a80cd26da0a9403091a911a20af43ba8b9087cf2b64a6889e7190e1ff43e7863116c25a145b74375802a02540669267047e4db43b2860704ba0b441ab85731c1d0d5eab5848727a108fe00a8695019a0a9446e80952472076c0c895ff04221cec624823f06ae0a6400a8695054a4c94a3c888486af2b6442a89e7271e394a11fc1910b5d084629d860f2d29078e643817e83b700540668095054a4d9c29f8c3103de046c8c78097209644ac15e88ce832302549f482990a66158406ed3790efd025606680150d2a025406e819103fa07a497787f12a7e028c056962923a2487427b818507ce0a94aa58ef1026645acbd14191802a037404a92fb019a1a54152819103b60ca4b1494cb26e2088c04b81f52e364d94b0b899924ce535c16791d103c653f499241db8322037404a92fb0532169c0ed971b0446027488f8dcc83b7064400a80dd012a0334437926708ae0b3c8e8885506ad064600a80dd012a4bec0668695054a0644194962929964dc4111809703ea5c6c8898e8119ee4d94b0b9267088253f41a1937915b20b5416788f523a22e844f388e7129a06860c181a08323005406e80950d2a0644b8d897a8323064443740dd812a033400a8695054a4d9c22781f512aa23ba04ac0950582025411f81db002a033410894cb2c520ca434a82a501ba237462482a5057a0bb4099811d00160114a7e83e486d3154c70040dd847e025410881db04c24fcc00a8c63019a532cb14832901fe1a5415288dd057a2b6417681330e7e0474005804501660e2467880dd19462e14a8f8b08862b2fdc1018bb0847f08fc04a82bd23520b6e2d596c4847f005406681db11ba2b6404a811b02260a949b382112f6e411446c881283b700540668211012a1a5415282db26261804b528827047e076c18a431b8bbe0eea18ad75713ce57f44b885df271d08fe15293670a86463a108c095058202542d682992352032204ac1ef019a0c6c04a81fd11ba08fc130831504222d844f385fc862b00540668c6f065258a437593130c0253f488d4261802a57fc066423f819a005418d832911ba061404a81ef040e098404b8f8303aa44ac11f831510c6225c474887b11f65ecc4814315ad4e01f4014829790da21d443b88730cee52aa11fd6a7003a532c34a82a5104e13bcb7f852323ca0e24447863521c5084656c89e713164e3a04ac0cd002a07bc46e80952bfe084439d823f16c2279cbe08ad90b5601847e28b6d0a7908fe4f385ab15b20764799936f271d08460f7831b002a033446e80952bfe078c194962926261804a7e96d083c7033437583650b5641246fd8c0517ad0256066801506360ca446e818524ce57fc0ec809503c6005406688dd299658a434a82a51892084447a83eb0862446414b877e84231df48ad877e83c71a5462286012dda496c168937907c2291204ac015019a237418d86eb2b0e07bcb148d9f2bfe02545b781d927223bfc794823f02e50256066801511ba0c6c3758ad903de57fc4f38329030a499c04a82d103b24c6c2b0935126f200a447381a186ea249a04ac015019a0c6c9338695054a0bc4ba3956b0a6e1b7446e86eb2b0e07bcb148d9f1d020ca40c28095111a3cb204ac015019a499c34a82a505e25d1cab585270dba178c36f95ff219604cc7e082c503b21b2404b80b5004a009c0f19767042219dc350880d0fb615ac0d0809501ae) (q (ReplayFast.packedGroup 6 0x33400a80132c520a9404a82f311521a5447981ef05da055406f8a1323be533c0a7c14b0b565b020a5c0150d2a0a9404a80cd11e60464b8a40df82320054b1482a505e622a434a896f0b565c5400e8690819b005404a80132c520bcc34a82a5019a4bbc17490f5029e037c1608015012a0a9434a8207040a070ca7a904b0106004c17988a92c5243440a595dd0eb205bc36c97cc8297081400a8695054a15640c8907481bf053c00a82a50026033410282070d2a0254179962925de43d406f82ed1152284c36d85e329ae078c0a582c10302081c108877d02b20fac1304191a0960642130c77d214600a406b823f17ae182c4e585b5068e277a11fd49d170a4104b6b4211a5de05bc8768cf083c7081410382f3023211d43e9809729ea44ec0b7414f819a0b0400a82a50026033410282070d2a0254179962925de43d406f8d251152053c4b7895114d2025c434814b0cd6155489d90e3111d053e00a809505e60334009962925de5b5404b904b227642cc23d40cd8026005404a9629054a0bcc454869511e604640a780cd25f6088c0f7801b19ee07341de834303c61df4b6e8dca83c7025400a88f302321a5497d80ff03c64b4436f84d52cc25ac41088b69167a2c243ce8b2e8423260c3508e29100e17543cf97c883c7025400a88f3002658a4179816d104a43b46e540cd802a23cc087811914ee0bcc34a82a505da05540f183bd17fa033482281fb1d0d078e00a8695054a2b1c0669044829f025400a82f3029e296c0f7414f802a025417982a5115223cc00996290d2a0bb40aa896f019b412c3bf4013812a03340098015159604bc10e82f3029e078c47b820883c7005415280cd012a004c56582f3025e078c10e8c3111e629dc27e809729ea428c0b6414f802a0a94066809500262b2c09781e305e64af40a7803115ae53d4b1f41e3904e13bc986414f8a662b2c10e82a518624bd434a88f314ee157427e857b0ac2209c98891e48027004c00a809505e61a54108814f0062078c8bc8115008e05acb6092d12d9e1b720a7c013047e531400a82a5012a0bcc34a90f5019a08446d782e921a6053c14c8191221e4e4ca4f423f802a0a9404a82f311521a5487a8181019a08441748013029e4af429991110b26020c36c84b8842316bc0f1c0150d2a02540668013029e05fc52382f3054a4af410282070882444422f8a63012e242c44a931129ea428c9f9816f01fe08420bfc1192e92188493f414f80260b04130801302fe00c40668015012a0a940f1858b0b1a183c0a789dd02fe033400a82a5012a004c01881e30b161a5417982610b1a183c0a79561047d053e22a8453029e39948bc414f9196081c304814e84c3004c0bf8031002a033404a857b0582078e1798c5925a205aa0bfc17f0582004a0bfc015012a0bcc34a90f500260334152817f03c608fca62846104c2002c8d14261802a0a94066809505e61a5487a81e3002605fc11f94c508c20a64a4f910e847f14cc0a5855a83c705fc00a8013019a1a540f1801b00160824299967b0ab5078e00a809505e60a940098889019a05fc34a90f528d2199429f907508f105fe00980cd002a0a940bf81e30036002c43492bd0411078e2d780cd002a0a9404a82f3281e1a5417490f502fe319c00982991196081c0a5833d23ce4ef40f1843707d608fc14f8b72847f30445eb41e38db245da0bfc015012a0bcc1528013019a1a540bf801b0016025c05291b904121564304971d111e428cba0417f802a025400988890d2a57b42d74013819a005404a88f314ee043c14c801303c608747a4817f05be3c9a0bfc015012a0bcc15280cd14ee23cc08c810f02fe16ba108c8f12eba38a433c88e083c7005404a82f311e60a94a07815519e1004e00a82a5012a0bcc0668a7711e60464087817f11521a54108821d043e08fc0f1826109c613f4009833d23ce0d0430c80b3052f5b0406b8ac284c30294434850312aa1b6a0f1c095002a23cc08c82f304223d2415280cd14ee043c0bf88a924c615d4b4681e2847f005404a82f304223d2415280cd14ee23cc08c810f02fe0a642d782df012a033400a88f302320bcc1528a77021e05fc10885af2e46087c454869509c602cc00980612e3a50d40d44211802a0a9404a82f3019a29dc4798119021e05fc14c85af1c4505fe34a92bd0a662b1c2b087e123ca291c5fe93112ec20fca066c015012a0bcc0668acb21e256dc97d88f3053205fc2d38dcd03b71df4412963e82ff16b41aa40cd802a03340bf87f103d256d20bfc1db019a005415280950d2a23cc08c81ef12a208441da817f2e2a1b943be907e8423005404a80cd0532076c47985a725f60f420f7c8f302321a540f792d10dba54fc899911283df0bcc15291692de644ccabb41db819a0054152809505e622a434a81db0fe20814977820722d254fc05180b102561b8c46590452faa117433541db802a025406688f314ee043c0918f9c82ff028c10d84fc824707d482280a30445033600a809505e60a6434a82a505da03340aa8350819b005404a88f3019a048c2d394c502fe011c2e4417f86d6128a091c015012a0bcc152829911e61a54174831921a243d41028207024605fc0c881c3a08a3a1a0c8c07d110905fe00a8123054a1a5404a82f321ea23cc102820701be29f406688a903021554743807d112a) (ReplayFast.packedGroup 6 0x9c3bd80c314e22b7c23a86610072301c71440399f7a4274b3b40278186004c0c382c305f64fa473e8fc71f2e0a6418f877f02c600a4bc894288007000c009869d007202540749779004e004c731831f057a37ec7f84027802629c418f95f501fe009c65582bd1e9e03f4714820313d103f6362875081f75ce44f7941b13c903a6009869d0072000c04a80e91d02070c00880450e0238ba074c0130d3a000c29a976d2dd9025608d93bb1e4a3872001c00300260c7c04a8e63009d02560098039058602540018057863e009c027c5ab206d009e7359769209e5d8c0138057069e2c7a013ce6b2ed2413c819976327de041a001c0390586025400193f3004e030c027827c804f004c18f869d0e8a14d4b76834320fa23b49fa803b1eba3e441168d5e800700e4161809500260c7c17d869d01d2030c73180fb1d02070c112824b0022009c9fd96b50e024d4401d814b030204fc3ac81671d3a03f48e28df520723eec8178ed910a6000c81840fda24a3ea479f822b1ee503ee14c829b23ae32447ee40e980260c7c161869d1f8e14d4b76866b068603f474092e7073e12cc256851d082a037c9f88af51cc62c749b487930f2a1e842f087fd06e6022465440df863e23b44298a710d42201c3cf8372812b1c6417d403982be025406f803901fe004c34e831f01f6053c09e811501d256720afc039012a037c48880130232046c34e8f250cd65abc2d591a91731053e280831f018651bc731897319be1eda06fc0950072004c34e80df01f6161408a819b027b3c940f740fb807257d407f80130d3a169c14c891101f60454792866b2266089436a81612ae503ee6038013030e2b7c09d871314c2295206fc013063e025401c81870d3a046408d82fb01be03ec3358f2503c604f42d58a2881f704648d480132d5e31d45c585ab29f5037e08c801321c1025601c80130d3a025404cc11b208a4f142b04039830e004c06f809900261a7404a803926ea51ac1b1802528f61d14488403981be061c00980390133026423d831f0b564ab481b4099863e0d0c9a8809928a25f0c7318e5c81332b7c04c85df062a188a01cc0130d3a00e406f80fb00260b0c34e946b24be0d8c0a7809b2252428c0f8877e829f4d44280831f030e04fc0a794511cc625cc72e8df704b63d7a0a7d3510a020c7c17d8a710d42201483b814f02ce482c88c86410bc63c2ca3e86d31b5628520a7c26305f503eebda815e81bf0b0c07d80df029e06540cdc0c32b462cbca15819b0e150656009831f05f6061c34e81cd0a820e3c5c585ab06ca4ab4bbd8edd205a409c3be81631b0e275c0ca41cd8cd656342e5414f81f6037c0a782c305f611d423d8665029604fcba281d32cd224420a7c013039a0894b2181f50b8e030c1a2932a81bf03ec009869d01be0254009869d08ea1994612855d047a5c9479c891081f7004c34e81f1029e07340ed80fb03c607be33584612266309c97341e383b6150c2df95a113f903ee16182fb08ea11ec33280fa83b74224ad489fc81f7052c09f974503a603ec302827913f907360098c07039a17d49958a71014d0736161860d08f5053e009869d029e00e601c817f9d02092a0a7c2c305f6037c9ba847528d6199461280251222052c12180fa82970744b6181bf2e8903ee09f974521da074cb1280b281bf004c34e82cb012b244401cc535158d004e00a8095002600e406f8acb043a0a946188dd92a12532c09782f325ea03ec47b917881f7181c6ec88f314ee052c27e40df812a005401c8013299604bc56582f325ea58a415288a90d2a43c4adb92fb26e25bcc0fa88f308ae585c62480df01f610c499240fb802a0254179801300724bd456594cb21e256dcb1482a511524dc409786952de623cc00d92fb03ea585c22b824101be03fc2208c0529a2279c56c80fb18125d743fe9433187103ee4f38ad92a3d037e22b8e810862076c47a40cd8baa2d4a01cc013019a181c04a8dd9002a58a415282f311521a5406f94c501f607340bf8061284a0e1ca2382090016045401c80b302de036c65140fb80260254066936d002a58a415282f311521a545098013019a02546ec80df298a0054b1490d120be0a9417988a918de1a5407d84612346002c4b740fbac520a9417988a901f5037e00980cd0c0e02546ec80150d2a0a944798a770232043c06f81cd148e5c74a238f270297025c825964b2b1d037e00a809505e61a541528013019a097406f8bfd1bb222a4479811914ee4db4b148a132da6024c4b7904b1b95037e29d8fbd0b02270a066c14b002a1a5406681e301be2544ba481fd29a207bc4c5814f260a1afc50686771869078e00a80950026037c066814b18de1a5415282f32c52078c16e82c1007243b40b741efa25e473cbe087fd0f9e2d84a6692b1191d053e75d8b8f271d052e00a8695054a004c06f81cd299e0334b14809505e622a40a79371029616ac14b414f802a02541798695054a004c06f88f3039a533c06682ed02aa053a0f1c6011f3229242e284ad0cd50646527880681bf03340098015012a1a5415280df18de53140c881e308c24e6415c41e3812a004c06680df0322005434a82a505e658a44548119142611ec8ef80470412006c10891192dba515a0c8d4c518de0054b1482a505e622a434a8a6915020ae423080fbadaa046400580fa81bf)))) (q (q (ReplayFast.packedGroup 6 0x1fa438785e309aa586cb768e811b3e053c86b80ad08ae057a01cc0c324623e5cb768013063e000c97a82fb26f20254019d791289e178478e40278026009cb9c8aa314861aec33d8e290bc22c7a013c00325ea030c918801302ca3e5cb76836306b60c7c01982fb26f2044c8c78f6704860254467808b225243b498b4003804e013c07e800300724fc40098e632f862bd4a68950711b6178c40584d5063e4fc4a6897c300262bd4363876f05420d946fd81e31e82186c1598e590e820c0c0c7818b1be65c4c78a40fd809e009c0018669002643dc731831f05f6066a02bd5a10f09013e013804f0072000c02b8013063e398c33393f101fa15849a88107054e4fa41128af50d8e1dbca9186670ac20aa415386630cd23b6c01d82af0129041e3388be1195103f6731831f01fa3f1c9078b7280af178458e404f8006199ca4585608073009c0098b76804f004c00186670072009c3348663009e0484b9c831f14e206540838e28809f030c009831f2ed2015c0274027804e000c33490f680af301c08a87068073000c02b801305520a9c33386630cd2030cb76862d073e0d0c01c8343018623b43f4870f0bc61354b0d814f1b3e02b40afc181096d00e653897390d42201c3cf803906e63b8c04cc8e5167d0256adf8f4e80af0594061402780060a9c33380c30026009c02b809925ce198c04a8115a17e3ef204ac02705f6273a02bc0c3004e000c02b82b7054e199c97382fb0cc605d49bc90bf1f7a089416d40578186009c0098003054e015c928877b0129015e17d8013063e199c33186690c5a05d41a185af217e3ff42cb92d2804f000c154813b054e199c331866900260c7c06182fb2dda48c40b28edb06d200ec6c040038026000c00f800d0126009c02b811522f6398c18f8dfb03c63ee46fd81f12b423e3c115823c822b004c001800d0126015c013831f1cc603f401093e927ea149c29a946f191503f614c91d71bbe03f458e4057804e000c0068093003e004c18f80c3022a45ec02b815f20be59dc12290bf171602740b190a30386505494e415f980e057a02bc027022a004c02b41158006030c01390d72dd900ce17d82c2804f000c0898ffa8007004c0018027006607340fc811509c607d4108423d86ca37ec7eb4211abea0c7c73182112f865344731831f15ea4fc49cb85e32f86541ca68880b09aa0d946fd90068423288c60c81db011237220fac0131cc60c7c57a93f127d207d414c91d71cf63324363876f2a4652d20fcc0130276047402281f9063e0bec7318b611fe23a5cb2b834f14c907e600993e90421073601980270006073408a84e327de0734061801301fe04540fa95f514e21d440e1c1c3171507d6b7692311f2e5264bb68f671bb615dc30981f8839b047401b8045039907be33686a1100e1e7c3c886bb0caa11a456441cd80260bec06196ed013259dc5c590bf1721026617d8c07013204869f7963481330c7c5389739032a334a04acc07039900ce01395f50006004c08c813b006602540f781f50132048418f82fb1cc6379474b9657011224acae8898e84230c7c17d8299042102665118c1912fa076c04c41f583ea000c0138033012a07bc228811905f6030c92880e92a1a43148d48b8b234a21f431d88ce83eb000c0138033012a07bc08d84e3288a114406192511b8e54340fd96132e0507be0f781f48423475c7318fc883df04640f741f5a462157c1ad94ae83df4fa42bf91a905f60a6446741219456267c49b8ae715a22af40908203013302246ca40338006009c0198098839b29c456f8e2881330464009831f05f60264731819b96c2029e1018f4e8133030c53882fb0132417c11d8a7115be1a844038769014e1dec71440a7951e302a04cc31f15be301c2d78e2926063ff2019c003004e046c27181190276004c18f82fb0132244494785770afe1714b76912723520f4c16340278006004c01380a70066066c0e641e386ca37ec7ad41db840632320e6d4d127e22bd4be187ff0ece07347318b772a0e202c9cb84d52a46178c29d905f047607c438f8661096e05c48ce41cd9cc60c7c14c8b6123ae080c7a3419b8186058c0cd85ff0fb22e2c9f781c394e20c7cb1a86a1100e2cc49ac8e6b195638a20cdc36502bf4fbc538815e820f1aec0838cbe832b39ac819976311da1a8c1a786b50d762afa0afcd171c5258d435d8cc1020f080c57440e98bfe14ec06fc63f29aa4ff49e1403380260c7c29993e90ac20d0c9a888ed195600cc9f88e7b165e522459e4033802614cc2b09351063e0d0c4768cab0cda29c4350880700664fbc3c8403380264fa473e8a710d42201c3cf87690a6615841a188ed0d8a041401980df245a110423340df81864d441a1961b04760c140b880de814f009c009831f0006061c0af80a71cc65f0c0838c951cc60c7c2ff87d906ca37ec72c8df301d23b5a053c003004e057c2fa801314e2029c0b1c0c3063e5da460385ff0fb241aa0afc013063e14cc9f48e7d158e1584a4c8577068623b40a780c328de041a0a7d61b24b60914058912681fb02244db402780064a1401340398d42201c3c58e292c6a1aec4d083d9157d009e009831f030e009c73180fd2f8611d4330810700723252083c29923ae33245a58b77167a549c58e40fda7d251ac14c91d726a2377c7658e4b01d3063c4db40278026) (ReplayFast.packedGroup 6 0x41dc33a963510b627944ec9493096904c65c28ca301e318ec6e540bf817e000c09e815f02ca19d40199153100e1e7c098835906c205dc08e80f12af105de0018033027a057c33a8165017e454c403879f02620d841ac869f002656bc9bc8343054a499c0bb81a11eee06543bf819b20960092098c69f002656bc1a190d706a6041c22b96b4820f31e442d40bf800604f40af816526f200cc1628f45020e0d8409889bb023a03ac1e5869f00260af40a681d90c523b4c6ab8f55201e3a64787881b046202fc38e87230f360fc41ca84248263000c019813d02be0594083836106b21a7c7a280132b5e4de41a182a524ce05340ec81a10aba060c76881950efe066c89495972b2a18ec31b80251b3a14247b59327026208b471c8d6b127106568a9880d0fb619d41058195141a5cfc204419583b20b5c16a81950cd5066e3bf95a903f5060e0ec95af03360b6447387fb030624520d0c5390aa64ffc9c5419b93ce0764563866b2bf2065622088e70341041e34f9153100e1e7c1a1801321ae0d4c0ca96b50882041c3628467293906568a988070f3e56bc63c88b882cb4de434f82990b5a07b207dc69f002603ec608963482bf000c0199379027a057c34f80132b5e0a940b2869b20fa03940bb81d922da3bbc6948f33046208b42a98f051dee4d9489495950c7645cc47a417786c24f7c21696fb0aa60fa49b2900881cb1a7c00995af2e7203920b2c69f00263d1462b8163029a07648b68f2316d62c2c1bd8b3e829b10b40a64163ae723054714415f8d3e004c64b8a5f126904f60b2853519ea1a7c91885ad26f20d0c0198003054a454c0cd88070f3e058c0278e0d027a57549b2956b030e11040af8a6108cd057e00192670066057c8ad90ed0052269a0afc77f0c820b542f18c81093504f634f92310b5a14d49bc815f26f214d4918869f0b5a000c15280330336058c0c2804f1c1a0d8493396a7003e44cc09e81872ce20b643bf9079225247c45224163a46216b429a937902c5059629a9379000600cc152869f0026066c0ca816502ee4d9456f89eb271d066e91885ad0a6a5c6c0af41958d3e000c0b286c50a6a0d0c01980130d4e201c3cf81772ad611042338b3082ef48c42d6853526f206140bb801f02bd061641b92e50c6e4bec3bf4177a46216b429a804f1c1a0d8477392672d4e4de4152801308c204f40c3967105b21dfc83c912923e200a4473892c82cb1a7c91885ad0a6a4de40198163a932057eae780570efd048e29c853705e623cc53b810f09fa048cb44414da4c252f4be991f12b5903f628e9261141e074c6f183e8809f0f7431a925a806700cc6898003006651ac08d811324de1a7c009856123c203f2019c00324de00cc35a97b7054a1a7c009804f0d3214cc9f48621029a4d9c4ea963521c2274a0a6d3e905321a649379379054a48c47558125845215ec3bf404f82be00cc027800306b60d0c93797b7054a1a7c00981252c6a1dec228814d095e4fec92296b509aa007c3878309020e1a6c9b282f10aa64ffa083d63522a620343ed87870cea041c4f994c2824b00cc001926f06865edc15288d9024a4d9c29c973724d504968a9880d0f0e04920afc033009e5edc1ad89d52c6a1deca579284809f000c152853526ce00cc93797b722a620343c3834302be58d45be810709a226a448a804f1361057e8a9880d0f0e0d0c092c5e1020f2c5c5878af7009e24ea07ec2a50cbe411409180a12d7e4dda019c00324de00ccbdb869f002656bc60a9765271d039660a938e80675bb49bc836306b6000c29a96a700664fa49d68299014f08743bf40338d3e5bb491885ad26f200cc94282bd1aae3d5411682311f163f4431b96a2809f0dec1cd4033adda48c434f85ad0132000c152853526ce004c01982bd18ea457a019c0030d3e5bb491885ad0a6a0264bdb835b009e004c1529367006631d460040998c6a424c92d404f830e061400f80ad048a348a019c69f00262b7c00182a50a6a4d9c62b8e290d3e004c00182a50a6a4d9c62b86a12f6e3f1c55180330052201c39881c5169a05dca1d8196806717844f040038d3e009c00180c32dda0d0cbdb80130066013c8a98a31100a41dc403879f018614d402d80990fd2178c41b8a348133016c061941508ce11049398a34809f1a7c01380032f6e030cb7683430066004c0618535009e454c4029077100e1e7c3b4805b01321fa42f185c7106e08ecac58a948133016c0619415061e119c54a844124e5013e8a988070ed2030cbb187e90bc6171c11d958b152100ce34f801314861a7c01380032f6e030cb76834300663b9c84185350b62004c33d86a1100e2034402879f0fb61d7c4dc80132f6e2cc423e84cf08ce11bc22086570cb60394081866b0d2e3e74314804f0592084c5b5404fa09e271410994db0ada049413b83790bf61c6a019c0c30a6a1a7c0098a7111da1a8440387690f3e1ec401987e90e1e178c2e3883724b608ec1cf952f0602562c32d898908ce12aa019c69f00262cc404c89b8804f5a9c06140038006009c00980fd009e454c402810727de004c019831f25ea0bec053410793fe266c4f48b9d14a503f602796350bbe301c06180fd2f52454c40387691022562c11d905f0bc2300a07ec5e1156d013ebb28aa30d76302c71480398cf6290a013c0270006004c01c80c30066)) (q (ReplayFast.packedGroup 6 0x9f458a42a1873e08ec2e5429f90222a6213ec00302421a7c0098b630cea1ad461685e11c5108f6300882683c71e2411e82871595048634f801303c62c7c2ef812104ee0a940f19153100e1f2cb1a877b040633fc2a6829f162d048609093f304cb177c13e412183c609dc2ef82650d3e004c0908be32e722afc35d8e290d464b646078be911fe255a132c9a503c709dc0f182a704ca130c268869f00260a942ee82b722a6201c3e5813d13b6544c3f242658d3e004c2ee826506864784b1a866d2b5e0a8471492a30c9e19e46268ad31c3e3172153c1e3054e130c26882770d3e004c15285dd05560ade5048203270625b414f8a1c855709dc8a988070f9613442ee877b26860d0c1a4931d08a249fc92890ff06f90a9e0f1869f00261774132834325462b7c9c742a1ac6a26844fd86bb29f1078e9f785dd2c6a078c132429f8a4e1a649dd429789a24c1213bc277145e07d458f915304f220149f794590ef509e62ef963484ef1a7c13b867b052e13449f7877b0d4209e44028b9d13250a5e2ee827d84064c1213cc015137109de2ee869f13da58d40098a4284cb19b44f1864d0c9648ca131c089074a380a130c2951f3d08f611e88fc83c7151c0f1425bad4e104212ac2a52821090e010965a824b14fc092424188fa5a6a11fc4531c6908f6af780128453176499c42118d762e220fdc6991bcd07e633f843e8347068c89e41f78cfe580a076c0ed0c3907d634f801283df0a5413241ed8bda0ff20f1c34f06922e520e6c00f0449070e98e8451254643fcaf541a1a63a11448294033899a0d1c019419b82665bca0cac9f72db2147a0c2d57f08e50536b5396ed2baa05320c1c5350b96180cb0d40338cda00cc40386a10c965252019c79f006505de058911482cb08741784163889e0d6cabc814d86c60d6c591413dacca4a149518331295d04c631d8524824b0aacbb041238d3242f41d5824b0492422435281f70162511cb4c848b2395041ea7b855c820b1a6ca4b927681fb3d546ab82311fa103ee81989c506f6413a078cff31fee0e546a740e588b61a4ca9493d6819b3d3c7c0822b1f9102fe31d95a725c5013e1dc88371b32189420397c480675b843c840038d3e004c00182a5009e1a6429993e9053200cc17988f30ac24af483e80a709fa01f40408dca814f0874bb0940f183a04b492640338d3e013c9f493c7000600cc027869906da000c02793e90d4e201c3cf8033014e02fc1b0835926f20d0c14c82a524ce4af422080cd14c2117c3bf821d05aa009403f807d11c60e0a066c93508ce218205fcc1127de24d2053d3790686000c02793e905321a7c00985330d3200cc15292bd088203349b280bf06c2029ca8b40cd824a48c205fc6a7100e1e7c56f8a61271e119c082404f8d3e004c00180bf024615841a1855d0b5a0bcc47980ff021e29dc01982a5019a013c0729153100e1e7c078878926ca260418489e70fd211bcbc340f1a2a620343c3869f068616b407f8f4501e2135491e8f5502ca03ec20a839d0e4503ee34f85ad002603ec80790172476059207dd20b2b764822078d153100e1e7c078846f08d6133c22189a881e35e1c02540e58d3e004c0278003017e23cc0918561068603fc01980f118ae0d0c07f86a1100e1e7c52f81ef08de1754620404f800602fc17988f314ee043c34f8013024615842ae85ad019a03fc0278e0d01ca03f407d8acb0f124bec18496272c3503ee34f85610b5a013c1a1803301f60ee40c2877d07d103ee8a988070f3e1a7c00989e70a0211bc4b5901a81cb000c05f869f0026048c2ae85ad0ac223cc53b810f019a013c706834301fe00cc07280f1aad611047368b3081cb03fc34f801318ae03f435088070f3e2cc48aa846e819b0d0c0018033054a1a7c00994992eda4b543398a1b2b5e03348a986f5020d0336ad78162817f1a7c05f85610a6e1994b768033000603949e380fb01e255e409e811d007a1a7c009813122a6203c3e2971107da125420a84d52d6258d428880cc827b03c434f80bf0ac200cc00980032dda14dc07293c702624c6c07d856324ce0b540b295d914225ae43bf40f1817e158400180f1057a560a078c0bf01ca284401980bf2dda03ec34f801301ca4f1c0a681650ac214dc1c5865f0cca1a94ad7813d194605dc07841658a920594b1a417787be5ab440c41658baa2c12078d6ed278e158c2b0865f0cca1a9407883ec827b000c34f80132dda4f1c019814d24ce158c2b085370cbe0a949e489e71162140409e94d707924a540acd5950c8104f61f286350c761dfc1678fc304aa3daa07dc69f017e03949e396ed0ac2197c33286a501f504c6be8842d14f25bec00696f081f71a7c009814d03b245b4aae8efe81cb02fcb76869f0ac2197c3328537002656bc001803301ca19d48a988070f3e04c498d9579237a12bc07d80ff027a481cabd96ba827b216c63c8b85293a0d1c0bb40fb80665bb407d869f0ac219940098165027a236482280492ca20564014823e82ef44242ea8bf082cb02449df87d8826302fc01996ed0d3e158432f86650d4a039400995af0ac214dc1c580332dda03ec8a9880f0f8a19949fd813d0d8a2e14a4e813103b252443d6964d0a323c7c1c88f2282632414098815faca239fa098c0332dda1584332853701f64fec09e838b0262158a09ed153100a) (q (ReplayFast.packedGroup 6 0x131c930842d247a0f4c8f791e9036a14643c1864117420c5435486011e320eba263c4c305f60d9448285031946438c68f8bd11e32131c540966311ce00a44b2891b1232247c863892689874adc1c68e272bc50c56930842d247a0f4c8f78a4d23d20fa4be98641062a0ee431341b781ba06a415e84fb036e5a44261807108664e1a0dbc0dd057a13ec17d86a9036d13ee030831f138a07647ae8f1b0406487a0dbc15f1272130c11381b723de239a261c9390986147c68688e6898747bc876877e83530aec06e81a926f216a415e84fb098515160068d1089f716a46d182fa89f33d846b182311fb5130e87382250f4906a606e85a905f61aac2d482fb24f6198c32f84c300e202a4867809d01ae003c0d48ea909f1130e93d84c309ef280c28c44c3863e271481b40dd85f603742d182bb2521037615d829909861d1406e84f689870aec26144f9863e0a6c94444c389ee130c9bc8f45057a151414c84f909f60f8c3bf81f11b951526112877e89f70c7c27d93528a8b3d149bc835d250a0c7c23a90e108aa076421a85010276239c0458d611271150e02286a90aa603ba2a0c09d238113de15d84f68a070c7c28145199f96328c354925e89ef0af426182fb2dda158c23d85a3063e0a6427b96511c4e13e4281d29d09f75e44045904f2ec640cc1bd81031cd113e614d831f107227147ee8f630462359227bc2fb0ac6168c14c86a92dda0abc2b0925f0cca587435284f7130a328a27bc29b063e20e44e28fdd1ec608ac7ca44c389860bec15d927b0b4613ce25e86892dda12fc038809d0136226a261c4c305f5138e25e877e898f474c95d44c3897a49ec2ac93790b4612fe14c877e897b5dacb218d42896f268c0e48afe809b01340298d52895b07649c88f0e833712b4021820503363bc2256c2a505860814103819b22e912ae2d58dcc8947389c1c692df02b10ef6aca863b17850eee6c5843487670a9434783bb07660a941de426b9b5a20d41c8826b1d7e09ac6d88e208337199429b869b17b6066c012449d8d6a53e4a32862b21b50b2ebc982ca87371a6c1cd4495868e5222235d1590fa60d6c2394465a252565428544618a6a3a049fa856100424b52183c2ad060d0c56a82831488bf4adc19b838b067212d2229d60d0d9d10de64c9551086e324a21fc6e90b6d10de2969144886319fca11962126a9070e84485bf220a34c20b1d2a30386058a213cccd1995109629a88368813176c2f684088823176c204d30b2971101e26d851125524e521fed4ad23910fce2f690de87e307a4ae743eb8d1e007cae7945487cf14ec7a4925c87bf0d641b08bda85b71a6416d4113822632d21ecc4d12d0d0f462d78f4c87931a6499b43bb854a0eec1dec2c318de56043f892ef05d602b409c43b38766044c3da91132b010eeeb8d83b3876655dc742958087670bac17496f91acd0e9681a843486a319bc1a58350873b364471e82591c8d0d066fd8365068210d4821439b855a574a1c7c0b30c0a4f9ca5043838a0225cc21a834120c10de604f83b3084e5f121bac5292b0a580477c434f8cde175c1a7437386925eba1b6d14325490da620d8f3a86af1ad4adc4353a74e505a1a7c6830bda0d3a1a8c4650ca619543e8854e869f136c8154341976a320c5f58bce867b496441b92e52c924fb40dd8dc086532b846494315a27e5f1208ac1152ced0c1e22d97a086071df49024301ad7e15d438142df815a02bc31342db81620a2c99d42cb86465c3215bc53b173509e606c81f284ef370cb3942378cea1d3a0e7c3b92cc9067e257816a802b1a7c00a819f046e073c16582b6846f1a7c00a819f15be08dc34f8015148619ec16f41cf833e030c13c853b0d3e005411b827725ca4a0c11d8a710d42201c3b48b751546552424e830714be05c40e742b78d3e005411b8277018609e429d88370bc6067c1d08b74833f067c06182790a7609dc8dc869f002a08dc2a38ee705b60adc572963514c24c0ca80870f217654ba16dc19f22a6201c11b82da833f030c13c853b0d3e005413b8547106e0ae42f1845108ae1fa4a9a88ed0696067a16fcb7513722d342eb92b484f31a7c00a8279150a1a8440387cb06050b6e3378a35147e28944bf85d70f7509e613c86b50d3e005411b8a8504ee151c7a986b5150a030c1dc804f0cca4964b2484d503761c3c16d8a9726925e4213cc2790d6a1a7c00a8237150a1a8440387cb0a8e169caf083010532030c18f8e2926060b7c7ed84c5060b0a545a4427984ee030c11b869f002a013c33292830d3a58742938299150a1a8440387cb0a8e169c13c86c50a960d0c9ab877d2ae50c0e67f8b6a846f0c140618277060614ec5cd831528921a7c00a8329169a0b2c35c82368653512413c43158a7617fc21680bf0c810c0e18a869f002a2a1435088070f960c0a18cd02d0ace3e4a181c69f002a2a1418143158a8e1a7c2d58277018610b4a0497812f8e067ca1c91292ab21e0a182c69f002a030c13b83b92cee2a141dc85470d3e59dc2d597c70d42201c3e583038bbe080c67f86bd13624d245a8430199fe28ea16fc67b0d42201483b89b913265acc16ec53b056d0b6ebb495890eb10b2e326864b0cf629ec4c885df09960eea163c451057320dc92c85e319010ade8a988070ed22004805958a8557114489042a7972e562a090c0030242) (ReplayFast.packedGroup 6 0x3a040a740958a6a0d8c2b0931f0006157411e96a70e8a398c18f8e0d0a4a5f4c05f8401071e074c17d809486c7569470c41eb83d6091e123947724350d6e0448cef03321cdc3ad42b98a76292a124c4db2565086e6ce82b8830f4f2404693d31f59046e88c861681fb4404462864d01fa046c34c853327d21584b8283aa8237193488080fd00260af4a35836325864de400f85390aba046c2d6413193f20dec4e5411ba6a24a1423a8187023631d40ec89730a0200a47988e6f1aee0524495411b8c7602641248dca81fb4404933811b203215842ae91a906b611c4b9b90530b5a54e407e84ad043643b4098464da2020b041028207118a4b0a325c08919490eae94281c3002643841c142498756092485e80ad02721bfa083c2bd020d15ae33b8a7f0ad5191669b8d5a8c63168c93d462d8a520c6a315c4892cbd1896064972f1fde35f41188f708c47398c7fe46219596009c46246018cee180230ece631e11186e4cb85008c33168499f46178c8601b42ae46158806200a309c5ad0b5618ec2ac88ce8c1f0a54583457f83d20b54690911d121e028c2bf85751382597c33543dfa112534a1aac59f06a90d86465800286ab1a3c9cf853306c20f7c3358e8706aa4e4a116ce411a1208b4722425d84ba252a1ddc3bb128d183607b86fe8c172f6c40a4001a5fa0002130c6b50cde0982303c5350772115ca8a46058cfe179ca3146038c4a01c2300c6850cfa2a2a2fec66d0b3a0cdc5c29156851315ec14492ee8bf7136c9e59416896312c4b164085810a0e761ce8e3a8beb3c8c69483951e5509667ac8fd504b237c22e7c01d21f627022a7c1190a9e11d22e4c5db297116fe85286b28b6f1a2ca3642c98d020b24a9887e68b6b0bd48c585768b4f2c0c580806115f6213c29482031612177c8424597a14629dc03845938576000a2c7c013063a162e17a85768b0b0c3c38845798bbe52e2192c68b28161684192457785f203622afc58f24ad0c9619280d90d59153e330928682cb19a433081648803034c90443378d42454c33b8bc6824f049c49542799fa23ec41278dec80cf100404186430c7a1be42068c1f0ab61574893833107864f0c13c8d0f0a9e0cdc2758d972dba0b0415d8e571daa30ac78980671ab109e625882790a41153e8768520880310042a4d3e528e25182200c4012392449c29a933d250a0b04918433f867e3114344801289330f042b09119241619021e0d19300da190219fc3c106620cfc2ad85a300250f061e194a5081a1b82135cbc517a617cc5e541379ff204dc1e09189103e09ac7ae82d504563e421e7c69b09310f060a091fb1fb10eee4d881c916a104de0a08071219e46a404d800d026e09ae74d81431cb509764da81c916a9095e12b801304ba593c3448061063a0be406c926b261e2374135431da15a004a135c9e710b224cc4ad89431a4e252a12bc01304ba593c28c83bb11ba09ac12b90ac84d71a24b31923900c2050401a9651219e01c49bc83ed001a004404d831d01a60f0409b8d430af209ac4d28d891b36050c1e743bb8026050406c90ac84bb168412e4257855e0504009964f0d12146406c806124d64c3c91c88dd03b2239c12b914b003e00342a290471cc215cc9e083bb1945146693d801283870bd4933414f8386053a243c4871005140e98c91e30c7913ee0f5824525ba51ccac944f78bb6131e208900b2101115611d948c87cb42fc7138f4507c90c7604e809b0639110634686b0875f15e496f435f8d361a542854315852a2cb2107c295129506de7e596db21c5036615d80d882770a5459d40d985f6036434586ab055e036417d82bd21de1a2c0db81f12e4a15d4335813b062a53041078071219e02749bf420f85320764473820e862b350cb8c9406841f0c7c18a413b85f6036434581b70aea19ac15e83e70b025c940f890ef0532167c09d815f041e11ec1af8d432e324daa1afd28518ea0f8c6e543158116556a107c20f1e32350c89992ca841f1104643831f06be0c541d7808b253a15148d883e3001e088405691ef0302083a1d7d5af063e258cbc888932ec50c5618f831486bf0c7c28e9681264a0d946518315938a258c49c41b785f603648778299036e00d403890cf013a0eba107c9631b5624520dbd0ef097d04ee686979681b3036405080a3063a006409d800b219e006c112809703aa0af4473883e81b30aec06c40dd9e3e3c8c1c98d2881b30c5406c91a926f211ea06cc0d903b20c5406e82bd08f64a141f1847508aa04ec0c38a4483531a248cb40dd81b2076418a81b705f606a406e82bd08f64a147a287830d52131c1af847508aa1f4c09d84f726f61cb44738501063e083a27bccf32e4a1902263c47b1e8a1e0c0ec9655234a04ec11288e7098d083e0458d6081b30c5417d81a901ba0364216820f234a089415e8da3077b18ec3bf420f857a11ea06cd4bd0a4a027406c820e862b0c5401a8071219e027406a83af801e09146e54315857a06dc17d81a901ba0c540ec82af09460ef41d785450276239c27b83dd09f61aac93d86612d6a3c3227dc2fb0d5218ec8d8800f0a9113de17d87830d5246c40078225098f131c3bf84e3a25218dc9648d42898f0c7c0459352875f0ebc17d43bd83520bec06e81b7057a128c1578365075f13dc1de84e30a050c5615e81b705f606a406e84c3055e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ffc05f863f0e56043489d92090ac5043629b865f0cca18942ab82bb040e438c30580c3161102fe051931f00760284004853927fe091c2788b9f0866025413f80bf236a052c15d85632232311a051c43301424c7c277803b001213b42ae81eb014618fc05f91b50576052a051c55d0e563bc415d846080131a5ca1e853327d2167403380a324d6572c00440a3808e14cc1b3926d293255ac2e740a18076019ca5d80a1263e13bc82580a303fe18fc320819f1189028e03e801d00161674a1e826306ce59d406140a1814a02842858013014a0284318850a812b025405080a50146142c3188095014a028408680a3812a028c05080190036178c01d931f09de412c31f859d044605cc0018621056a0aecb5f881d004d05ce48489130be6243204ac09501fb015c29240958bc6025405f80fd0c762e0c894842b08662ee48b8814b00ce00eca5d82bb27d22da40ad82ff1b75052e033803b29765eb40b9410d8026142a07ec5a32316500c086912922dd02fe001803b0d3e56540619129017e15540098ef10a1502fe01d80c301fa44a4001863d017e45bc121954a81fb1674299957d2e5102b64ef8a1f13f20f5450340958bc6190420a863f0b3a168c75c80670076135402b80132f5a02440bf80ad038206fc2788e27033e2da4135816b06f606d407e9475057a052c41a81850129067e0da800282ff178c320863f0b46004c215803b0a1605fc00180c30aaa3bc20bfc5e30c822e7c31f85a3002610ac2858eb900ce167401d805704d6067c0bf8287036a07448518597039907462d1859d03a20af49358e81044a1e2416a88e7129907460098b911ff2154c73182a5020906d62d183c1029d067e2ce85a3212a053c0ad417f8076178c31f86410b46004c2ce8eb916d209ac0cf81278c7e168c0338641173e004c215850b1d72167404897ad0076015c0bf8acb06be090cb2881b505a2552c15e88e7024d06d614683cf09121a920bfc63f00ce168c009803b063e0bec14692f5057605fa0cfc5e31f16159c7e6819f227608ac423419f8c262e420b5c3ab18b502fe27a9629173d019e9308057817e019c2ac81b500ae019c05f927903a600ec0a7c63b0ab215542ce801305760ad416095af08f607445c88e2723c652dc48780c3063e3e2c731814e80af074c00980bf00ce074c0b5859d0c82015c01d81ff040a081c23595af03a2019c32080bf24f2156415d82b510fa0ebc20b848d0a3905ae28e81d30026067c03380bf24f21674aca91290aaa142c8f482bb056a0b04adb816b0c561244335419f83c602fc93c904b23d2444415d82c1033e12ea0f1c067017e00ec2ac9279050656548e181d327c60cfc73b91e90e3256bc65181d196122de42fe406780ce146c6cb904b0c85019e01d923d0a3a078c03381d1227200ec446426390f6243446f826311f507460338e15236a18fa0b9ca29202a05cc5774067817e1474200844d06c60c8492a81d1007648f40f1918700ce0b04ac991fd145237bc8108e571daa4e8c0c7899488030c8401d81d308021b84230c0c30c45100628e83211c2a02fc31c913b17da443a1b1c0bf1c2a466c19081d303aa06c400982b5058257948f4863f00ae5c3c0458ffc86430aec05f41e3aeaa08f20e9c5a302a7462c08386b2817f02fcb9985a32316197c3568107ac7615da05fc10727d2000c00980bf03a2054c28e93d91612074c20784a483a74f84200935282a702fc0e893e9007610b428d83630eb2054c0add1e3213611820a9c03b085a000ca3780bf0a36041c9f48b690026054c0ad82f309360c7c3bc8c5b18c254448914153800602fc46293e91612041c0e981532146482401b928a82a710ac0e981d10166004c5c88ff9244a536414386130c7d041e0018013017e4fa473181e305e6499c0a9806b104a0c840838b091e2e18ecacd443f8a5a174c21f8568894b55d42828461867615821d5c52d07322f9c63095110ba617cc9ad43998cfa1a0c630438f96de2d2c5bb8b1d0a5a17cc2524363a7ca51c429b8560847b15247df40bfa3d202fa113cfd51eb208c46ad41ff8146029431340bf817e190475c91ef03aa06cc0d880fd885a000cb2893e903fe0bec07e8e8104461dfa07ecd8f01f907fe00181ff054a571417392770ac2088c07e949883ff089c46740bfa7d2004c02bc03b2b5a0b7c0ea403b807610b402b80bf2f0219040ff8a4d0ab20fa42e08dca83ff015c01d85350ac206d68c397d0817f015c01d8535085a38348764057a4c200ee02b8207007502569f889f113f2277c0988398807714d42b080570076025470c800f2b9e1dfa02bc05721323ffc8514057817e02542d18e1900ae004c58489a3066e20243368eb515ee060e26885e10fed02660018b0880af025470c80bf036a147431a823d00ae14d4b12838d03fe02640c141ff871a55a49ae836703fd06d611e80bf012a386402b85352c4a0e3428d81b5260e328c28585591e2e0af49428460847b025470c80bf0a4a18d4b0d92fb00ae14d4b12838d03fe15643bf41ff8a6a060e2b082bb172102fe91880672541025604a8535017d025603385350b96496c31b92dd2461015e04a8057232607fa02bc0950a6a0d8c1f8956d00ce081402b82bb19e1053ebef8d4e812b053c29a85610aba025431a80992ad2504a0a7c5350ac20a949b293670306) (ReplayFast.packedGroup 6 0x15c05085fb0a221f043d896110bc602b45a5842516dd02b62f180ad117a4e345a38355147902b6212855f1689023e03f84db0cfe11f4047882929621b34a5985e316122c142af8b02811f1ec4b088063010601fc26584db0cfe023c49c945d039209243df90770d9a178c57e84251609023e3648b0905ee2712041c4cb0d6a1b44414882f0f8a51740fb841f1272182457c85db1b7d018e03184cb162a2bdc080866f083e0d5a031c083099611f40318af7083e02842fd80ad1631020e58e807f8996136c24e406395ee015c58b402f883e1442016c07f0b16462c4668d4b242a3f7c201858b0d1a11f417a82f9005a3d2c15f82b1005e393c8f38f7d0c2a478c24384170916167c7f48fed1d260ffc13a81ab028a038404780630696215c89a407fa32a2334357868b1c4e48546a5402f8b02243a002d01d08fa0b1403f808100fa020c7728fc51c0e001475682d505a23e8c81b953d03ca06940178e7101c6063c177817b062e16c42d987270d921d0c0ff8565043100be80e847d000a3ab416a802e800b01f470380811f8a40740028e7104a60afc7b6402f857e11b2002c2c500fe3b94094871b0dda1c5437e80e70106417403e8e0701023f1480e818f005e02f400290632a7a0b3c7d186e704320cb4195856520ae426c824423d8cde44b211bc5db1a4d07461cf84e103a1021e04381cb032d089e9a785c882fb175c1a48368824f0c5414c8af9165a05f4093841508362c3418188cc824f2cb42ed8315053214d411b859f16520fc40938f7b042628c417a8fce824f2cb42ed8315046e167c14c8227161a14d41f88b29040e081457c88a70576465477392f3076e2c841f5837b024e28c2113c31505320f2cb3e8226846f004c59782371661089e4d380891bc107d6330844f0b161aba0f9cb650b15015e20f867f09b6015a0f5c5a30a6a583a0cdd4e30335067e337819e81bf17fc06f41e3ae4a2fb20bfc4d102fd074626091dc839b14fc85341c18cee0e620dac8d70b9906be30896fc814f19a405341a980fe22620cac0eb0329067e2e885f683131ae47fa4185af5a06220bfc5e107b505f60238d7482e7465417b85250a3e526c84c9475001a06fc09f416b8d1616d43564167ab56496a0aec2991f91056e8ca83b2829f167415b414b8a52175c2f68829105620b43e587cd0de65f647c283910c5d049e1098f7882230a647f140df8a76168406f410d80ca553c69f4107ae0e0a8453a40fd8772516a05fcd1505a2397a05cce951a9a051472840ad8bc6157a051cea312a213a405184b9096a06bc3309196814713a405194070025028e274840d014602b404d81a9002502b66dc84e903e605f43cc9646814713a4afd80128143179c2fd40958a5631ca033c3cb04f9015e20386c507e500ee2f38db48013028c2d180130012015c056810d0076025405185a30b3a2da459e837b161100ee05185a300ce02549f8803b0b3a2da41cc94a7017251bc58e8b77014230fc24a8c5a814314b41cc94a70be602842b4853d0fae19c43c840b98146168c033809527e200eca53859d16d22f2c5c38b9304d614b42e986710f7a15a2051c0bf0012019c05184b509d2002403380a3017e02e401096b48173015c00480bf240e019c05184b5017203f4219814b2bb613ac2738127082a0e1c25d92b902e20254475810d020e04448714107820e03fc47381671271041e5bc81070686158c2ad81fd0cbe1aac5c389cb011233f41ad414ba2765cf209ec8e7057a59ca093cbed1c6618fa086c067001200ec09e410795ee442c4d140bfa76e02fa05cc0670012028c05c93e9056a4af205cc0670012028c04a803b020e10542a49207096a12ec26a81710172197c347855b16d20d0c08680ff250a044686b96b4821b04348858a1f1396288c21889f8821b304c5c38c1908622f9a05cc00900ce00ec083813d0171041e00480570076148427390a08173019c01d80090146152411e84bb09d64834b5a84af2de60034ae440a388a249b204ac0570a3e019c01d80090186299c05c943d012a028c35b866d09aa139462b86a1100e201483b95632e7258cc4ec40bf80ce015c01d94a527ca148205cc0670006155c2ac80950012435c93692932d69025603380030d3e002422880130e320b048a4901f24fe156404a40a38076019c051813d0011028e00480670076028c53380c2815b139428f40a380ce00ec4f295af271e00ec033957a814319f42f9843e812b015c15d82c11ab23c4c6f78e570222052405c4091ab321572004c00900ae147a004c09121de02442d18009014200ec04a81071105025623280a305be18fa048c0130076019c04a800909aa02442ce8b6902d60e3c2258b4a81230024a82806708ca024404a80a109aa015c01d863f0146190c0dd82df082a4fa4a1e8343015a0aec1608d84814754148b78aae812b1a7c009803b00ce000c04a81eb00121194321967d05764d1a04ac009007616740fa84650146025432040a380ce00ec34f81f500125414001913b029d025616f84128013015c29280670076028c31a81b50142002404a80a3017e18d431d82270142019c001800902b6028c31a84330c7602442788b9f024e0a046e540bf8c7618d421980670122594484a913b0932383c0ae8258814710cc050931f09de00ec00484ed012a028c29b85390712)) (q (ReplayFast.packedGroup 6 0x49043a9875b0faa1cdc0cc84c509a222bc0a188a12546114494285b929be08fc08b88ba834b230c00481a321de22d445b836f29c233fa047c157108a219403b8075099606643998721011e22720d1c1a1114a230c2ea85df0bc222ec45a81eb1141068644e886500ee01d40ab88450206133c0cc872f0e661e84461807b0f5e4884457934511562b3c4598721011d055e0d0887f00ee004c46381570e5e1d9c3f9888a82af219403b8075034622cc0ab80ff0232066426788a482af068443f88c305f21abc34588b70426198c00988c700ea0b0c18f8157121e373c8c381728347004c46388c305f2068443f80791116055cac5876f10621b448ca88aa83430bdc46141878cde4bb20c2c07b00ea1344924417b80f601e42ea85bb0c8e1b1a0abc30f1115051641b88ae828722bc46380a3116504a60098b3080cf00540338143002604a42ef82a504064e0c50e8699260a5aac9dd852712d9019e8a988070f96177c33a86b51c52050c094854700ce2694a24941f1102577c4d94143ad620992094c2030a8e04a42ef93050996004cb5881210286201c3e58ea70a9a149ca248b59058e2d4a0a1ca010d4104a62ef8015260a132c26296b12706531409486a10ce65d24328412989965ac42ef88070f961534293944916a250040d0406780ce07f409485dd052e04a44d6806703fa177426493048253004c09486b516c504a62f083cb17ee19b43c888070026454c5b14117a8820ee49404101863e1872073c45b055a5b9c1cd40e580fa02049a340cb8d2e116205ed5070482318205ac30f042902ae2ac9150814301c4867809f2d99023e0e4944c810f1ad4204407f8b5e16ac2ff8f3880c755345598e1317590186295831a805308fc1d1835d022e4a8c0c340138b1e004c18e82f5261e004caf7802880a34de48a485608053004c88090ad01b249ec014868903b2014425e85a900fe018403182b122921554050808e80c7004c01481d900a201fc03180ab24f616a488084f280c700a40099101097a42b406c8063089e021c23b82bf097d02ae014801324f616a488090ad01b25eac0099101215a49ec34493790aa6150c047c8e701ca452a03fc0511272023c055807f128502ae01481d90532083c78240a180261a241d49166811f00a4009927b0b52440485680d90d12018c2279709086a021c93a8ca305660ea425340878052004c93d85a9220242b406c97ab0aa60954a40407f9272004c49e86712d6200a412e86890532083c668823680c3004c8568029057e46a425f4051802642b488080d924f600a4344859f24720184028808703b2036415f82b1229249ac8a8807f29e647e421e809d1a4234a4782822f1ded01fe12e921f0bae07f4b58835112790146009927b0b3e018485681d92202036423e80290d12019415e82570562452403f88e704ba452cac8801f0032003422d8c3d208e39842bf90c5245a4ec4bb38d3d194635b46bd90a91ad2346c02883810bd617a405a80770ddd021e15e825680ff004c93d859f220242b406c8689057e0ac48a488e72296116c61e90c501b900a6009831d05f20bd428c80d9005213bc55488268053004c28c831d05ea138c009831d05ea14642d084bd00fe0be40ec80870efe004c18e82f505f2146406c85a10d121df48d488dd030a00a2043c013063a0be434481d905ea14642d084bd00fe021c04780172ca21df48679307001e2ea46d9408f8026146418e82f509c5021e009831d05f22454009831d05f21a2417a85190b4212f403f80870286138c3bf96510efa433c983800f001a2ea48a58e911b42094c745408780260c7417c82f50a32168425e807f010e0a3c10b8e3f0456390a043c013063a0bd428c808709c6393a043c2bd0639020e3378e8280ff0aec18e4063a6f246a493a40579d5a40740ab8e70805f136c35a802f045200bc1e585d9083a018c2f885ef0a1a11f433f84db0996015c31486c900fe140488b849f010607240e581c7010e54742848cdd037606fc1878cb7034632c2043c40b081e3394671807b00a60cb4750408388fa1b24286807f0a02127c01783cb0c52445c32485d9083a018c2f885ef0cfe136c26580570a2a32f43e087c30f7e54b40eb87310f161eac83b840b081e050484390f92d6e3394671831100a60cb41d6878d0f1e1c5c38680870196120a03fc02f0796107428684db0c5210d4673406389b619fc86f40578c521b242d885e72056015c88b8bef19d1015e676843b19cd00be017807f0996136c33f86b500ae19bc2eb823d205607e43e085e728ba2dbc4a482f71479015e017808309962c0420f80a116b900be01780630996136c33f847d011e015c29d81af0d1602f433785d7015640aa05ec02f011e015c3458063035e14ec23e808309962c0420f85fb0157178c14e85c70b8a02ac1c383e70b85015e02b808316b619bc2eb81891689023e0178063010618a4364847d0a1a0ee4047804f0cca49649f680ada1525f12047c3b90a7606bc345833d0cd21144992843d2f9e52a2017c06300ae020c03f84cb0d9211f42868b690a7600bc1dc97bb067a178c330866908a24c9420a85fa805f01fc26584db011e1f045b0866f0bae06240178bac811f01fc26586b50f6208f4b088c6c80af020c265834f00ae2c02041c06301060c3c03f86290996136c23e808f083e) (q (ReplayFast.packedGroup 6 0x122cab54049865e212c152804880470044002832f10960a940118049825e04ac5d1804714ed008e002832f004645f47a290bf212200f404f85332f8a5952011c66500220014197884b054a004c099802307120124b5f82d10a2e0114a474049800a004409980232f1a0cbc1c4853b0b0647fc0098665095e5ba412580e680470074197884b054a0294058838520ea088caca877e80230014197800f0036007c008853f208a4a7c1c491e3234a027cbe24011803e0074197884b054a0044011803d091619aa01ed17d015e04e2011c32f10960a9400982f3025e45f47a281772cfd0076197884b054a004c9bc807b00aa55549d240118022050400d832f054a007401183d3071242ec1c34023865e526442582a50026293433591ef2d7a54ac0b2401d827a004600d800f065e212c152801d0712087417682f100220b4a00ec01f0036003c197884b054a004c0bb82f122d20bac02c821d05ea0e2c4a6936700060daa008c01f0036003c197884b054a0e241c3821d25ae2b2c176836b05ea253456b8002800b001419d8011054a0074011917500420ce44c3838d01620914002802300420a9400e83390022261c19d9175071a027c03d8e271f9601cc002802106760044152801d004600f48ba8339130e0e340578049027202c4111881d013e01ec1f78e2725be479c34782c5039616ac004856103ba0afc0c09595011a232446682772e3e05e473980bb04da5b2a024c00506760044152801d004645d40108339130e0e3404f807b1c4e479c17989070946072a01ec00506760ce40088021003a008c152801322ea261c0bb838c800b00f40028049082e02a416882cf058a034404d80af036601ec1c388c908fa0af400980c52b2e2332068c03d000a012405482d110960a9406880d525ee125a06ac0d1007a0014024801301525afc17a845b01aa16bc46593c681ab001406a80a8818b01cc134817929e6239c062822f226e35cc1fa8d7a81ab004c9ec40d18152004cab88386815300f4179884b054a03441c3838b015202bc0db85810ae64732068c005007a0bd4179804901a202cc05283850b5616b4121800907a653cc46580032721034603d809f0167002c1c4404985ea0bcc7e5914906ee01ec06a91a92a9e11ec321978b0a4a04841a0400590960a9484891e3009203a40058005043e5a64245956b0b1214ec352828c80170a94862858109165a62002c0e9009203448f1909108060a94005843d000a02cc31f81350b1a5a62005d09123c603440098403009203a4152800b282602cc07c813509e25a6485a858d1e9243342e380e68017006c040800b00fa45fc6e6820900124dcc21c40e98092100c8f1909101a20a949fe82992dea47d410f863b01d25a6424784af25d6004c073c5b32a8e54f457840498026565c01e82bb080603440738da900265afc024803d059e478c0eb9091054a04940dc89c081cf00f406880e705e6075c83d8113057e05ea089c0d100265afc01e80e705e641ec02482cf23c6075c848884b054a05ec08980ef037315cc0644049807a034407381d700920aec01e417b85a20bcc52240e781ce06e41e34159938214cc10440e7a23e075c0099091059e3cbcb5f8307004a00fc3bf40d1a3c64244152801301ce034409995552d31034604b91e321220a9400980d1004a261c245955502c9034601e82bb01a2075c024803c81cf034404b81d723c6424401e82a5043a161c4e082bb00930af4024403d9096004c0ac909123c605ecaaa80131096478c848817b2d7e039c15281e5281e0754245908f007e00f493341e5a3c6160480e41d59096478c848817b00265afc152940f0eea308c8c881bd0916458c30a863f03aa147c1d241d781ae01ea0acc84b0026056403d809f07120e1caaa817b854a49dc0bd82e882b30a94009890703ae056486285730b02307447c81bd09160b6c1914159882e05641c441d7a202241c42582a5002616b42d78533257a1604a2a8c1d05325afc638836123ad072e347857d0b59071ebee8b748377004c18f41ab83ea11ca0d2d2792001068e4a081c916810686179901c833319140cbd29f24b5043610982c506fe04320c2c0db234d05ee24596e682af47dc7c641459a7e35bc2b38d7c828704846fd41179442287c2f38a22811f0a54263407ba276165a03cc4dd0bf2012a03bc4cb038e137c289407580e6119c22484470e0901ce047807500f201cc45f85db0026231c14a9153100e1d5412f81fd040601da039c07310c901de00188b480e7004c4638117011e01cc03b807b028622d40018009040a081c0fe88b3099605142ea88bb0a6a1a9c40387b10952086c4574145811e1ad4336807500f24fe20a1c5df011e004c4639153100e1d541b74117811e04840fe88a10cda01dc03d807500f25c1ca0286b50d721adc64f8cad118e22bc45d83bf09622922047c07700f601d44328157108a06844528013118e1ad404788bf034606940ec88b3099607240cb87350e5e1ce43ef87af0d8e05ec2548cbb1966328445d88af077212cc80f408f811e03fc0d088a510ca49043ad8797022e22d444e818524d2228208bc8650026231c03d807924821d4c3ea85b911761d743fa87570f8e176c35a8203030e15342bc8261098a149c2f181451141023e0d088a510ca01dc03d807500f2023c45981a5117e) (ReplayFast.packedGroup 6 0x1ec0aa8031013a0c8c6a88c1d08e90066008801705e600643be807b2416055404e88f30047434413c4019802e0bccab2801906b2024c00882a520fa1a3c19a833305c60cc40118005009a04ac74f804123320b049509593202a40446ac8ed51ffa37bc72b8fb507ee02dc0c787248083004400b82a505e6006483e868f05ca008c002928f0c263c5a00cc011002e0bcc011812b000a0064479926f000657c48808f17118a0f8c5e095f70039008e179812b054a004c34c8533257a41f42db801911e6000c05388c509f900662ac80231195005e00c8017000a1a64008937900820b549c28559000614cc15292bd0b3a0bd414c91d7009206fcbcb97cf1fc1012602480f509125e3c9c88f0480935ec40d880f5008b1224bcb40418a661a6415292bd20fa03dc02082c30ab208144658833050a01f48259346808311c47004023a096039200cc0170d32004400282a500260064011804124ce0114075971508e219ac18089868083004400b80190d320a9417a85af008215c404080a5015e0124aca8641085259541b2926b02710206002801700320bd42d782a50d3241f402085710a764de404083c328e219048f49261007a17d2040c0050022005c00c802305ea16bc152869905aa41f49bc8081077a5d0a040c0410cca42aa020c0170d32001400882d500320bd42d7802326f2166c31b877e80470aec0238699054a02ac0fd94470411006680e8017000a004416a859500324de43c186392c79006600b800500224de434c901d05aa3dbc33282d5053248ac0644017802e00642d4802305ea11041d94023802e00642d493790022008c01287a50576005c00c961e804b0a9416a89bf0585008e00b8019057a587a00cc01726f20064008802305aa0a6401285570191009600b8019251a008e00b901d003344042d64017802e008c00c85590b46002400181d927220af47874023802e4de400980050022008c1528783004a10b40ca966f234a1a6c020402580260014008937900460a9401282d9203900960ec88d108e24de43c1801320fa19aca2083dd2cca425c9d88f331af2419c8b6806512c1008e0758045001204743c1847106ba531c09c869b09261014aa18507012e058a00bd3790022001400b963b004600240ec8025040a020461584af07c6361427d93ff1362055c9a34081840a155c9bc82a505b20b54ad99075209655ca012c1d9054a0b0c00182d5272234aa011c0172c764de40088005004600941b28081085a1e0a040d7b1007a3cca012c0110046005c002926b01e64de40098783250a06141f18025212e543c7834025acd65e5a011d01d002f005c00cc5ab05ea056a00bd3790022001415285590006168c00482c32f624e4416a85f51a521054680401180224de400c82f50046009400b85ab0b5a000c004894d03b20af44734041a0fa0102024c53f066a01068c79714802f006415e802500320bd40089379000a0a94009801723d2565caca904b22520a64b4c8e330b3a17d4292803d80924e4200bc03d00461a64012801905ea00449bc800500260104167955520f6005c4a68d0323ae3ef40918084802f004caaa907b2d7e000c09085af00aa012400b4055a81a2e348a7404980ce487a020c03d00460a941e29698807b008c1528699004a006417a801126f20014009807d0082293408583e30136027caaa80cf2d3208742bd85750c8245d474385af2f32000c9c885f4804b008c00c801126f200141528013004a1a640e6907d009200f4b4c8f4900aa373452683e31a2a190c107824d1fc60e547f3405580224de401182a5003200940028013007a5a6410f93fd0f0501260228267231e020403e904b1b9900f6167803c804b008c00c8011004a0b3c0099379007b55548da80c8804b001400893790f06008c15283e30032009417892fb04f63732012c2d72715008e15d801980220a9400980190d32503c175821d2d7e008c83e82c3008a463c07780250a661512011c21d0d320a9402c802301564072011d5eb18dd006600882a500320bac347802323324072011d379203a16ac2d68003001225340ec9672803300449bc8013203a44042d5919900062534aaa907b2ce5004600980192aaa01ec17980110d321a3cacb810b003a008c160952080470bcc6ac8f5704623f4a00ec2f32332566a00cc0110d321a3c17982e725f606848cc88f31eaa3ec4aa9825323aa37b2008d16905e60a94176828700265554a95807b02d900161528013000a0cbc425801d0022008c00c82f322d20bb4b5f828709fa570200cc0230022001400e832f10960a940098019007a5afc83a8025008a523c16795970efd00f6002832f00260a944258011004600f4024838900320bc417580b30b0e509c10f96e726ca369c909805520e202040d44055865e0e241338041012209141b285c711ea4ff46e6403d80320cbc42582a5002645f485f9467235642445d180b1015e05dc0238041008a0bc40e183d3219218f4290875907d204841c14019865e212c15280130032003401e917d1e8a42fca3391ab0162027c057817705e2161c86496eb275a0dac133825b2b26039a01ec32f10960a94009803d009302c40bb83852abd00f622d832f003a3ddc006801910960a9400983892f1a5b9c1789555236a0564064402380220014197884b054a008c0249557007a)))) (q (q (ReplayFast.packedGroup 6 0xc201ecb71147a0c3c54e4031a7220402016c005002600b45948a3100622cb459880b5152100b60168b2f007a0054593403d80262cc40168b2f006228c433d8b2d0d42203437980c30a76000c093829503fa17248b085e30416059a016c1291a762c9c01e8b2b0a7600c459686b515f2175c0418299062a080c0be8b0d011e00b42f1883714c100b61018031062a2cb457c85c90ee61fbc1a1874904720174016403d80622cb42f382272d0900c6009802380622cbc598802316522a444088005146100c601e8030807f0a8c164403d80462ca42d1800514625a441098f8b05f224f40868af880632c9c0118b2900262cc467f87c90ebe001451885851521009600280148047008c0048b2721de2cbc0098b310cea507c595800b80160052011d0ef000a008c5938b2f0b3a0adc061402380ce2cba003c073000d007603983a6803701cc3824011852a2dd2002c0050022008c00d80670b262c0200dc00500362bec01186790016004417a8017054a004c00c8699003a2c1c2d7860f17921ddc00185330bc6081c10280310b365c745d190c502ee183200ec00500120072011c01105ea0014584401b800a006c00ecb010016004417a801316162c2452c8b048037004417a800501320074299800500350076002801105ea005c2d58b090006001400b801105ea16ac2aa801b913e3bc2005c0110576004417a8017000a002c04c85aa8017002c002801105ea005c34c81150035002e002801105ea005c005801b813216ba005c01b0d36007400b80131f7a002caaa959700f61dfa00dc69b000a0044179893905ea005c2d5801900065bb40a685350036076470089cb283a2e4a00ec01105ea005c00e82891e92586c03f401d800a004417a80171e92026403f4011804600740088f492aa5008e00e80111e92499c8ea8f551f62094c6f6401d8022440400b8005003a011c01f82070b5616bc34c85811f7a009458497d10045007600881e9002e0a240029101002600742d592f904464bec2aa809d0b8e02347db95c7161500c60fe820b22f22c242ce860f22c22c2a00ec011000a005c0fe801d15f6082c88091790b3a183c1198b090e9a19e470d401d8022007414382e1000a004caaa952b00f605b4b398938803b001444f80310d3600448808017054a49dc3c48135026646a40c08f49007a007414c959523aa077c719863726ca4d9c2e388f5189238040908063079a277a00ec0111e9200145468d19003a08c479e8f4f05fa3b0a01ec0432a9645e2018c005113e0a94161819b18de0a940088f49058607a434d9101002e0164aa585ab298a43f403f8575004a4d949e44011a202005c00282a50026004434d8acb07360ba4b5f80310586552c7c495972aaa2c042d7807f20f60094584805500cd00c615280110d360ba456591a900260b04acb88ce80230a9400b910100220064a07869905d206f4009959702ee5554926832300f60a2c46797b9257a16bc03f914f004900460028afb2202004c5848b0b000a19e435088050f4e2bfc33c8f8b054a519499684db06120ba41738699023e00442b3848480470014024401d9d923e9c17e8fc8802f001400b801d0576008a00bc023000a0684018803d0082005a024c06716010106bc091e9054a004ca0497c7281a0aec1dc85bd2b2e0414232403dac7600145848005004607f40d0803d00122c045c094ed260a2de40a887e4807b24e40ec84b71e6500c600281a100620024011801783b2452449c8017057e543a018d63b004607f400280131602281458480310f6648a2018d22f179900960028b01140a07f4012930516110096a62800516f21f94ba492db0d32169a011d63b000a068401180250532183c01880c92f1604845844031857a00140d0893905aa2c24090978b0171009601182bd000a068449c80251cfa0f2458083df16120484bc5803105aa34540ec91e92f0100c609082bd019208b48f48d2b1a2a02fc00d8149095e10b4a048d3f1a6a34746a386a70bc60784071818b03221ca2012c023057a001401293ff161200140d08eb50026000c090833716025e2c40380c9045a1f2c8f4837d1a56064ca1840258342008c15e80051272003c8678025019247a4695822d029235e2012c1a1219e008c15e800512720b547a480251a2a47a48c284aa804700140d09267003a46a4b628023004b15749f4853927fd008e58082031ead007614c860f1fa5005e49c81d9096e3c4a008cb03000b007400b82f302be00440118d69000a005c17a82f3004a0484032894c804b0aec00b4005802200148718ca3003a005c17a82bb2741008e00b82bd002200148718ca3003a005c17a847b0576345c004842d0285007600b82bb002e0bd417981d90036004400280dd1e3e3c8c0eb83911e55006e9c880030079005e0088005002e2e4200cc5ab001216b200bc07b002e0274036877d0045005e00882a50026499c00b877d00f6075c8d481a502aa0fb404d9555021e149488081210596060493b8c7f18f9005e008800517210046152801705e600640088a7724de46c48808699139d004600c80170022047c1528047003603fc08c91b10d1e1a642d580568037005c00880190062011c1048d51002e0bdc00d82f300220064012812d000a004c0b78f1708ea293406d8c1d2322458ca23801d221d00c609682f30026) (q (ReplayFast.packedGroup 6 0x8141038043004e1a7c0178011002e3e5c2ac8031029e0024a1c80330c6a18ec84c961b00720bec0ec8f8b04e6069c1dd822f033100e63048541048900ce1038205231a00bc15f8119235221f2018c015002e010c34f85ad0062004c01c86a1101a1bcc4038755000607f4023403180262dd451f82dd153d005e00a8043002247240138003040e0814b9b92c2802301b400a8003004e010c009869f00721a84403879f0f6200cc00b8299040e3bd401682050a6a004c017804502b203f4018804d0686156c747830304e64a8400881d10275011629a804f0b5a0ff40264017802a010c001802f0d3e053c00b919928720c0c5c84033802600e40178015005a1a8440686f3100e1e2c3aa806d008600cc0a7800927de1d1402280531f1601ccade4033800607f4021802f0dae00cc0238b1a80e7454c403879f10121ad4336834708ce195c32d818322a6203c3e288050ebe20343ed89b1135a084ca6d830b2895014e0298a2e80db164c00a4045963e00b44dc8b59068e10640bf4015802a011201cc675007101160228a388083078c020406782964e52031c349005d017e00280d880bb106c0174059869600ba029c5e12c6901360268b4b00b200b44d584cf005e014c0098b4d0d6a177c5b6405380a62d0a02cc54f005e016414c8941060a07cc02a80651a9101660f981530b42153c002802f00a6465402a80590356130c78b842d0c764694a768225119d0166017801303b214044d581a31e224e244b44055a29246a49bc817480a701543bd8053169201540298299005e004c5a686b5052a1b5c4d58b110112106c1ec842700af23ac652405580aa031c530405580a601340098b4d16922d2c063802d0ce2021c69d8b4480a701340e98b4a809b001400a804d008a29ca026c04d0c52010c00b8f9700a501360218b49000a28d40228295000607f429a802f00262d3433a866d0d6a1a8440688090e9608e403289ab1282013427b860914c1014e002802f169200240a78a3500262d3400181fd00a6454c40787c5101a1d2c403879f10121a7c4d588ad28922d045a2804d05220a4cb1a807900ee084c1288f8b046a0bec02f8609005a015423380750cae196c0f34055a2a620143af880d0fb619d41cb839321ba15bc2b686cb2ebd014eacf9160809b19b435a81831621011602282c5002a30b458a8a9905461aec16280c30cf6004c5b18e6b10222d6ca928b5f20be08ec13886a0808b0b1400a80c30cf619b40228b3500262d8c026802d0d42110c40388050ed241dc54c8e6b054e1fe2026c2c5002a004c5b18045166a26bc54c8e6b262a251438c8b432e2e0fe2022c045058a0054061867b00262d8c0268b5b20be08ec35088070ed2562c54c404d858a0054009829f16c501161628015135e004c33d8045005a133c5b186b52c150116162869f005e4bd42d7894505f65e2c3b5404183e25a4a01ac31f1a9d00be020804d005e0be4357868b160500be020802f232a013401a8325160500d60028013063e2714307815c805f24e40028013008200bc2c5868d006a0af4157815f138a0c7c4b180572f2e14eca4b4035802600144e2803500a600bc020858b1272001400982bd063e01144b1405382be00ba01ac013000a01042c5868d12720c7c4e28053006a47ec1bb81370d4a36f4781824f1df9014e020858b0d1a224449c80530a4e3cda029c041005e2b3c552802d151a01740028013063e01048c5804d1d6a19c402984450546015408189c7139a272402c85a10d024844845405d808200bc5678afc80ab0a8c3388eb5088a0154340805d0cba071437b9321028d01761518eb50d021ee439b85991345016669d8040805f001402c805d005e080c580405d80260c7c4e280411e9e0be449c81d9096e3bb202cc013161628b44d18aff151a27140178b010996015c0fe804100b22c1c15d861880b33ad42eb8187047a1dbc41494cd25fe562c5cb8b04805f2bfc4d18a2d113e004c58580570082074c2cf853301222c1c546802f09b22bec57e84572dbe50da02bcb03009b013402ac013161501360268053800a28b2026c67d0082084c0268b0103a62c1c2f685c90fde1fac3b187cd20ee536c2b793950cb20dc426a82cd023e11fc24d8afa809b33fc3e4875f0b0a2a32021c005018501060028b090186010c020404b803218f2024d1832479011e2e48ebd2919010e5848005000607f4516867b00862c1c1d090730bc6201cb0d875508a9010e5848005145a004c58580170b3a2c0c4088a8c802f001415b8016808300145c54031805a10843fd8466805718a414c91d709fe0f4200dc01303b5005e00980172d22006c5b58a4304263e8a00dc041006214d4a6a81090bc6472408d80172d221ad433691c9068648c40fe85350012005c00d8a3712fe51940838a33009628bc30395668037005c0098a85239248c40fe853519ea010c886934d0426012c3f48805057e15ac8b08f9b1a7e39140d683130ebe1964297853100a60fec01580c1059a038400d404390022a6a020c031002e5a440e98b692462074c00b8a51148100c600481d30026005c0618b69006219c44db8b5716ee29045b782010fae2352018c01701865a440e98009006200b40e980170026030c5b486010012572c0da850328de2ffc18f8e630632338477484368063005c00981d905f6) (ReplayFast.packedGroup 6 0x4c7422880a32d524a149519665265e43fc1c383e107ba03b4012831f0172058403592fd018e009c00a804d250a4c74997801108a243fcb3292a307ba028c11f80192d520e1c017802500d649841a180230052000c04183cb08c614340558047009e0214072801a802b009c01180290032131402380510896001402282a30106000c00c8015004e067c1a1811908f5008e00881af0032009c063801300561c64011804924c100ae009800501720c7c017801901c65e2c06c80651a9d008e0138005002206bc00c86090e32046411f84750b5e01341c38747098a00ac042401d8a56152c94d87c9073e41dc9389244803719fc29586c50a963dfc3f1836d0f92108c13790770c0a1b3400e84d28033009c00c80c68023004426880528023021c0098027018e004400cd751009a13140294011804e00bc06d80c70d8a070400c8003004610b401d801100f2012c2f1801b0b21004621680db00ea135403386cd10521f2c52780111a1501d6228842d0a42491430f9259073e480c04184790be60c9a01dc0c7004610b406d80190006070402684c5009e037406f803b00cf178c025403bae9a58843664023805e036c00c800300ea008c02684c5009e0374033402380ea009c01780db0032000c228845f039e020c05d802306f6035404c8375072200ea03ac019004e00bc06d86c50d8601cc04280a700fa06241bd804d08be073c011c0bb053601d200cc027018e1b143618009004600640398085014e01f40718189009a01b65d2800500d901d62d2905880b7031c06780a3009e134403d403f80ea1344028402780a6133c0164025863e02e49a94019803206d2011c0052e1218a4009860901b20c7c06080b902b90046aef8082800f0384009807f005e024c0638007010600440018373010e009426d800b25ea2f540164007812600140408053002601fc01185e1010e016c00340238126014c009807f0d6a00bc01180030cde00fc287805b004e021a01fc023000619bc0498053002601fc35a802f004a021c20c8027869247b2012c093002601fc002808100a6001e003804d09b2025a008c5d50045001e009807f000a020434080e1004a4bd401680b9012e43e40038010804b031c009807f000a00bc012802701060ee405493ed015a0ee4040807f2cee02e404b80e7007d009e0638093002601fc35a80e1016a20a441787ad005a1824001866f004d02d607a807e8153024c01783b924b21e04922845d0bc6519c01683530bf60e4482a405b8126135405a84db2e56002a011c05b0122004c03f86b5000a00bc04980530102031c34080a9004619c46df86c7102e20a43b787ad0016034426a80b5254e05c405c9659012d034600980d08153004c03f80e1023202a494280b48153004c002809300fe03843048119005e021c20c80a9105203d6040868101a302e487c40a980a6021c04480c700fe1ad43c596a102fe0f5c1a1927f24ea02d406885011f8e32ba02dc5db012618a414c80c1005e107c00986330fda18a403f86b501c2014c0638dbf084e00b43048434800f00bc04980530102118cb5886810fce4aac414882f015206740e4818b0f3e1eb4234805b0cb61124223834d05921bc4106800680b7118cb5890d900b6119c237864f0cb64aac0c5876d0de20112079c37b005d03be6a0965081d7004c03f40e9863e3f22001c00316c10056001801481cf000c1d8401b8006006a015c00300550396001811681c7000c4a640bd800602f2070c0032721037e001813081bb000cbf040db80062da206ac0030651034600182fe819f000c1a240c9800639ea063c003287d03160018a168187000c57a40c18006475a05fc0032f8502ee0018c908173000c73140b7800654ea05ac0032a6502ce00194a68163000c62740af80061bea055c00310f102a600188c0814f000c62f40a5800629ba04cc00315a1025e0018aa08127000c5ab409180062dca047c00314ad02360018be6810f000c58e408580062882041c00316dd02060018a4080ff000c5bb407d8006326a03dc003183101e60018c6080ef000c642407580062af2039c00315e501b60018a8880a7000c4db40518006267a027c0031445011e00189f8808b000c4c7404388a2013201cc2ab009900ceb95804c80630e2c85f9676802f12d40264011a2ba5962005c017167600940088b3500260014192903314662cdc549871100161d8200bc011004a162c31485be802300c459c802503a62cec0098b3f002e153c49f802f0b1600144d48065006600445874033805e1adc20d84d12f4a335cb288c9c802f00c400b8024806300940e98b3b0062004c2c58005167e00440168a5d0ce20a6409d80871fa6167c59b401194660094bdb835d273e0042018c0310fda2c3c01281d31676004c59f89a90072501401982990276192a01cd64f166e07b40174033804a074c59d8013167e1ad40fe81ee80632c3c4d4802503a62cec0098b3f0d6a176429a84d11b7e1e44016854f127e0144017858b00ca3272012c0031679002e3e5820319fe002c59b401180222cda005c7cb1d4e2ce40058b3b0bae15441a18025005e06ac1a5802c804b009459e400b81be002c59e40278ba21e4200bc013167e074c59d8b390bce004c59f86b5005a19c452e8410800700140014015931e1a1c4fc4011921e0c32001c0150006))) (q (ReplayFast.packedGroup 6 0x567f686031a9500260008005002a004c006800901160c7c14c84f90046243a00ac299001a0024002801301160c7c0009540801f14a43ee40098282007c00a40078002006a001c019000a000c0068027125d000e2f185650bda17cc00c80050006001c006800f005a028451c81bb00b235a4bd39326800f00840cb8a868007001400c85ed005e001400c8a39040600ac00285650006243c00480190bda1b24000800d002a06ec0239519000e00be0108a3e800f509469c8025000d00ae0008d32800700642f685650bc600140069537125e28fc31e96910006159401396ef028900662f985ed0d9200bc010800d002a000416281bb008e0b142b286c9042600640458025004e35a40158d3c8033011c016867d003625144a489310a5201640c685dd003224ea017c00d00020b140dd894b038e006a015d1310449006e0138d5e8013006c0044029800a06ea012d76300b239aa001c0ef0005008e0b580028043074c001401fa316000a00ed0ef0005006e3548002802f167c001401580be0022008c00303e60022007c0471e8a5b8a006c00305f20022005c0030b1600260018009000a004c8ca80010d5e1a2c07d8d57201e3d1471390050052405a004c00500260c7c7fc4007a04a40a40158d5e8003000c004800101ae001a004c00305f2433c038809d001e017c02391fb00de45243be800500260c7c1228dd701165d8cbc88103073900063be800500260c7c00091492352433c038837723f6003c006809d013608840c09363019900060018001000f44ec85180370586198c35740018006465400180d3002600040b993ec8003034c04d877d000a004c18f8523000e01a4931800b152e002485f800080170014009831f28fa5e447028f0f0a1e405a004c00500260c7c54b877925fa27d2003c00301a6148c04f809b0efa0014009831f02d212bc09f802105520e1c1618c6f0b6e3c2c0038dab1359001e00190ad28fa03ec8074003802601fc00b801b0232000c00580090026011c003801f0045001e00980150006002c0048013002e011c00280bd21f220bc3e280070006002c00480110a26024a00dc0030016002400282fb0099002e00980170006001406082990016182417d801501d1002e043800b0112014a005c0910016032414c80c1002201742138057252d002e14c80c10026000c35a803b009d000e001800b010e1774009807f0d6a19bc008805304c2024403180308017001400185df0026005c02380bd004a006c00f86b900220074001866f0f22002c3d484808037000c00880130186006c03080828037004c00b8015004a0074023801b005e440c1f285ab2059009600b8013008e001401280e300be5e2c00a831f0089009600880170006046423d8343004a5ebc0414025802e04649fb8013008e0de41c38033004a16ac9704033803a03042d78110803b007400980030072014c03f8033012100e6029801d010e000c03180eb0d6a007405f8011000619bc018403384c2021a00ec0110026000c019801d0072020c05980608073031400980030cde01fc00b8047001619fc9e6803910150076019801d0106004c01f80030a56004418d401d802600fc00880030086007467f80da803b000c2ef80130cde005c0239677004a0e7c00e801f28623924414864f089643e403c40438f8e004c01f8011000619bca644025885a005c02385ff2cee14ec0d78e0d229e007489490ed004a148201fc017008e1ad435c80b300960352019c013002900be0d780470086007430d801b803a00ba00bc01b012200b400880170ce2004c03f8097000a02e40408681006600fc77440338d021aec3ff8ee90ece178c2f380332b1500d600e853b242e172c2f1823b08a500ce15c80828063080c009862d14ea00d4024401b805a03ac00b86b5002219c4363876f0f221d8400d80050101006e16280b7012e1c44b80958b01b65e7c04140178bc2021c00b85df0005006615186c104261c44164876109aa12840194017803600240098019000a00c400b8093012e014c03f84d90101005e29a801680330064018c5d50105006e2ed80908033176c04880131dce00c4002814f0172006418f80db1f2240a410980f30149005e00d8016809f1adc6538fc7010501360ec80e11e1d012e00e96768093020c0598094808f004c5b2800501720c7c97a80e305f60154022c0271a9d010602e9296807f17b406d403b80f602240274023808611d200fc0b100ee135c03c4017803a4e740118017003e382a01ac39f2cee036a017c043002d00ae1c9802e80530e5c017402780ca00ba012c49f0a15008e25d804c803b0ee4026401b88ae013200cc0410e89005600280b88023004400c801509a20234067802700b61c6400280e3011e2e9401f40158022016c0678019004e011c38c80e3000a01145d2805080230064017801101c60054009978b00ca001406c9791006900560118027002a000c21783a2802b009c262804d076a006406384512d520e1c0518011005e0054216800501b25e2c18f80b901e1005606384c5009a028c013801101c6006400a8073014e01b403e40158a8e031c262804d01460044013802f0032005400280d90b5e02bc02a8d58802b001401180830bce009c06384c5009a028c00c86c5017a00741a192a28023009c01780190022031c11f8015009a) (q (ReplayFast.packedGroup 3 0x18a4004801f042a251c00b894500b20db44a485d70ce224c435d80290002007449d8023099a006c6ae8231218100760068013129e00144978681054600d410889148037003c00680070c520024009894f000a24bc10a8947002e25142eb801f0ce224c435d84cd0081003e014800100260034002800f0e12006c4a5400f803e004c006800500420074012802b128a251c498894f001e24ba015c01f000e0096010800100260034002808b0022009c6b497910056040c68340078052001a007c003001d00460088024805b0044a12402b80222342011c01106c9007e008802c803316a40044015804e005484f91fb1af5) (ReplayFast.packedGroup 2 0xc00786290026001400680070116009c0058001003239ac00880cb1ad200b41018d328007003c3148013000a0034003808b004e00240008017209e006c7cb8d3d0426290c00182950029006e0098005000e413c0078629001a022c0138001053600f42f28d7a800f0034003800f0026253c002892f0d02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36292 : (runProg 6 (evenMask 217) (s36292,get4 s36292 0) p36292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h44 h52 h64 h84 h90 h94 h100 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s36292 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R Z7742 u28 28),(R u1 Z7 1)⟩,⟨(R u22 (R u20 Z876 20) 22),(R Z5031 u78 78),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,⟨(R u71 Z2007 71),Z5737,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2853,(R (R Z7023 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z5500,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u44 44),Z5845,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3031 57),(R (R Z7198 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z447,Z4654,Z447,Z447⟩,⟨(R Z1469 u30 30),(R (R (R Z5592 u32 32) u96 96) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2448,Z6733,Z2448,Z2448⟩,⟨Z3376,(R Z7434 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4954 u78 78) u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1791,(R Z5657 u100 100),Z1791,Z1791⟩,⟨Z2649,Z6888,Z2649,Z2649⟩,⟨Z3649,(R Z7588 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R (R Z7766 u28 28) u52 52),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z5054 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2048,Z5759,Z2048,Z2048⟩,⟨Z2874,Z7063,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4427 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R (R (R Z5519 u32 32) u93 93) u96 96),Z1235,Z1235⟩,⟨Z2308,Z6041,Z2308,Z2308⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7267,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z503,(R Z4744 u78 78),Z503,Z503⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5608 u32 32) u96 96),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6780,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3434,(R Z7466 u52 52),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4978 u78 78) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1874,(R Z5678 u100 100),Z1874,Z1874⟩,⟨Z2697,(R (R Z6913 u44 44) u108 108),Z2697,Z2697⟩,⟨Z3710,(R (R Z7627 u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3996 u93 93),(R (R Z7804 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1049,(R (R Z5441 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2083,Z5785,Z2083,Z2083⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7093 u52 52),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4461 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5543 u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u62 Z2354 62),(R Z6395 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3188 62),(R (R Z7303 u44 44) u108 108),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z546,(R (R Z4830 u32 32) u96 96),Z546,Z546⟩,⟨Z1706,(R (R Z5625 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6818,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3479,(R (R Z7508 u44 44) u108 108),Z3479,Z3479⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4994 u78 78) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1919,(R Z5698 u100 100),Z1919,Z1919⟩,⟨Z2761,Z6939,Z2761,Z2761⟩,⟨Z3759,(R (R Z7674 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4042,(R (R Z7843 u44 44) u108 108),(R u20 Z158 20)⟩,⟨(R (R u22 Z1100 22) u30 30),Z5468,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2131,Z5816,Z2131,Z2131⟩,⟨(R u121 Z2956 121),Z7146,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4556,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5570 u93 93),Z1384,Z1384⟩,⟨Z2413,(R Z6593 u52 52),Z2413,Z2413⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7375 u52 52),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z586,Z4868,Z586,Z586⟩,⟨Z1757,(R (R Z5641 u32 32) u96 96),Z1757,Z1757⟩,⟨(R (R Z2611 u118 118) u122 122),Z6853,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3574,(R Z7537 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R Z5011 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u62 (R u22 Z2792 22) 62),(R (R Z6988 u44 44) u108 108),(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩,⟨Z3803,(R (R Z7714 u44 44) u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R Z7746 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5035 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2016 71),Z5741,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2858,Z7037,Z2858,Z2858⟩⟩,⟨⟨(R u22 Z267 22),Z4364,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u71 Z1174 71),Z5506,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2228,Z5858,Z2228,Z2228⟩,⟨(R u121 Z3045 121),Z7204,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z462,Z4704,Z462,Z462⟩,⟨Z1553,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1553,Z1553⟩,⟨Z2452,(R Z6746 u52 52),Z2452,Z2452⟩,⟨Z3386,(R Z7444 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z651 u93 93),(R Z4958 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1814 u100 100),(R Z5664 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z6893,Z2656,Z2656⟩,⟨Z3658,(R Z7592 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R (R Z7778 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z969,(R Z5423 u93 93),Z969,Z969⟩,⟨Z2059,Z5766,Z2059,Z2059⟩,⟨Z2878,Z7070,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4434 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5523 u93 93) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2319,Z6065,Z2319,Z2319⟩,⟨Z3106,Z7278,Z3106,Z3106⟩⟩,⟨⟨Z519,(R Z4748 u78 78),Z519,Z519⟩,⟨(R u1 Z1663 1),(R (R Z5612 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R (R Z6789 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,(R (R Z7475 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4982 u32 32) u78 78) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,(R Z5683 u100 100),Z1894,Z1894⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z6922 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3718,Z7634,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z87,Z4008,(R (R (R Z7813 u44 44) u52 52) u108 108),Z87⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5445 u100 100),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2093 57),Z5793,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2936 57),Z7111,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4472 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R Z5550 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2362 62),Z6497,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3211,(R Z7343 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z557,(R (R Z4834 u32 32) u96 96),Z557,Z557⟩,⟨Z1724,(R (R Z5629 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2566,(R Z6829 u28 28),Z2566,Z2566⟩,⟨Z3510,Z7515,Z3510,Z3510⟩⟩,⟨⟨Z771,(R (R Z4998 u78 78) u100 100),Z771,Z771⟩,⟨Z1923,(R Z5702 u100 100),Z1923,Z1923⟩,⟨(R (R Z2769 u118 118) u125 125),Z6950,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3775,(R Z7688 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4076 u78 78) u100 100),(R (R (R Z7851 u44 44) u52 52) u108 108),(R Z188 u84 84)⟩,⟨(R u7 Z1135 7),Z5473,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u44 44),Z5822,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2963 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4584,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1389,(R Z5576 u93 93),Z1389,Z1389⟩,⟨Z2430,Z6685,Z2430,Z2430⟩,⟨Z3321,Z7400,Z3321,Z3321⟩⟩,⟨⟨(R Z595 u108 108),Z4875,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1761 u100 100),(R (R Z5645 u32 32) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2634 u52 52),(R (R Z6859 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3591,(R (R Z7557 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R Z5015 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5724,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2828,(R Z6995 u28 28),Z2828,Z2828⟩,⟨Z3824,(R (R Z7727 u44 44) u108 108),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R (R Z7752 u28 28) u52 52),(R u65 Z23 65)⟩,⟨(R u20 Z924 20),(R Z5039 u78 78),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2022 71),Z5747,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,(R Z7051 u52 52),Z2863,Z2863⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4390 u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u22 (R u20 Z1183 20) 22),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨Z2234,Z5866,Z2234,Z2234⟩,⟨(R u121 Z3055 121),(R (R Z7234 u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z470,Z4726,Z470,Z470⟩,⟨Z1569,(R (R Z5600 u32 32) u96 96),Z1569,Z1569⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6760 u44 44) u108 108),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3415,(R Z7450 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z663,(R Z4965 u78 78),Z663,Z663⟩,⟨Z1819,(R Z5668 u100 100),Z1819,Z1819⟩,⟨Z2660,(R (R Z6897 u44 44) u108 108),Z2660,Z2660⟩,⟨Z3672,(R (R Z7601 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R (R Z7787 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u20 Z982 20),(R (R Z5433 u32 32) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2072,Z5770,Z2072,Z2072⟩,⟨(R (R Z2900 u52 52) u64 64),Z7074,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4440 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1316 90),(R (R Z5529 u93 93) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2336,Z6213,Z2336,Z2336⟩,⟨(R (R Z3121 u108 108) u122 122),Z7293,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z531,(R (R (R Z4813 u32 32) u93 93) u96 96),Z531,Z531⟩,⟨(R u65 Z1692 65),(R (R Z5616 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R Z6796 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3452,(R (R Z7483 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4986 u32 32) u78 78) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1899,(R Z5687 u100 100),Z1899,Z1899⟩,⟨Z2719,Z6927,Z2719,Z2719⟩,⟨Z3735,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4020,(R (R Z7823 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1080 22),Z5457,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u121 Z2115 121),Z5805,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),(R Z7126 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4500 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R Z5557 u93 93),Z1373,Z1373⟩,⟨(R u62 Z2368 62),(R (R Z6519 u44 44) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3234 u64 64),(R Z7356 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4843 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1730,(R (R Z5633 u32 32) u96 96),Z1730,Z1730⟩,⟨(R Z2586 u52 52),(R Z6840 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3522,(R Z7524 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z791,(R Z5003 u78 78),Z791,Z791⟩,⟨Z1931,(R Z5706 u100 100),Z1931,Z1931⟩,⟨(R u62 Z2777 62),(R (R Z6967 u44 44) u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3782,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4092 u78 78),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),Z5480,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z5828,Z2171,Z2171⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z7168 u44 44) u52 52) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4616,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5583 u93 93),Z1393,Z1393⟩,⟨Z2434,Z6715,Z2434,Z2434⟩,⟨Z3333,(R Z7409 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z599,Z4889,Z599,Z599⟩,⟨Z1765,(R (R Z5649 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2640,(R (R Z6870 u44 44) u108 108),Z2640,Z2640⟩,⟨Z3610,(R Z7566 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z5019 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z5728,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2834,(R Z7000 u28 28),Z2834,Z2834⟩,⟨Z3829,(R Z7733 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R (R Z7761 u28 28) u52 52),(R u65 Z28 65)⟩,⟨Z943,(R Z5045 u78 78),Z943,Z943⟩,⟨Z2041,Z5752,Z2041,Z2041⟩,⟨Z2868,(R Z7058 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z319 71),(R Z4420 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z5515 u32 32) u93 93) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2239 u108 108),Z5871,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3059 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4740 u78 78),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1597,(R (R Z5604 u32 32) u96 96),Z1597,Z1597⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6769 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3427,Z7456,Z3427,Z3427⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4972 u78 78) u93 93),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5673 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2664,Z6906,Z2664,Z2664⟩,⟨Z3689,(R (R Z7614 u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u78 78),(R (R Z7793 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5437 u32 32) u96 96),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R Z2079 u100 100),Z5781,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2914,(R Z7080 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4453 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1322 90),(R Z5538 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6309 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z541,(R (R (R Z4826 u32 32) u96 96) u100 100),Z541,Z541⟩,⟨(R u65 Z1700 65),(R (R Z5621 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3458,(R (R Z7497 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4990 u32 32) u78 78) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1905,(R Z5693 u100 100),Z1905,Z1905⟩,⟨Z2743,Z6934,Z2743,Z2743⟩,⟨Z3742,Z7652,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4028,(R Z7832 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1088 22),Z5464,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u121 Z2123 121),Z5811,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z7137,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4532,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1377,(R Z5562 u93 93),Z1377,Z1377⟩,⟨Z2404,(R (R Z6563 u28 28) u52 52),Z2404,Z2404⟩,⟨Z3257,(R (R Z7366 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z577,Z4861,Z577,Z577⟩,⟨Z1744,(R (R Z5637 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2602,(R (R Z6846 u28 28) u52 52),Z2602,Z2602⟩,⟨Z3531,(R Z7530 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5007 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨(R u62 Z2786 62),Z6976,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3787,(R (R Z7701 u44 44) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4113 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5488,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5835,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3021 57),(R Z7186 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4638,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1436 90),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2441,Z6720,Z2441,Z2441⟩,⟨Z3352,(R Z7421 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z615,Z4897,Z615,Z615⟩,⟨Z1771,(R Z5653 u100 100),Z1771,Z1771⟩,⟨Z2645,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2645,Z2645⟩,⟨Z3632,Z7581,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z856 65),(R Z5027 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z5733,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2842,(R (R Z7012 u44 44) u108 108),Z2842,Z2842⟩,⟨Z3835,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R Z7743 u28 28),(R u1 Z11 1)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z5032 u78 78),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u71 Z2010 71),Z5738,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,(R Z7025 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4342,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z5501,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2212 u44 44),Z5850,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3032 57),(R Z7200 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,Z4668,Z453,Z453⟩,⟨(R Z1470 u30 30),(R (R (R Z5593 u32 32) u96 96) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2449,Z6737,Z2449,Z2449⟩,⟨Z3382,Z7435,Z3382,Z3382⟩⟩,⟨⟨(R Z647 u78 78),(R Z4955 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1805,(R Z5658 u100 100),Z1805,Z1805⟩,⟨Z2651,Z6889,Z2651,Z2651⟩,⟨Z3651,(R Z7589 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R (R Z7768 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z5056 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2049,Z5761,Z2049,Z2049⟩,⟨Z2875,(R (R Z7064 u44 44) u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4428 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5520 u32 32) u93 93) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6043,Z2310,Z2310⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7268 u44 44) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z514,(R Z4745 u78 78),Z514,Z514⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5609 u32 32) u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6782,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3437,(R (R Z7470 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4979 u32 32) u78 78) u96 96) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1877,(R Z5679 u100 100),Z1877,Z1877⟩,⟨Z2703,Z6918,Z2703,Z2703⟩,⟨Z3712,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3998 u32 32) u96 96),(R (R Z7808 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1062,(R (R Z5442 u32 32) u96 96),Z1062,Z1062⟩,⟨(R u57 Z2086 57),Z5786,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2930 u118 118) u128 128),(R (R Z7103 u44 44) u108 108),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4463 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5546 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2356 62),Z6405,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3189 62),(R Z7310 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z547,(R (R Z4831 u32 32) u96 96),Z547,Z547⟩,⟨Z1712,(R (R Z5626 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u121 Z2551 121),(R Z6819 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,(R Z7510 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z754,(R (R Z4995 u78 78) u100 100),Z754,Z754⟩,⟨Z1920,(R Z5699 u100 100),Z1920,Z1920⟩,⟨Z2764,Z6941,Z2764,Z2764⟩,⟨Z3760,(R (R Z7682 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4044,(R (R (R Z7844 u44 44) u52 52) u108 108),(R u20 Z160 20)⟩,⟨(R (R u22 Z1101 22) u30 30),Z5470,(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨Z2136,Z5818,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z7147,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4564,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R Z5573 u93 93),Z1386,Z1386⟩,⟨Z2423,Z6633,Z2423,Z2423⟩,⟨(R Z3263 u125 125),(R (R Z7392 u44 44) u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z589,Z4869,Z589,Z589⟩,⟨Z1758,(R (R Z5642 u32 32) u96 96),Z1758,Z1758⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z6854 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3575,Z7538,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R Z5012 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,Z5716,Z1963,Z1963⟩,⟨Z2825,(R Z6990 u52 52),Z2825,Z2825⟩,⟨Z3805,(R Z7716 u52 52),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7747 u28 28),(R u65 Z20 65)⟩,⟨Z917,(R Z5036 u78 78),Z917,Z917⟩,⟨(R u71 Z2018 71),Z5742,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2859,Z7042,Z2859,Z2859⟩⟩,⟨⟨Z269,(R (R (R Z4371 u32 32) u93 93) u96 96),Z269,Z269⟩,⟨(R u71 Z1175 71),Z5508,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2230,Z5860,Z2230,Z2230⟩,⟨(R u121 Z3046 121),(R (R Z7211 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4712,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1564,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1564,Z1564⟩,⟨Z2453,Z6751,Z2453,Z2453⟩,⟨Z3388,(R Z7445 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z4959 u78 78),Z653,Z653⟩,⟨(R Z1815 u100 100),(R Z5665 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2657,Z6894,Z2657,Z2657⟩,⟨Z3661,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,Z7779,(R u1 Z37 1)⟩,⟨(R u20 Z971 20),(R Z5429 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2064,Z5767,Z2064,Z2064⟩,⟨Z2881,Z7071,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4435 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R (R Z5524 u93 93) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z6067,Z2320,Z2320⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z7283 u44 44) u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z522,(R Z4749 u78 78),Z522,Z522⟩,⟨(R u1 Z1666 1),(R (R Z5613 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),(R Z6791 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3447,(R (R Z7479 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4983 u32 32) u78 78) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,(R Z5684 u100 100),Z1895,Z1895⟩,⟨(R (R Z2716 u84 84) u100 100),Z6923,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3719,(R (R Z7639 u44 44) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4010,(R (R Z7814 u44 44) u108 108),Z88⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5449 u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2095 57),Z5794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2938 57),Z7119,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4476 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R Z5551 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2364 62),Z6513,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3231,Z7344,Z3231,Z3231⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4835 u32 32) u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1726,(R (R Z5630 u32 32) u96 96),Z1726,Z1726⟩,⟨(R Z2581 u52 52),(R (R Z6835 u44 44) u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3512,(R (R Z7518 u44 44) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z773,(R (R Z5000 u78 78) u100 100),Z773,Z773⟩,⟨Z1924,(R Z5703 u100 100),Z1924,Z1924⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z6955 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3776,(R Z7689 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4080 u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1139 7),Z5475,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u44 44),Z5825,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7158,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4594,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R Z5577 u93 93),Z1390,Z1390⟩,⟨Z2431,(R (R (R Z6695 u44 44) u52 52) u108 108),Z2431,Z2431⟩,⟨Z3323,(R Z7401 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z596 u108 108),Z4876,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1762 u100 100),(R (R Z5646 u32 32) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2635 u52 52),(R Z6861 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3594,(R (R Z7561 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5016 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5725,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2829,(R Z6996 u28 28),Z2829,Z2829⟩,⟨Z3826,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7754 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z926 20),(R Z5040 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2023 71),Z5748,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,Z7054,Z2864,Z2864⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4392 u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u22 (R u20 Z1194 20) 22),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u22 (R u20 Z1194 20) 22),(R u22 (R u20 Z1194 20) 22)⟩,⟨(R Z2236 u108 108),Z5868,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3056 121),(R (R Z7244 u44 44) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4732,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1571,(R (R Z5601 u32 32) u96 96),Z1571,Z1571⟩,⟨(R (R Z2477 u44 44) u64 64),Z6761,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3422,(R (R Z7451 u28 28) u52 52),Z3422,Z3422⟩⟩,⟨⟨Z665,(R (R (R (R Z4966 u32 32) u78 78) u93 93) u96 96),Z665,Z665⟩,⟨Z1822,(R Z5670 u100 100),Z1822,Z1822⟩,⟨Z2661,Z6901,Z2661,Z2661⟩,⟨Z3674,(R Z7603 u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3895,Z7788,(R u1 Z44 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5434 u32 32) u96 96),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2076,Z5772,Z2076,Z2076⟩,⟨(R (R Z2904 u52 52) u64 64),Z7075,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4443 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1317 90),(R (R Z5530 u93 93) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2339,Z6233,Z2339,Z2339⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7294,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z535,(R Z4818 u93 93),Z535,Z535⟩,⟨(R u65 Z1694 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R (R Z6802 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3454,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4987 u32 32) u78 78) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1900,(R Z5688 u100 100),Z1900,Z1900⟩,⟨Z2735,(R (R Z6928 u44 44) u108 108),Z2735,Z2735⟩,⟨Z3737,(R Z7649 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R Z7825 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u22 Z1082 22),Z5458,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u121 Z2117 121),Z5808,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2942 57),(R Z7132 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4516,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1374,(R Z5558 u93 93),Z1374,Z1374⟩,⟨Z2370,(R Z6535 u28 28),Z2370,Z2370⟩,⟨(R Z3235 u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z573,(R Z4847 u100 100),Z573,Z573⟩,⟨Z1732,(R (R Z5634 u32 32) u96 96),Z1732,Z1732⟩,⟨Z2589,(R Z6841 u28 28),Z2589,Z2589⟩,⟨Z3527,(R Z7526 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z802,(R Z5004 u78 78),Z802,Z802⟩,⟨Z1937,(R Z5707 u100 100),Z1937,Z1937⟩,⟨(R u62 Z2780 62),(R Z6969 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3783,(R (R Z7695 u28 28) u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z194,(R Z4096 u78 78),Z194,Z194⟩,⟨(R u7 Z1146 7),Z5482,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5830,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3018,Z7173,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),Z4624,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1423 90),(R Z5584 u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2435,Z6716,Z2435,Z2435⟩,⟨Z3335,Z7411,Z3335,Z3335⟩⟩,⟨⟨Z602,Z4891,Z602,Z602⟩,⟨Z1767,(R (R Z5650 u32 32) u96 96),Z1767,Z1767⟩,⟨Z2642,(R (R Z6874 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3611,Z7569,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R Z5020 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),Z5729,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z7001,Z2836,Z2836⟩,⟨Z3830,(R Z7734 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z954,(R Z5049 u78 78),Z954,Z954⟩,⟨Z2042,Z5753,Z2042,Z2042⟩,⟨Z2869,Z7059,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z5516 u32 32) u93 93) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2240 u108 108),Z5872,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3060 121),(R (R Z7261 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4741 u78 78),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1598,(R (R Z5605 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2489,(R (R Z6775 u44 44) u108 108),Z2489,Z2489⟩,⟨Z3428,(R (R Z7457 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4973 u78 78) u93 93),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5674 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2665,Z6909,Z2665,Z2665⟩,⟨Z3696,(R Z7616 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u78 78),(R (R Z7799 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5438 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2080,Z5782,Z2080,Z2080⟩,⟨Z2923,Z7083,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4455 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5539 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6325,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7299,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z543,(R (R Z4827 u32 32) u96 96),Z543,Z543⟩,⟨(R u65 Z1701 65),(R (R Z5622 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6811,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3470,(R Z7499 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4991 u78 78) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1909,(R Z5694 u100 100),Z1909,Z1909⟩,⟨Z2744,(R Z6936 u28 28),Z2744,Z2744⟩,⟨Z3756,(R (R Z7656 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4030,(R (R Z7833 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1095 22),Z5465,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u121 Z2125 121),Z5812,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R (R Z7141 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4540,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,(R Z5563 u93 93),Z1378,Z1378⟩,⟨Z2407,(R Z6567 u28 28),Z2407,Z2407⟩,⟨(R (R Z3258 u125 125) u128 128),Z7367,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z578,Z4862,Z578,Z578⟩,⟨Z1746,(R (R Z5638 u32 32) u96 96),Z1746,Z1746⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6847 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3533,Z7531,Z3533,Z3533⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5008 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨(R u62 (R u22 Z2787 22) 62),(R (R Z6978 u44 44) u108 108),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,⟨Z3789,(R Z7703 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4116 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5493,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5836,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7191,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5589 u32 32) u96 96) u100 100),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2443,(R (R Z6727 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3372,(R Z7424 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z620,Z4901,Z620,Z620⟩,⟨Z1773,(R Z5654 u100 100),Z1773,Z1773⟩,⟨Z2646,(R (R Z6880 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3642,Z7583,Z3642,Z3642⟩⟩,⟨⟨Z859,(R Z5028 u78 78),Z859,Z859⟩,⟨(R u7 Z1995 7),Z5734,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2849,(R Z7014 u52 52),Z2849,Z2849⟩,⟨Z3837,(R Z7738 u28 28),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u90 Z899 90),(R Z5033 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2012 71),Z5739,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,(R (R Z7031 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z247,Z4350,Z247,Z247⟩,⟨(R u71 Z1171 71),Z5502,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2214 u44 44),Z5852,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z3033 57),Z7202,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z458,Z4698,Z458,Z458⟩,⟨(R Z1471 u30 30),(R (R (R Z5594 u32 32) u96 96) u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2450,(R Z6738 u28 28),Z2450,Z2450⟩,⟨Z3384,(R (R Z7440 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4956 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1808,(R Z5659 u100 100),Z1808,Z1808⟩,⟨Z2652,(R Z6891 u28 28),Z2652,Z2652⟩,⟨Z3653,(R Z7590 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R Z7772 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5418 u32 32) u93 93) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2053,Z5763,Z2053,Z2053⟩,⟨Z2876,Z7068,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4431 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5521 u93 93) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2316,Z6057,Z2316,Z2316⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7270 u52 52),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z515,(R Z4746 u78 78),Z515,Z515⟩,⟨(R Z1604 u96 96),(R (R Z5610 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z6783 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3443,Z7471,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4980 u32 32) u78 78) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R Z5680 u100 100),Z1879,Z1879⟩,⟨(R Z2713 u100 100),Z6919,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3713,(R Z7632 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3999 u32 32) u96 96),(R Z7810 u52 52),(R u65 Z70 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5443 u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2089 57),Z5791,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2933 57),(R Z7105 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4464 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,(R Z5547 u93 93),Z1341,Z1341⟩,⟨(R u62 Z2358 62),(R Z6411 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3191 62),Z7332,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z548,(R (R Z4832 u32 32) u96 96),Z548,Z548⟩,⟨Z1720,(R (R Z5627 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2556,(R (R Z6825 u44 44) u108 108),Z2556,Z2556⟩,⟨Z3505,(R Z7512 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z758,(R (R Z4996 u78 78) u100 100),Z758,Z758⟩,⟨Z1921,(R Z5700 u100 100),Z1921,Z1921⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z6942 u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3762,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4071 u32 32) u78 78) u96 96),(R (R Z7845 u44 44) u108 108),(R u20 Z161 20)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5471,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2145,Z5820,Z2145,Z2145⟩,⟨(R u121 Z2961 121),(R (R Z7148 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4570,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1387,(R Z5574 u93 93),Z1387,Z1387⟩,⟨Z2428,Z6653,Z2428,Z2428⟩,⟨Z3317,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z593,Z4870,Z593,Z593⟩,⟨(R Z1759 u100 100),(R (R Z5643 u32 32) u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z6855,Z2613,Z2613⟩,⟨Z3579,(R (R Z7542 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R Z5013 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5719,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2826,(R Z6992 u28 28),Z2826,Z2826⟩,⟨Z3806,(R (R Z7723 u44 44) u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7749 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),(R Z5037 u78 78),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2019 71),Z5745,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2860,(R Z7043 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4372 u32 32) u93 93) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1177,(R (R (R (R Z5509 u32 32) u93 93) u96 96) u100 100),Z1177,Z1177⟩,⟨Z2232,Z5862,Z2232,Z2232⟩,⟨(R u121 Z3047 121),(R (R Z7223 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z466 u26 26),Z4716,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1565,(R (R Z5598 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2454,Z6753,Z2454,Z2454⟩,⟨Z3390,(R Z7446 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z654,(R Z4960 u78 78),Z654,Z654⟩,⟨(R Z1816 u100 100),(R Z5666 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2658,Z6895,Z2658,Z2658⟩,⟨Z3665,(R (R Z7595 u28 28) u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3884,(R Z7780 u52 52),(R u1 Z39 1)⟩,⟨(R u20 Z973 20),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2070,Z5768,Z2070,Z2070⟩,⟨Z2888,(R Z7072 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4437 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R (R Z5526 u93 93) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z6079,Z2332,Z2332⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R (R Z7288 u44 44) u52 52) u108 108),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z525,(R Z4750 u78 78),Z525,Z525⟩,⟨(R u1 Z1672 1),(R (R Z5614 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3449,Z7480,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4984 u32 32) u78 78) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,(R Z5685 u100 100),Z1897,Z1897⟩,⟨(R (R Z2717 u84 84) u100 100),Z6924,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3722,(R Z7641 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R Z7815 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1077 22),(R Z5452 u100 100),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u57 Z2099 57),Z5795,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),Z7121,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4484 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R Z5555 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2365 62),Z6515,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3232 u64 64),(R (R Z7349 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4836 u32 32) u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1727,(R (R Z5631 u32 32) u96 96),Z1727,Z1727⟩,⟨(R Z2582 u52 52),(R Z6837 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3515,(R Z7520 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5001 u78 78) u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1925,(R Z5704 u100 100),Z1925,Z1925⟩,⟨(R Z2771 u125 125),(R Z6957 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3778,(R Z7690 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4084 u78 78),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),Z5476,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2161,Z5826,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7163 u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4610,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z5579 u93 93),Z1391,Z1391⟩,⟨Z2432,Z6705,Z2432,Z2432⟩,⟨Z3326,Z7402,Z3326,Z3326⟩⟩,⟨⟨(R Z597 u108 108),Z4882,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1763,(R (R Z5647 u32 32) u96 96),Z1763,Z1763⟩,⟨(R Z2637 u52 52),(R (R Z6865 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3595,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z5017 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5726,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2830,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2830,Z2830⟩,⟨Z3827,(R (R Z7729 u44 44) u108 108),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R (R Z7757 u28 28) u52 52),(R u65 Z26 65)⟩,⟨Z928,(R Z5041 u78 78),Z928,Z928⟩,⟨Z2030,Z5749,Z2030,Z2030⟩,⟨Z2865,Z7055,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z317 7),(R Z4408 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R (R (R Z5513 u32 32) u93 93) u96 96),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R Z2237 u108 108),Z5869,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3057 121),(R Z7246 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u90 Z480 90),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1578 u32 32),(R (R Z5602 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2478 u64 64),(R Z6762 u52 52),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3424,Z7453,Z3424,Z3424⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4970 u78 78) u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1825,(R Z5671 u100 100),Z1825,Z1825⟩,⟨Z2662,Z6903,Z2662,Z2662⟩,⟨Z3675,Z7604,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R (R Z7791 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5435 u32 32) u96 96),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z2077 u100 100),Z5776,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2910,Z7077,Z2910,Z2910⟩⟩,⟨⟨Z334,(R (R Z4447 u32 32) u96 96),Z334,Z334⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5534 u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6265,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7295,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z538,(R Z4822 u93 93),Z538,Z538⟩,⟨(R u65 Z1695 65),(R (R Z5619 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z6804 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3455,(R Z7491 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4988 u32 32) u78 78) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1902,(R Z5691 u100 100),Z1902,Z1902⟩,⟨Z2740,Z6932,Z2740,Z2740⟩,⟨Z3738,(R (R Z7650 u28 28) u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4024,(R (R Z7827 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u22 Z1083 22),Z5459,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u121 Z2119 121),Z5809,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2943 57),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4524,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R Z5560 u93 93),Z1375,Z1375⟩,⟨Z2401,(R Z6543 u28 28),Z2401,Z2401⟩,⟨Z3254,(R (R Z7360 u28 28) u52 52),Z3254,Z3254⟩⟩,⟨⟨Z574,Z4857,Z574,Z574⟩,⟨Z1735,(R (R Z5635 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2590,(R Z6843 u28 28),Z2590,Z2590⟩,⟨Z3528,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5005 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1945,Z5709,Z1945,Z1945⟩,⟨(R u62 (R u22 Z2781 22) 62),(R Z6972 u28 28),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,⟨Z3784,(R Z7696 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4104 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z5484,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5831,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3019 57),Z7179,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4634,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1424 90),(R Z5586 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2437,Z6717,Z2437,Z2437⟩,⟨Z3337,Z7412,Z3337,Z3337⟩⟩,⟨⟨Z605,Z4892,Z605,Z605⟩,⟨Z1768,(R (R Z5651 u32 32) u96 96),Z1768,Z1768⟩,⟨Z2643,(R Z6876 u52 52),Z2643,Z2643⟩,⟨Z3613,(R (R Z7574 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z853 65),(R Z5022 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),Z5730,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,(R (R Z7005 u44 44) u108 108),Z2837,Z2837⟩,⟨Z3832,(R Z7735 u28 28),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u65 Z30 65)⟩,⟨Z958,(R Z5050 u78 78),Z958,Z958⟩,⟨Z2044,Z5754,Z2044,Z2044⟩,⟨Z2872,Z7060,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5517 u32 32) u93 93) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2241,(R Z5989 u28 28),Z2241,Z2241⟩,⟨Z3069,Z7262,Z3069,Z3069⟩⟩,⟨⟨(R Z488 u78 78),(R Z4742 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6777 u52 52),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3430,(R Z7459 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4975 u78 78) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5675 u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2693,Z6911,Z2693,Z2693⟩,⟨Z3707,(R Z7621 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R Z7801 u52 52),(R u65 Z66 65)⟩,⟨(R u22 Z1028 22),(R (R Z5439 u32 32) u96 96),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨(R Z2081 u100 100),Z5783,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7084,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4456 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5540 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2347 u125 125),Z6329,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u62 Z3181 62),Z7300,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z544,(R (R Z4828 u32 32) u96 96),Z544,Z544⟩,⟨(R u65 Z1703 65),(R (R Z5623 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R (R Z6814 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3471,(R Z7502 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4992 u78 78) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1911,(R Z5695 u100 100),Z1911,Z1911⟩,⟨Z2757,Z6937,Z2757,Z2757⟩,⟨Z3757,Z7659,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z141,Z4036,(R (R (R Z7838 u44 44) u52 52) u108 108),Z141⟩,⟨(R (R u22 Z1098 22) u30 30),Z5466,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u121 Z2126 121),Z5813,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),Z7142,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4542,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,(R Z5564 u93 93),Z1379,Z1379⟩,⟨Z2409,Z6581,Z2409,Z2409⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7368 u52 52),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z580,Z4864,Z580,Z580⟩,⟨Z1755,(R (R Z5639 u32 32) u96 96),Z1755,Z1755⟩,⟨(R (R Z2608 u118 118) u122 122),Z6848,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3534,(R (R Z7535 u44 44) u108 108),Z3534,Z3534⟩⟩,⟨⟨(R Z809 u96 96),(R Z5009 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1951,Z5713,Z1951,Z1951⟩,⟨(R u62 Z2789 62),(R Z6980 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3792,Z7704,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4318 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z5494,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,Z5837,Z2189,Z2189⟩,⟨(R u57 Z3029 57),(R Z7192 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4646,Z436,Z436⟩,⟨Z1461,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1461,Z1461⟩,⟨Z2444,(R Z6729 u52 52),Z2444,Z2444⟩,⟨Z3373,Z7425,Z3373,Z3373⟩⟩,⟨⟨Z621,Z4903,Z621,Z621⟩,⟨Z1788,(R Z5655 u100 100),Z1788,Z1788⟩,⟨Z2647,(R Z6883 u52 52),Z2647,Z2647⟩,⟨Z3645,(R (R Z7584 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z864,(R Z5029 u78 78),Z864,Z864⟩,⟨(R u7 Z1996 7),Z5735,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2850,(R (R Z7018 u44 44) u108 108),Z2850,Z2850⟩,⟨Z3839,(R (R Z7739 u28 28) u52 52),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7745 u28 28),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),(R Z5034 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2013 71),Z5740,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2856,(R (R (R Z7032 u44 44) u52 52) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z262,Z4358,Z262,Z262⟩,⟨(R u71 Z1172 71),Z5503,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2226,Z5857,Z2226,Z2226⟩,⟨(R u57 Z3034 57),Z7203,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4702,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1472 u30 30),(R (R (R Z5595 u32 32) u96 96) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2451,(R (R Z6744 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3385,(R Z7442 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4957 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1813 u100 100),(R Z5661 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2655,Z6892,Z2655,Z2655⟩,⟨Z3656,(R Z7591 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7774 u52 52),Z35⟩,⟨(R Z968 u84 84),(R Z5421 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2058,Z5765,Z2058,Z2058⟩,⟨Z2877,Z7069,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4432 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5522 u93 93) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2318,Z6059,Z2318,Z2318⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z7274 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z518,(R Z4747 u78 78),Z518,Z518⟩,⟨(R Z1605 u93 93),(R (R Z5611 u32 32) u96 96),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2507,Z6788,Z2507,Z2507⟩,⟨Z3445,Z7473,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4981 u32 32) u78 78) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z5681 u100 100),Z1893,Z1893⟩,⟨(R Z2714 u84 84),Z6920,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3716,(R Z7633 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R (R Z7812 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z1072 u86 86),(R Z5444 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2091 57),Z5792,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2935 57),Z7107,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4467 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R Z5549 u93 93),Z1358,Z1358⟩,⟨(R u62 Z2360 62),(R Z6493 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7333 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4833 u32 32) u96 96),Z551,Z551⟩,⟨Z1723,(R (R Z5628 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2560,(R Z6827 u52 52),Z2560,Z2560⟩,⟨Z3509,Z7513,Z3509,Z3509⟩⟩,⟨⟨Z762,(R (R Z4997 u78 78) u100 100),Z762,Z762⟩,⟨Z1922,(R Z5701 u100 100),Z1922,Z1922⟩,⟨(R (R Z2767 u118 118) u125 125),Z6945,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3763,(R (R Z7684 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4072 u32 32) u78 78) u96 96),(R (R (R Z7849 u44 44) u52 52) u108 108),Z163⟩,⟨(R u7 Z1132 7),Z5472,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u44 44),Z5821,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2962 121),(R Z7150 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4578,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R Z5575 u93 93),Z1388,Z1388⟩,⟨Z2429,Z6677,Z2429,Z2429⟩,⟨Z3319,Z7398,Z3319,Z3319⟩⟩,⟨⟨(R Z594 u108 108),Z4874,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1760 u100 100),(R (R Z5644 u32 32) u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2632,Z6856,Z2632,Z2632⟩,⟨Z3589,(R (R Z7548 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z833,(R Z5014 u78 78),Z833,Z833⟩,⟨(R Z1973 u118 118),Z5723,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2827,(R Z6993 u28 28),Z2827,Z2827⟩,⟨Z3823,(R Z7725 u52 52),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R Z5038 u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2021 71),Z5746,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2862,(R (R Z7049 u44 44) u108 108),Z2862,Z2862⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4376 u93 93) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1182,(R (R (R Z5510 u32 32) u93 93) u96 96),Z1182,Z1182⟩,⟨Z2233,Z5864,Z2233,Z2233⟩,⟨(R u121 Z3048 121),Z7227,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z469 90),Z4722,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1566,(R (R Z5599 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2463,(R Z6754 u28 28),Z2463,Z2463⟩,⟨Z3413,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z657,(R Z4964 u78 78),Z657,Z657⟩,⟨Z1817,(R Z5667 u100 100),Z1817,Z1817⟩,⟨Z2659,Z6896,Z2659,Z2659⟩,⟨Z3670,Z7597,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R (R Z7783 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u20 Z976 20),(R (R Z5432 u32 32) u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2071,Z5769,Z2071,Z2071⟩,⟨(R (R Z2899 u52 52) u64 64),Z7073,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4439 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5527 u93 93) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2334,Z6089,Z2334,Z2334⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7289 u44 44) u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z529,(R (R Z4800 u32 32) u96 96),Z529,Z529⟩,⟨(R u65 Z1689 65),(R (R Z5615 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6795,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3451,Z7482,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4985 u32 32) u78 78) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1898,(R Z5686 u100 100),Z1898,Z1898⟩,⟨(R (R Z2718 u84 84) u100 100),Z6925,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3733,(R Z7646 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4014,(R Z7821 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1079 22),Z5454,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u121 Z2112 121),Z5800,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),(R (R Z7124 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4494 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5556 u93 93),Z1372,Z1372⟩,⟨(R u62 Z2367 62),(R (R Z6517 u44 44) u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3233 u64 64),(R Z7353 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4837 u32 32) u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1729,(R (R Z5632 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2585,(R Z6839 u28 28),Z2585,Z2585⟩,⟨Z3517,(R Z7522 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z780,(R Z5002 u78 78),Z780,Z780⟩,⟨Z1928,(R Z5705 u100 100),Z1928,Z1928⟩,⟨(R u62 Z2774 62),Z6962,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3780,(R Z7692 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4086 u78 78),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1143 7),Z5479,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2162 u44 44),Z5827,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7167 u44 44) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4614,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5582 u93 93),Z1392,Z1392⟩,⟨Z2433,Z6713,Z2433,Z2433⟩,⟨Z3328,(R (R Z7407 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R Z598 u108 108),Z4888,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1764 u100 100),(R (R Z5648 u32 32) u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2638 u52 52),(R Z6867 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3596,(R (R Z7563 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z5018 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,Z5727,Z1977,Z1977⟩,⟨Z2833,(R (R Z6999 u28 28) u52 52),Z2833,Z2833⟩,⟨Z3828,(R Z7732 u52 52),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z935,(R Z5044 u78 78),Z935,Z935⟩,⟨Z2035,Z5750,Z2035,Z2035⟩,⟨Z2866,Z7056,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z318 71),(R Z4416 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z5514 u32 32) u93 93) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z2238 u108 108),Z5870,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3058 121),(R Z7248 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z481,(R (R Z4739 u78 78) u100 100),Z481,Z481⟩,⟨Z1579,(R (R Z5603 u32 32) u96 96),Z1579,Z1579⟩,⟨(R (R Z2479 u44 44) u64 64),Z6764,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3425,Z7454,Z3425,Z3425⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4971 u78 78) u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1831,(R Z5672 u100 100),Z1831,Z1831⟩,⟨Z2663,Z6905,Z2663,Z2663⟩,⟨Z3677,(R (R Z7608 u44 44) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u65 Z63 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z5436 u32 32) u96 96),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z2078 u100 100),Z5777,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2911,(R (R Z7078 u44 44) u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4451 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5536 u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6273,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z540,(R Z4824 u93 93),Z540,Z540⟩,⟨(R u65 Z1698 65),(R (R Z5620 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3456,Z7494,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4989 u32 32) u78 78) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1903,(R Z5692 u100 100),Z1903,Z1903⟩,⟨Z2741,Z6933,Z2741,Z2741⟩,⟨Z3739,(R Z7651 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4027,(R (R (R Z7828 u44 44) u52 52) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u22 Z1086 22),Z5462,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u121 Z2121 121),Z5810,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4528,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1376,(R Z5561 u93 93),Z1376,Z1376⟩,⟨Z2402,(R Z6549 u28 28),Z2402,Z2402⟩,⟨Z3256,Z7362,Z3256,Z3256⟩⟩,⟨⟨Z575,Z4858,Z575,Z575⟩,⟨Z1743,(R (R Z5636 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2596,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2596,Z2596⟩,⟨Z3530,(R (R Z7529 u28 28) u52 52),Z3530,Z3530⟩⟩,⟨⟨(R Z806 u78 78),(R Z5006 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1948,Z5710,Z1948,Z1948⟩,⟨(R u62 Z2783 62),Z6973,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3786,Z7697,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4108 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5487,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5833,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3020 57),Z7185,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4636,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1430,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1430,Z1430⟩,⟨Z2439,Z6719,Z2439,Z2439⟩,⟨Z3339,(R (R Z7419 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z609,Z4896,Z609,Z609⟩,⟨Z1770,(R (R Z5652 u32 32) u96 96),Z1770,Z1770⟩,⟨Z2644,(R (R Z6878 u44 44) u108 108),Z2644,Z2644⟩,⟨Z3620,(R Z7578 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R Z5026 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z5732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2838,Z7006,Z2838,Z2838⟩,⟨Z3833,(R Z7736 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z961,(R Z5052 u78 78),Z961,Z961⟩,⟨Z2047,Z5758,Z2047,Z2047⟩,⟨Z2873,Z7061,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z5518 u32 32) u93 93) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2295,Z6039,Z2295,Z2295⟩,⟨Z3071,Z7266,Z3071,Z3071⟩⟩,⟨⟨Z493,(R Z4743 u78 78),Z493,Z493⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5607 u32 32) u96 96),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6779,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3433,(R (R Z7464 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4977 u78 78) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,(R Z5676 u100 100),Z1871,Z1871⟩,⟨Z2694,Z6912,Z2694,Z2694⟩,⟨Z3708,(R (R Z7623 u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,Z7802,(R u65 Z67 65)⟩,⟨(R u22 Z1032 22),(R (R Z5440 u32 32) u96 96),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2082 u100 100),Z5784,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z7091 u44 44) u108 108),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4459 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1328 90),(R Z5541 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u62 Z2351 62),Z6367,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3182 62),Z7302,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z545,(R (R Z4829 u32 32) u96 96),Z545,Z545⟩,⟨(R u65 Z1704 65),(R (R Z5624 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6816 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3472,Z7503,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4993 u78 78) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,(R Z5696 u100 100),Z1914,Z1914⟩,⟨Z2758,Z6938,Z2758,Z2758⟩,⟨Z3758,(R (R Z7669 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4038,(R Z7842 u52 52),(R u20 Z157 20)⟩,⟨(R u22 Z1099 22),Z5467,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u121 Z2128 121),Z5814,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z7143 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,Z4548,Z386,Z386⟩,⟨Z1381,(R Z5565 u93 93),Z1381,Z1381⟩,⟨Z2411,Z6589,Z2411,Z2411⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7373 u44 44) u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z583,Z4866,Z583,Z583⟩,⟨Z1756,(R (R Z5640 u32 32) u96 96),Z1756,Z1756⟩,⟨(R Z2610 u122 122),(R (R Z6852 u44 44) u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3572,Z7536,Z3572,Z3572⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5010 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1954,Z5714,Z1954,Z1954⟩,⟨(R u62 (R u22 Z2790 22) 62),Z6983,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,⟨Z3801,(R (R Z7708 u44 44) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4319 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z5495,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z5840,Z2207,Z2207⟩,⟨(R u57 Z3030 57),Z7193,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,Z4648,Z440,Z440⟩,⟨Z1464,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1464,Z1464⟩,⟨Z2446,Z6732,Z2446,Z2446⟩,⟨Z3375,(R (R Z7430 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z638,(R (R (R Z4953 u32 32) u78 78) u96 96),Z638,Z638⟩,⟨Z1790,(R Z5656 u100 100),Z1790,Z1790⟩,⟨Z2648,Z6887,Z2648,Z2648⟩,⟨Z3647,(R Z7586 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u22 (R u20 Z865 20) 22),(R Z5030 u78 78),(R u22 (R u20 Z865 20) 22),(R u22 (R u20 Z865 20) 22)⟩,⟨(R u7 Z1997 7),Z5736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z7021,Z2852,Z2852⟩,⟨Z3840,(R Z7741 u28 28),Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36292 ok36292)
