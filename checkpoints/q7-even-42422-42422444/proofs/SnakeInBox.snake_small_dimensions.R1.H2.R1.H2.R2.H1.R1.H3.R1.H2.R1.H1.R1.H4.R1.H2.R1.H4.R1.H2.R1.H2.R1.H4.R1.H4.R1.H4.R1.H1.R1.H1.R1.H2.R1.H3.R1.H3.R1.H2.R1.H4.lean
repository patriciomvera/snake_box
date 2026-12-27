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
private def s32960 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1026932871938015260) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 8634085144969901506636) (lf 5436465223) (lf 5436465223)) (node (lf 7584194661) (lf 6051252713483388846100) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 112159514787912) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 8043735279319965663286) (lf 4228243499) (lf 4228243499)) (node (lf 117112082825364) (lf 8634103170363527299168) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147495) (lf 7231844337501482516506) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 954846689523630104) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 1080981565829988410) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869901) (lf 7674521149379438624776) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 882806693175001126) (lf 3227927) (lf 3227927))) (node (node (lf 828750302635278472) (lf 8265105198911463276568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1026932878448541828) (lf 1080992560946430016) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558718603428) (lf 5682272791614206427148) (lf 127558718603428) (lf 127558718603428)) (lf 3293521))) (node (node (node (lf 1204359) (lf 100064886702108) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 1117010363385823260) (lf 15369281699) (lf 15369281699)) (node (lf 14966972615) (lf 9150548947436481200212) (lf 14966972615) (lf 14966972615)) (node (lf 16175194347) (lf 7674728321559367811092) (lf 16175194347) (lf 16175194347))) (node (node (lf 139275) (lf 131948912115719) (lf 139275) (lf 139275)) (node (lf 62126769446959) (lf 8855419040162426601526) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068439) (lf 666609718516678668) (lf 135804653068439) (lf 135804653068439)) (node (lf 2039929) (lf 6493992592248802672672) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235077) (lf 8412535036313332006936) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104749883086422042) (lf 1080990361923141690) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 828752500516749320) (lf 15101321435) (lf 15101321435)) (node (lf 3260711) (lf 999900283755282474) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 9150620972045170425880) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453701) (lf 1035944469373550664) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 7305604284502109274124) (lf 131407277777063) (lf 131407277777063)) (lf 3408225))) (node (node (node (lf 4630618117) (lf 100064886734902) (lf 4630618117) (lf 4630618117)) (node (lf 3288653861) (lf 1080990361923141660) (lf 3288653861) (lf 3288653861)) (node (lf 132505178595533) (lf 9150666041026793046100) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792527724592) (lf 7231844335302459260950) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 4832362554) (lf 1466531) (lf 1466531)) (node (lf 5839069209) (lf 15570763899) (lf 5839069209) (lf 5839069209)) (node (lf 16510730430) (lf 127555698163744) (lf 16510730430) (lf 16510730430))) (node (node (lf 118209782145171) (lf 981868287690801176) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 1008918473160097856) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 855785093397463048) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 1044949474571059248) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 112155286781980) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 1117012562409111624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870067985174806694) (lf 6494001588452941152268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162479))) (node (node (node (lf 319495) (lf 119856096297018) (lf 319495) (lf 319495)) (node (lf 128654337392778) (lf 918834384642572342) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430150867) (lf 9150639020528540401750) (lf 14430150867) (lf 14430150867)) (node (lf 1007715) (lf 7674701301061115166742) (lf 1007715) (lf 1007715))) (node (node (lf 10805715085) (lf 1117012563684425818) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 131948912115770) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 828743704423596040) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 1044928583044513828) (lf 3260681) (lf 3260681))) (node (node (lf 1677893641) (lf 1116976278525247512) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 1080981565829988416) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 5534689831825006821388) (lf 15772475619) (lf 15772475619)) (node (lf 3227973) (lf 7674737351848366751806) (lf 3227973) (lf 3227973))) (node (node (lf 53328528777241) (lf 131948912050204) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535388921869) (lf 8043735291414593568844) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 8781541968785162420236) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 819738704393715736) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 963886874261880860) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 8855464088253328293964) (lf 6375989323) (lf 6375989323)) (node (lf 893029) (lf 828750302298767380) (lf 893029) (lf 893029))) (node (node (lf 614411) (lf 116557561364552) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 8634031089679745056822) (lf 7449600047) (lf 7449600047)) (node (lf 6376054855) (lf 9150621011627589025888) (lf 6376054855) (lf 6376054855)) (node (lf 7986798647) (lf 828755800259641370) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1026904284635299864) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1035947767908483130) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 7305604282303086018568) (lf 6510321693) (lf 6510321693)) (node (lf 3162395) (lf 127555698212902) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 9150548914451132366872) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 963882476215304264) (lf 56630687899719) (lf 56630687899719)) (node (lf 56631493189671) (lf 6493929530858903093260) (lf 56631493189671) (lf 56631493189671)) (lf 3473749))) (node (node (node (lf 1335435) (lf 9328656412) (lf 1335435) (lf 1335435)) (node (lf 6912598055) (lf 1053962166686400540) (lf 6912598055) (lf 6912598055)) (node (lf 62127843434573) (lf 9150566961834990714964) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194287) (lf 1044943975133790228) (lf 16175194287) (lf 16175194287))) (node (node (lf 647215) (lf 954875280517398604) (lf 647215) (lf 647215)) (node (lf 7583834161) (lf 8634085132875273601078) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951382) (lf 101165137043478) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708339384) (lf 7305658338692754096160) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 1117024657037197370) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070935) (lf 1044925282630533128) (lf 14967070935) (lf 14967070935)) (node (lf 3457321) (lf 7674755355251759988778) (lf 3457321) (lf 3457321))) (node (node (lf 18143888187405) (lf 100060390408220) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535120453641) (lf 981902372551442504) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 6125039685380314759180) (lf 131407143526599) (lf 131407143526599)) (lf 3424613))) (node (node (node (lf 10000343173) (lf 963870384875814966) (lf 10000343173) (lf 10000343173)) (node (lf 162730942447652) (lf 1117024657037197340) (lf 162730942447652) (lf 162730942447652)) (node (lf 132505178579089) (lf 8634058128869695373398) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 6125057705276382412822) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7600842271574581133446) (lf 1008923973335646294) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1515699) (lf 125351036977210) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 5903588682303826657288) (lf 6510256153) (lf 6510256153)) (node (lf 3195139) (lf 7674728328156437577760) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 1053925882802470936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13624713411) (lf 963886874261880896) (lf 13624713411) (lf 13624713411)) (node (lf 15101313184) (lf 936849886690279432) (lf 15101313184) (lf 15101313184)) (node (lf 3506491) (lf 936856486981271620) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 128649974464540) (lf 10805829783) (lf 10805829783)) (node (lf 129206375243971) (lf 1080987063388209224) (lf 129206375243971) (lf 129206375243971)) (node (lf 136905372803301) (lf 7453250294686092181516) (lf 136905372803301) (lf 136905372803301)) (lf 3342703))) (node (node (node (lf 1368199) (lf 136348770959418) (lf 1368199) (lf 1368199)) (node (lf 2885984269) (lf 1008906378532159542) (lf 2885984269) (lf 2885984269)) (node (lf 14698602707) (lf 8634085152666482901082) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 1044942875756363798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456905) (lf 1117018061242564708) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 1053954470104891450) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 7674512142180183867400) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244301) (lf 1044931881579446308) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 8265060162915189489688) (lf 101715094462613) (lf 101715094462613)) (node (lf 55530505150469) (lf 1035947767908483136) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442787) (lf 6124985642184786214924) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 1044946177378304068) (lf 3260743) (lf 3260743))) (node (node (lf 87046200935750735069642768) (lf 117653516124188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 100344827939109294114947140) (lf 8855392030659290234956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411962027) (lf 6493929535256949604372) (lf 131407411962027) (lf 131407411962027)) (lf 3449251)))) (node (node (node (node (lf 548883) (lf 954846692946640920) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 1035944469373550620) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 8855491109851092566092) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929871) (lf 7674566191972782178324) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1663115) (lf 119856096297032) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 8265105215404137693238) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907527) (lf 8855491123045232099428) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130775) (lf 855785094605422618) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 1116976278524887064) (lf 1220629) (lf 1220629)) (node (lf 16711622809) (lf 1026943867054456890) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 6493974564656153624584) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1044943976341749798) (lf 3375389) (lf 3375389))) (node (node (lf 85232590831888008332066826) (lf 8486511163792654336024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768226848774) (lf 1035940071326974024) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13208400242012121219142) (lf 7674521151578461880332) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359067))) (node (node (node (lf 1597603) (lf 117656804573212) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 1035951066443415580) (lf 127005338427555) (lf 127005338427555)) (node (lf 62127843418129) (lf 8855446078252865290324) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 6125012669280108625942) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 1117004867103031372) (lf 1302673) (lf 1302673)) (node (lf 131953275027600) (lf 8634103147273783115830) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510272597) (lf 792724801734443046) (lf 6510272597) (lf 6510272597)) (node (lf 1007707) (lf 7305703374689027883040) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546404981246148614) (lf 1008889885857628184) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292319) (lf 119852807815232) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 1044926382142177288) (lf 14967038159) (lf 14967038159)) (node (lf 3375405) (lf 936849889374634032) (lf 3375405) (lf 3375405))) (node (node (lf 1302559) (lf 981884780365135900) (lf 1302559) (lf 1302559)) (node (lf 4899512329) (lf 1053959967663112264) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941351) (lf 7010483400919983849484) (lf 135805726941351) (lf 135805726941351)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 1053942377423388726) (lf 11074117765) (lf 11074117765)) (node (lf 7181131819) (lf 1008906378532044854) (lf 7181131819) (lf 7181131819)) (node (lf 1080978823360118928) (lf 8634085150467459645526) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132506722107568) (lf 6494019608349008805910) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 3288473613) (lf 1053959969609433174) (lf 3288473613) (lf 3288473613)) (node (lf 1466517) (lf 112155286896698) (lf 1466517) (lf 1466517)) (node (lf 8120967241) (lf 828739306377019400) (lf 8120967241) (lf 8120967241)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 954846689523990552) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161600707) (lf 1035944469373550656) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 7305766411889671651336) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 127556637884486) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 112155286831132) (lf 12819095707) (lf 12819095707)) (node (lf 129207314768067) (lf 1080989262411497544) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355080093924) (lf 1044931879968833548) (lf 136355080093924) (lf 136355080093924)) (lf 3457393))) (node (node (node (lf 1677860873) (lf 116557561364544) (lf 1677860873) (lf 1677860873)) (node (lf 1351139265060618252) (lf 1080963973643829302) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 14698569875) (lf 8855464095949909688410) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7674755344256643710998) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 1080992562758418538) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1008922871206674490) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 5903633718300100444168) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 7305793448880598712356) (lf 3260687) (lf 3260687))) (node (node (lf 88520954912905) (lf 8043735262827291246616) (lf 88520954912905) (lf 88520954912905)) (node (lf 125907840311491) (lf 1053965465221333056) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426148) (lf 7010429357724455305228) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195211) (lf 1071984267817238596) (lf 3195211) (lf 3195211))) (node (node (lf 88521290481808) (lf 126450682888220) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912724033677) (lf 9150548943038434689100) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139946) (lf 6051225691885624573972) (lf 130857656139946) (lf 130857656139946)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 1008889888743620632) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 981902372551442460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040730831) (lf 8265105231896812109908) (lf 16040730831) (lf 16040730831)) (node (lf 110620845065368920025317422) (lf 7305703368091958116372) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 79174300680324) (lf 125351037042695) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819226791) (lf 8855401025763917086774) (lf 12819226791) (lf 12819226791)) (node (lf 122609976631447) (lf 9150639029324633423974) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023607) (lf 1044943975536443418) (lf 2023607) (lf 2023607))) (node (node (lf 10268876947) (lf 7822239225953552613400) (lf 10268876947) (lf 10268876947)) (node (lf 34638576050203) (lf 1117015860944044090) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 7674566185375712411656) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244321) (lf 1044931881982099498) (lf 3244321) (lf 3244321))) (node (node (lf 981871590588432522) (lf 8486529178191163850776) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1035941177349128326) (lf 963886874261880904) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 6272586616372495335436) (lf 128108608643271) (lf 128108608643271)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 128652189450268) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1053967664244621340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901350691461298487312) (lf 9150611997831264501844) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 6051252714582900473878) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433739) (lf 1008922873824018516) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 9150620988537844842550) (lf 3959873587) (lf 3959873587)) (node (lf 6510272585) (lf 127555160989744) (lf 6510272585) (lf 6510272585)) (node (lf 16577847519) (lf 891813892027105312) (lf 16577847519) (lf 16577847519))) (node (node (lf 118207768879251) (lf 83567716073496) (lf 118207768879251) (lf 118207768879251)) (node (lf 175926223028256) (lf 128649974579264) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338129) (lf 7231916385199915925512) (lf 6510338129) (lf 6510338129)) (node (lf 3359031) (lf 7305793455477668479024) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 1080963973643681820) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 1026940568519524424) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394278) (lf 8191075021639542636556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 9060286522) (lf 13221798021) (lf 13221798021)) (node (lf 129204361715875) (lf 963870381587300406) (lf 129204361715875) (lf 129204361715875)) (node (lf 5839167571) (lf 9150611998930776129622) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 8781442895090918227990) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 12416491669) (lf 123151745351738) (lf 12416491669) (lf 12416491669)) (node (lf 12691792315561036808216) (lf 5903624711100845686792) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 2214797335) (lf 1026904284635660312) (lf 2214797335) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 981902372551442496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 7674737322161552801800) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 127557308973136) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 123151745286172) (lf 14966841503) (lf 14966841503)) (node (lf 8634058123378647646346) (lf 1117019159478976584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 59930565173291) (lf 7305793435686459179020) (lf 59930565173291) (lf 59930565173291)) (lf 3391859))) (node (node (node (lf 684626317392527492) (lf 128652189450304) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719399) (lf 8265060179407863906358) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 9150621008329054142554) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 6125039693076896153626) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 83566776254488) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 1117009263874179130) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 828744803935240200) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195157) (lf 828759099599880230) (lf 3195157) (lf 3195157))) (node (node (lf 6789122479188201341064) (lf 8634031073187070640152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125907840311429) (lf 1080989262411497536) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 7674512144379207122956) (lf 128108474425509) (lf 128108474425509)) (node (lf 3490125) (lf 8781587036667273412678) (lf 3490125) (lf 3490125))) (node (node (lf 1008894837821472912) (lf 954875276826345500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713499443340) (lf 8855419052257054507084) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194667) (lf 7010456383720266088468) (lf 7584194667) (lf 7584194667)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 9328607239) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 1053954470104891420) (lf 3422871587) (lf 3422871587)) (node (lf 6376005711) (lf 8855446073854818779212) (lf 6376005711) (lf 6376005711)) (node (lf 7584194637) (lf 6125039689778361270292) (lf 7584194637) (lf 7584194637))) (node (node (lf 106507) (lf 116553870278663) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 117112082825364) (lf 8855464099248444571744) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 963853888912588824) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1117010363385823290) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 1044917586049024008) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 891813892429758502) (lf 3277079) (lf 3277079))) (node (node (lf 828750302635262088) (lf 8412679151501408124952) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1026937276495052932) (lf 1117021358502264896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909249589412) (lf 5903633720499123699724) (lf 125909249589412) (lf 125909249589412)) (lf 3342673))) (node (node (node (lf 1335431) (lf 3892543495) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 1008926169741606940) (lf 15369281669) (lf 15369281669)) (node (lf 16040714439) (lf 8265123246295321624660) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 1044942875622146068) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253969) (lf 131950724382792) (lf 253969) (lf 253969)) (node (lf 532529) (lf 9150566945342316298294) (lf 532529) (lf 532529)) (node (lf 135804116066455) (lf 666609718919331852) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716307161204) (lf 8191093047033168429088) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295441557) (lf 8486322012608304431128) (lf 14295441557) (lf 14295441557)) (node (lf 1564735) (lf 1117019159478976570) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 7231862342004387381256) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 127555698245674) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 8855491081263790243864) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528773) (lf 1053958868151468104) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 7674539165976971395084) (lf 135805324288199) (lf 135805324288199)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 100064886784054) (lf 2483200005) (lf 2483200005)) (node (lf 2617548809) (lf 1117019159478976540) (lf 2617548809) (lf 2617548809)) (node (lf 132506252353743) (lf 8265123247394833252438) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 7305631311597431685142) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1433759) (lf 1117009265149542484) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 112155286831162) (lf 1466515) (lf 1466515)) (node (lf 8120885273) (lf 5460866824533992112136) (lf 8120885273) (lf 8120885273)) (node (lf 16510599358) (lf 7305766425083811184672) (lf 16510599358) (lf 16510599358))) (node (node (lf 118209782210711) (lf 1008889885857677336) (lf 118209782210711) (lf 118209782210711)) (node (lf 5033730115) (lf 1053954470104891456) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600452128) (lf 882806691161735176) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391803) (lf 909831590682116158) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 116553870163996) (lf 6375596055) (lf 6375596055)) (node (lf 113813212455107) (lf 1026943867054456904) (lf 113813212455107) (lf 113813212455107)) (node (lf 132506789404901) (lf 7305658327697637818380) (lf 132506789404901) (lf 132506789404901)) (lf 3244399))) (node (node (node (lf 581639) (lf 123154631229498) (lf 581639) (lf 581639)) (node (lf 3288686629) (lf 954863182198407222) (lf 3288686629) (lf 3288686629)) (node (lf 14698586323) (lf 9150666042126304673878) (lf 14698586323) (lf 14698586323)) (node (lf 811091) (lf 7305793441184017317910) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1035951068658057312) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 136347495497786) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 7231790284410349322248) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 828759099465662500) (lf 3326217) (lf 3326217))) (node (node (lf 2214797321) (lf 7822338305145354944536) (lf 2214797321) (lf 2214797321)) (node (lf 55530505183301) (lf 1117010363385823296) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 5682263784414951669772) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 136347495432220) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 8265096220299510841420) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 8191291194421656813580) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 83572212318232) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 981901273039798300) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 9150611993433217990732) (lf 7449731147) (lf 7449731147)) (node (lf 893005) (lf 7010483405318030360596) (lf 893005) (lf 893005))) (node (node (lf 1155211) (lf 117656804573256) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 8855392018564662329398) (lf 11879702699) (lf 11879702699)) (node (lf 6376054807) (lf 9150639026026098540640) (lf 6376054807) (lf 6376054807)) (node (lf 7986667575) (lf 7305676349792728727578) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1035911484024258584) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 1053962166686400570) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 7674539163777948139528) (lf 6241820749) (lf 6241820749)) (node (lf 3195163) (lf 1071957877524906022) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 8265123213309972791320) (lf 50031738740763) (lf 50031738740763)) (node (lf 98530627489893313900199942) (lf 981896874993221704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65428391780423) (lf 7231799293808627335180) (lf 65428391780423) (lf 65428391780423)) (lf 3490133))) (node (node (node (lf 1597579) (lf 9328721948) (lf 1597579) (lf 1597579)) (node (lf 6912663591) (lf 1080983764853276700) (lf 6912663591) (lf 6912663591)) (node (lf 53331750395977) (lf 8412724220483030745172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943847) (lf 8781541973183208931348) (lf 16040943847) (lf 16040943847))) (node (node (lf 81605370723245044590002182) (lf 981896878281670732) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 8855446061760190873654) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108003719927611542) (lf 891797396467007514) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712122552) (lf 828755800662294560) (lf 16712122552) (lf 16712122552))) (node (node (lf 47832447000599) (lf 83567179153432) (lf 47832447000599) (lf 47832447000599)) (node (lf 96111964126363120197550110) (lf 112155286896704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245099679) (lf 828753600028393480) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522857) (lf 882806693846089776) (lf 3522857) (lf 3522857))) (node (node (lf 10478164982626875818004) (lf 918834384642424860) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4899528713) (lf 1008923970718318664) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526567) (lf 6272613637970259607564) (lf 131407143526567) (lf 131407143526567)) (lf 3457381))) (node (node (node (lf 11074084997) (lf 981884783653765174) (lf 11074084997) (lf 11074084997)) (node (lf 162730271342600) (lf 100060390441014) (lf 162730271342600) (lf 162730271342600)) (node (lf 132506252353681) (lf 8855419057754612645974) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124957392) (lf 6272631657866327261206) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1187857) (lf 1008923970718318603) (lf 1187857) (lf 1187857)) (node (lf 12416606373) (lf 128649974513722) (lf 12416606373) (lf 12416606373)) (node (lf 8120868937) (lf 6051162634893771505672) (lf 8120868937) (lf 8120868937)) (node (lf 3227907) (lf 8191237162221244547104) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 1080947480969347096) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14161584323) (lf 981901273039798336) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 999900281473581064) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522875) (lf 127556503666756) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 131948912001052) (lf 12819112095) (lf 12819112095)) (node (lf 129207314784459) (lf 1117015860944044104) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465828) (lf 1044928581433901068) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375473))) (node (node (node (lf 1630343) (lf 9060286528) (lf 1630343) (lf 1630343)) (node (lf 7315218445) (lf 1026920777310076982) (lf 7315218445) (lf 7315218445)) (node (lf 14430134467) (lf 8855446081551400173658) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 8781532967083465801750) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 1080990363466727526) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957927) (lf 1117004865827602490) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584816600607743361050) (lf 8191020976244990836744) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 891813892295540772) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929289) (lf 8855355973274968883224) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926090784102505085681668) (lf 1080983764853276736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 6272559594774731063308) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 1044949475913236548) (lf 3293511) (lf 3293511))) (node (node (lf 87046201075363972919787536) (lf 119852807815196) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 100344827939107644646129676) (lf 9150539935839179931724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407411765419) (lf 828744804740546580) (lf 131407411765419) (lf 131407411765419)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 963853892201398296) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 1053958868151468060) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 9150639015030982262860) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929839) (lf 1044923084412551188) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 123154362794056) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 8412679167994082541622) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 9150639028225121796196) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 936849887898239002) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 819738699360550936) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475160) (lf 1035951066443415610) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034775) (lf 828750301493461000) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 828759099868315690) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 8634085116382599184408) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768159698950) (lf 1053954470104891464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219110) (lf 8781325796003048243212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 117657073008668) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1053965465221333020) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192777) (lf 9150593983432754987092) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 7305604289999667413014) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 963886877550231636) (lf 1433745) (lf 1433745)) (node (lf 131953275027600) (lf 8855464076158700388406) (lf 131953275027600) (lf 131953275027600)) (node (lf 5839167561) (lf 101166881873968) (lf 5839167561) (lf 5839167561)) (node (lf 1007675) (lf 8191147090228696973344) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279848181766) (lf 1026904284635545624) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015575691422) (lf 123151745351744) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967038111) (lf 6494019600652427411464) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 127555698294832) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 1008906378532012060) (lf 2214846491) (lf 2214846491)) (node (lf 5436416009) (lf 1080981565829988424) (lf 5436416009) (lf 5436416009)) (node (lf 131407143297191) (lf 7231844329804901122060) (lf 131407143297191) (lf 131407143297191)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 1053942377691824182) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1053942375476838454) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069898670224) (lf 8855446079352376918102) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974965) (lf 8781415873493153955862) (lf 974965) (lf 974965))) (node (node (lf 2214731785) (lf 1080981567373705302) (lf 2214731785) (lf 2214731785)) (node (lf 12013838485) (lf 116553870278714) (lf 12013838485) (lf 12013838485)) (node (lf 6510157849) (lf 7305541231908302716936) (lf 6510157849) (lf 6510157849)) (node (lf 3449251) (lf 8781541979780278698016) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 963853888912949272) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 1053958868151468096) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 7305793433487435923464) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 1071965575314260038) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 116553870213148) (lf 14966579355) (lf 14966579355)) (node (lf 8043708269824413548682) (lf 1117018059967332424) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880550) (lf 855785093665898508) (lf 136355549880550) (lf 136355549880550)) (lf 3482023))) (node (node (node (lf 4899086345) (lf 117656804573248) (lf 4899086345) (lf 4899086345)) (node (lf 1351139265060569100) (lf 1116992771199664182) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 8043744303020015894674) (lf 9150612001129799385178) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 8191291199919214952470) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 1117021359777448042) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107859607) (lf 1035944469373550650) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 6051207670890045292552) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293455) (lf 7674737337554715590692) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349909) (lf 8265096191712208519192) (lf 101715631349909) (lf 101715631349909)) (node (lf 125908377182403) (lf 1080987063388209216) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 7231790286609372577804) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244363) (lf 7674755370644922777670) (lf 3244363) (lf 3244363))) (node (node (lf 1008894837821472912) (lf 128649974579228) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968260804) (lf 8412697194487219961932) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857655943338) (lf 6125012668180596998164) (lf 130857655943338) (lf 130857655943338)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 1116976279532273688) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1008923970718318620) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 8412679184486756958292) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 936849887495585812) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 918813498284261508) (lf 125351037042699) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 9150548930943806783542) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 9150666050922397696102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1044946174559731738) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 7896026202248525037592) (lf 117108257235091) (lf 117108257235091)) (node (lf 32439015923739) (lf 1053967664244621370) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913148743045081579550) (lf 1044923083607244808) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277089) (lf 855785095679164458) (lf 3277089) (lf 3277089))) (node (node (lf 119857371897994) (lf 8855464059666025971736) (lf 119857371897994) (lf 119857371897994)) (node (lf 1035945575395639430) (lf 981901273039798344) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608643239) (lf 828747003226963980) (lf 128108608643239) (lf 128108608643239)) (lf 3277151))) (node (node (node (lf 4630585349) (lf 131950724382748) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 1080989262411497500) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901350691461298454544) (lf 9150621005030519259220) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662171728) (lf 6493974572352735019030) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1695883) (lf 1008922871206674443) (lf 1695883) (lf 1695883)) (node (lf 3959840803) (lf 8855491097756464660534) (lf 3959840803) (lf 3959840803)) (node (lf 8120967255) (lf 114361558278224) (lf 8120967255) (lf 8120967255)) (node (lf 16577847487) (lf 909828290536620064) (lf 16577847487) (lf 16577847487))) (node (node (lf 100615985504407) (lf 918817891968090136) (lf 100615985504407) (lf 100615985504407)) (node (lf 1441187619047604256) (lf 131948912115776) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338081) (lf 7305703361494888349704) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 7674737344151785357360) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 1116992771199516700) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 1035947767908483144) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8781695141208057757862) (lf 8781370831999322030092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851))) (node (node (node (lf 1105927) (lf 9328721978) (lf 1105927) (lf 1105927)) (node (lf 95668988559498) (lf 1053942375476887606) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107603027) (lf 8855473100950141190230) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 855785094336987158) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1053962168632688730) (lf 5436088337) (lf 5436088337)) (node (lf 1351829) (lf 125351037042746) (lf 1351829) (lf 1351829)) (node (lf 12691900407449786056728) (lf 6051198663690790535176) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3178761) (lf 7305658340891777351716) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 1035911484024619032) (lf 1677910025) (lf 1677910025)) (node (lf 1613893) (lf 1008923970718318656) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 8191246156226359771144) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 1071971072872398928) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627843104918) (lf 125351036977180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634058124478159274122) (lf 1080992560946430024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 59930564976683) (lf 1044942875085275148) (lf 59930564976683) (lf 59930564976683)) (lf 3424627))) (node (node (node (lf 79174032212100) (lf 136348770959424) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 8855355989767643299894) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 8855491117547673960538) (lf 117112149942421) (lf 117112149942421)) (node (lf 958565) (lf 6272613645666841002010) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 83567178907672) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 981902372551442490) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 7010438362724686807048) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 7305703377987562766374) (lf 3227925) (lf 3227925))) (node (node (lf 720660063086346376) (lf 8855392002071987912728) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377182341) (lf 1117018059967332416) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 8191020978444014092300) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 8781587038866296668234) (lf 3178833) (lf 3178833))) (node (node (lf 123156108083344) (lf 963882476215304220) (lf 123156108083344) (lf 123156108083344)) (node (lf 114362968211596) (lf 9150566957436944203852) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315742821) (lf 7231817312605183361044) (lf 7315742821) (lf 7315742821)) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 83571943637016) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 1080976068271767580) (lf 6644097059) (lf 6644097059)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 925805) (lf 6272613642368306118676) (lf 925805) (lf 925805))) (node (node (lf 221195) (lf 116557292929096) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 8412670160794827784246) (lf 4228243495) (lf 4228243495)) (node (lf 14295793812) (lf 9150612004428334268512) (lf 14295793812) (lf 14295793812)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 981868287690506264) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1008926169741606970) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 5903651732698609958920) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 909828290939273254) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 8634040080386325397528) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839556) (lf 1117024657037197376) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127558718357668) (lf 6051207673089068548108) (lf 127558718357668) (lf 127558718357668)) (lf 3375445))) (node (node (node (lf 1597575) (lf 9328607260) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 1026940568519524380) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 8486484175180238897236) (lf 16040845519) (lf 16040845519)) (node (lf 16175194343) (lf 7674737328758622568468) (lf 16175194343) (lf 16175194343))) (node (node (lf 385035) (lf 136348502523976) (lf 385035) (lf 385035)) (node (lf 925745) (lf 8412724203990356328502) (lf 925745) (lf 925745)) (node (lf 1108007568553951430) (lf 720652914045222924) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775456441) (lf 6494001599448057430048) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295408773) (lf 8633895965198249279512) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 1080992560946430010) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 7305649318299359805448) (lf 15101321423) (lf 15101321423)) (node (lf 3375401) (lf 1044942877098541098) (lf 3375401) (lf 3375401))) (node (node (lf 51129505521691) (lf 9150638986443679940632) (lf 51129505521691) (lf 51129505521691)) (node (lf 40136939708425) (lf 1080980466318344264) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288167) (lf 1044919785340747788) (lf 135805324288167) (lf 135805324288167)) (lf 3375461))) (node (node (node (lf 4630814725) (lf 100064618414134) (lf 4630814725) (lf 4630814725)) (node (lf 3288653833) (lf 1080992560946429980) (lf 3288653833) (lf 3288653833)) (node (lf 132506252353741) (lf 8412697199984778100822) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074417) (lf 7674566193072293806102) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695903) (lf 981902375571374166) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 119852807749690) (lf 12282388643) (lf 12282388643)) (node (lf 6510256201) (lf 5534653800828964536328) (lf 6510256201) (lf 6510256201)) (node (lf 15973728446) (lf 7674701306558673305632) (lf 15973728446) (lf 15973728446))) (node (node (lf 6715326495144419672198) (lf 1026904284635594776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033746499) (lf 1080976068271767616) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 891813890416492552) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 936853188446388286) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 119852807700508) (lf 6375858207) (lf 6375858207)) (node (lf 120410416455883) (lf 1035951066443415624) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835916005) (lf 7453232280287582666764) (lf 136904835916005) (lf 136904835916005)) (lf 3285391))) (node (node (node (lf 1122439) (lf 128652189450298) (lf 1122439) (lf 1122439)) (node (lf 3288686605) (lf 963870381587365942) (lf 3288686605) (lf 3288686605)) (node (lf 14295916739) (lf 8412724223781565628506) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 7453367393773962166294) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1117015861950873696) (lf 14026940557) (lf 14026940557)) (node (lf 65425170161703) (lf 981896874993221690) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961290) (lf 7305577260705321746440) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 7305703376888051138596) (lf 3178765) (lf 3178765))) (node (node (lf 88520954929301) (lf 7896125281440327368728) (lf 88520954929301) (lf 88520954929301)) (node (lf 55531042054213) (lf 1008926169741606976) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 5903624713299868942348) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 1044943978355015748) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293657) (lf 112155286896668) (lf 53330676293657) (lf 53330676293657)) (node (lf 59928551710733) (lf 8412670172889455689804) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288167125515646877738) (lf 5682272796012252938260) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408249)))) (node (node (node (node (lf 548875) (lf 83571943997464) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 1008922871206674460) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 8855473095452583051340) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7231844334202947633172) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 117657073008712) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (node (lf 5839052823) (lf 9150666047623862812768) (lf 5839052823) (lf 5839052823)) (node (lf 2040055) (lf 7305703371390492999706) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 1053925882802176024) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1080983764853276730) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 6051252706886319079432) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 1044942876830105638) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 9150566928849641881624) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217785703672605851654) (lf 1008918473160097864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 7305586270103599759372) (lf 61029808136231) (lf 61029808136231)) (lf 3178841))) (node (node (node (lf 1335443) (lf 112159514787868) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1117012562409111580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418185) (lf 8486511196778003169364) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943823) (lf 7674755343157132083220) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187979) (lf 1026932874555457612) (lf 1187979) (lf 1187979)) (node (lf 11879694480) (lf 9150593966940080570422) (lf 11879694480) (lf 11879694480)) (node (lf 1108007568553853078) (lf 101165808132128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708339384) (lf 828759099197227040) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 84022336846697872777953286) (lf 83567716024344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732412989545260630046) (lf 116553870278720) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070927) (lf 7305658325498614562824) (lf 14967070927) (lf 14967070927)) (node (lf 3195179) (lf 891813893100847152) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875817996) (lf 954863182198259740) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5436416069) (lf 1026938369496236104) (lf 5436416069) (lf 5436416069)) (node (lf 127008828350631) (lf 6493974566855176880140) (lf 127008828350631) (lf 127008828350631)) (lf 3506533))) (node (node (node (lf 13221568645) (lf 1008906381418037302) (lf 13221568645) (lf 13221568645)) (node (lf 162730942431240) (lf 954863182198292534) (lf 162730942431240) (lf 162730942431240)) (node (lf 1080987069898670284) (lf 9150566962934502342742) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507124957360) (lf 6493992586751244533782) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1140957193) (lf 1008923973604081750) (lf 1140957193) (lf 1140957193)) (node (lf 12416606357) (lf 131948912050234) (lf 12416606357) (lf 12416606357)) (node (lf 5704851481) (lf 6272523563778688778248) (lf 5704851481) (lf 5704851481)) (node (lf 3318163) (lf 1044942876427452448) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551422750854) (lf 1116976278525181976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235326147) (lf 1008922871206674496) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 127555697967112) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277119) (lf 936857586492899398) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 136347495383068) (lf 14966595743) (lf 14966595743)) (node (lf 129206509461699) (lf 1035953265466703944) (lf 129206509461699) (lf 129206509461699)) (node (lf 1117024664621465828) (lf 828759097855049740) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408241))) (node (node (node (lf 1122313) (lf 9328721984) (lf 1122313) (lf 1122313)) (node (lf 3288637453) (lf 1035927976699035702) (lf 3288637453) (lf 3288637453)) (node (lf 14430134419) (lf 9150593986731289870426) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 7674737329858134196246) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 1080990363735162982) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 963886874261880890) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 1044916486537379848) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 936849888569327652) (lf 3211535) (lf 3211535))) (node (node (lf 101715631349911) (lf 9150503878454858579992) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926681079912863791333380) (lf 1117012562409111616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 8781587035567761784900) (lf 3342663) (lf 3342663))) (node (node (lf 123705863954585) (lf 123151745351708) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724082885) (lf 8043744298613848326220) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207851638955) (lf 7305586274501646270484) (lf 129207851638955) (lf 129207851638955)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963853892469833752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1080980466318344220) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 9150666036628746534988) (lf 14027448519) (lf 14027448519)) (node (lf 62129856897071) (lf 6494001592850987663380) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5167620109) (lf 123151745351691) (lf 5167620109) (lf 5167620109)) (node (lf 12819226795) (lf 8486466144289054965814) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 9150666049822886068324) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023655) (lf 1044942876024799258) (lf 2023655) (lf 2023655))) (node (node (lf 10182728842672787832836) (lf 819738699897421848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576115755) (lf 1053965465221333050) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690001951) (lf 7010483398720960593928) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 7010555475006696325162) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820755) (lf 8855446045267516456984) (lf 120407194820755) (lf 120407194820755)) (node (lf 127008023044291) (lf 1080976068271767624) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 6051225687487578062860) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440987))) (node (node (node (lf 1089541) (lf 119856096296988) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1080987063388209180) (lf 127005875364007) (lf 127005875364007)) (node (lf 101553310987325458780586000) (lf 8634103163766457532500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8855513644349823500462) (lf 7674539171474529533974) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695889) (lf 963886877818667092) (lf 1695889) (lf 1695889)) (node (lf 16107577488) (lf 9150611981338590085174) (lf 16107577488) (lf 16107577488)) (node (lf 8120885333) (lf 101166881923120) (lf 8120885333) (lf 8120885333)) (node (lf 893021) (lf 1044931881311010848) (lf 893021) (lf 893021))) (node (node (lf 84023517546408279781031942) (lf 1035911484024504344) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 125351037042752) (lf 35738356162593) (lf 35738356162593)) (node (lf 8265145767599913156766) (lf 828755799051681800) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3457325) (lf 1071957878195994672) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 1026920777309929500) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 1117010363385823304) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 7305631306099873546252) (lf 135805189808295) (lf 135805189808295)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 1116992772475125814) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 1116992771199549494) (lf 58827831861283) (lf 58827831861283)) (node (lf 1080987069898653840) (lf 9150593984532266614870) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958563) (lf 7231916392896497319958) (lf 958563) (lf 958563))) (node (node (lf 3288473609) (lf 1117010364392734806) (lf 3288473609) (lf 3288473609)) (node (lf 1515685) (lf 117653516124218) (lf 1515685) (lf 1515685)) (node (lf 8120967193) (lf 5534689829625983565832) (lf 8120967193) (lf 8120967193)) (node (lf 3482023) (lf 8191291205416773091360) (lf 3482023) (lf 3482023))) (node (node (lf 1677910037) (lf 981868287690866712) (lf 1677910037) (lf 1677910037)) (node (lf 14161633475) (lf 1080980466318344256) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 7674728314962298044424) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 936859785516154954) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 117653516058652) (lf 12819095703) (lf 12819095703)) (node (lf 8634004080183119200394) (lf 1053968763756265544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355549880548) (lf 936849886958714892) (lf 136355549880548) (lf 136355549880548)) (lf 3539313))) (node (node (node (lf 4899151881) (lf 119856096297024) (lf 4899151881) (lf 4899151881)) (node (lf 1433647) (lf 7896125297933001785398) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 8634112174264247173210) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 8781587010278994346006) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1117024658312331376) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 1053958868151468090) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489244826) (lf 6124994647185017716744) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 101715094446217) (lf 8412670144302153367576) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377247941) (lf 1117015860944044096) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382180388) (lf 7305577262904345001996) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342667) (lf 8191291226307494019142) (lf 3342667) (lf 3342667))) (node (node (lf 123156108132504) (lf 131948912115740) (lf 123156108132504) (lf 123156108132504)) (node (lf 936861435992506508) (lf 8486484170782192386124) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207784521898) (lf 6272586620770541846548) (lf 129207784521898) (lf 129207784521898)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 1116976279800709144) (lf 1335429) (lf 1335429)) (node (lf 6778298403) (lf 1026938369496236060) (lf 6778298403) (lf 6778298403)) (node (lf 14966972619) (lf 8634040113371674230868) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 7305793440084505690132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112159850864778) (lf 125353654517832) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040583343) (lf 8265123229802647207990) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068487) (lf 9150666053121420951658) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 1044949473094664218) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 8043600154838469885976) (lf 14295408787) (lf 14295408787)) (node (lf 11585104751532957909034) (lf 1080989262411497530) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025195735) (lf 6272631650169745866760) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 909828291207708714) (lf 3162407) (lf 3162407))) (node (node (lf 119857170497674) (lf 9150611964845915668504) (lf 119857170497674) (lf 119857170497674)) (node (lf 1035945575865442438) (lf 1008922871206674504) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 135805726957799) (lf 7010456379322219577356) (lf 135805726957799) (lf 135805726957799)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 136348502523932) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 1117018059967332380) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 101553901350691461164236816) (lf 8855491114249139077204) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792662171696) (lf 828750302432985110) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1302663) (lf 1008922874092453972) (lf 1302663) (lf 1302663)) (node (lf 3959840787) (lf 9150639002936354357302) (lf 3959840787) (lf 3959840787)) (node (lf 6510272537) (lf 114361558327376) (lf 6510272537) (lf 6510272537)) (node (lf 16040845503) (lf 936849888300892192) (lf 16040845503) (lf 16040845503))) (node (node (lf 118208171548823) (lf 954846689523925016) (lf 118208171548823) (lf 118208171548823)) (node (lf 175926222913568) (lf 136347495497792) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 7674638242969750470664) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 1044943977012838448) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 4295442460) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 1053962166686400584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076843046387410583718) (lf 7674584201973245181964) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3441003))) (node (node (node (lf 73735) (lf 117656804573242) (lf 73735) (lf 73735)) (node (lf 1053937981793255562) (lf 1080963973643763766) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107619411) (lf 9150621006130030886998) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1053962168901124186) (lf 5436219409) (lf 5436219409)) (node (lf 101167016476820) (lf 126450682888250) (lf 101167016476820) (lf 101167016476820)) (node (lf 1794139) (lf 6124985639985762959368) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 1044926384021225508) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 1053925882802536472) (lf 18143619751945) (lf 18143619751945)) (node (lf 55530505150531) (lf 1026938369496236096) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789635) (lf 1044943974328483848) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7305793463174249873470) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 126450682822684) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 1117021358502264904) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 7674737324360576057356) (lf 61030076604459) (lf 61030076604459)) (lf 3473779))) (node (node (node (lf 83572078723204) (lf 112155286896647) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449485359) (lf 9150503894947532996662) (lf 7449485359) (lf 7449485359)) (node (lf 14295908548) (lf 9150639022727563657306) (lf 14295908548) (lf 14295908548)) (node (lf 958549) (lf 828750302701420570) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 83567715778584) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 1008923970718318650) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 7231799291609604079624) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 7453277330577507614758) (lf 3162391) (lf 3162391))) (node (node (lf 828750302635278484) (lf 9150539907251877609496) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1026937276964839618) (lf 1080990361923141696) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108474179749) (lf 1044916486805815308) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211601) (lf 8781650092559614853200) (lf 3211601) (lf 3211601))) (node (node (lf 1335331) (lf 981896874993221660) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 8412724216084984234060) (lf 1695823) (lf 1695823)) (node (lf 7315742797) (lf 7305604288900155785236) (lf 7315742797) (lf 7315742797)) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 83572212072472) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 1117004865827602460) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 8634103159368411021388) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 6493974571253223391252) (lf 7315693645) (lf 7315693645))) (node (node (lf 352267) (lf 116553870278667) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8486457137089800208438) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 8855473106447699329120) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 6494019610548032061466) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 1008889885857382424) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1026940568519524410) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 828747002958528520) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 936849888703545382) (lf 3326231) (lf 3326231))) (node (node (lf 50029859676187) (lf 8855401009271242670104) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630279) (lf 954875276826345544) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 6272568601973985820684) (lf 1892455) (lf 1892455)) (lf 3424597))) (node (node (node (lf 1204363) (lf 4295196679) (lf 1204363) (lf 1204363)) (node (lf 3691372583) (lf 1035947767908483100) (lf 3691372583) (lf 3691372583)) (node (lf 1712209) (lf 8855419056655101018196) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 8191246162823429537812) (lf 16175194319) (lf 16175194319))) (node (node (lf 385055) (lf 136348770959432) (lf 385055) (lf 385055)) (node (lf 7583834161) (lf 8486511180285328752694) (lf 7583834161) (lf 7583834161)) (node (lf 999917328870719638) (lf 720652914447876108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712122600) (lf 828753601639006240) (lf 16712122600) (lf 16712122600))) (node (node (lf 954846693886673028) (lf 8855256894083166552088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244527) (lf 1117021358502264890) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321375) (lf 7674584199774221926408) (lf 15101321375) (lf 15101321375)) (node (lf 3408169) (lf 8781541985277836836906) (lf 3408169) (lf 3408169))) (node (node (lf 15944730714125) (lf 9150666008041444212760) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436416071) (lf 1117009263874179144) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 6051252709085342334988) (lf 128108608413863) (lf 128108608413863)) (lf 3391845))) (node (node (node (lf 9463472261) (lf 954863185889493046) (lf 9463472261) (lf 9463472261)) (node (lf 3288637449) (lf 1117021358502264860) (lf 3288637449) (lf 3288637449)) (node (lf 123709085556881) (lf 8486484176279750525014) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 1044923084546768918) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695919) (lf 981902375839809622) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 123151745286202) (lf 12282388627) (lf 12282388627)) (node (lf 8120967253) (lf 5682227753418909384712) (lf 8120967253) (lf 8120967253)) (node (lf 135255903944894) (lf 7305793446681575456800) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 7895918115861830975622) (lf 1035911484024553496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13356277955) (lf 1117004865827602496) (lf 13356277955) (lf 13356277955)) (node (lf 15101313232) (lf 909828288926007304) (lf 15101313232) (lf 15101313232)) (node (lf 3473723) (lf 891820490707484740) (lf 3473723) (lf 3473723))) (node (node (lf 10805829787) (lf 123151745237020) (lf 10805829787) (lf 10805829787)) (node (lf 120410282221763) (lf 1053965465221333064) (lf 120410282221763) (lf 120410282221763)) (node (lf 136905372803303) (lf 828755799320117260) (lf 136905372803303) (lf 136905372803303)) (lf 3309935))) (node (node (node (lf 1237127) (lf 136348502523962) (lf 1237127) (lf 1237127)) (node (lf 7315267627) (lf 981884780365283382) (lf 7315267627) (lf 7315267627)) (node (lf 14295916691) (lf 8486511200076538052698) (lf 14295916691) (lf 14295916691)) (node (lf 679987) (lf 7674728322658879438870) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 1117015862219309152) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 1008918473160097850) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 7453151213295266594824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 7674638258362913259556) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 8043699234030272217112) (lf 84122774184073) (lf 84122774184073)) (node (lf 55531042086981) (lf 1026940568519524416) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 6051198665889813790732) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 8781541999571487998020) (lf 3227975) (lf 3227975))) (node (node (lf 87045020344130017658339344) (lf 116553870278684) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535388872717) (lf 8634031101774372962380) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 5903633724897170210836) (lf 131407411962059) (lf 131407411962059)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 83572212432920) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1026937269984591900) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 9150621000632472748108) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 7305631310497920057364) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1400971) (lf 119855827861576) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 8043744286519220420662) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 9150621013826612281444) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 1044931880908357658) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 1080947480969052184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 1117012562409111610) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241755165) (lf 6125039683181291503624) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 7674737338654227218470) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 8412724187497681911832) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217821732469624815622) (lf 1026932871938015304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427854647335) (lf 7453160222693544607756) (lf 65427854647335) (lf 65427854647335)) (lf 3342681))) (node (node (node (lf 1597587) (lf 116557561364508) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 1026943867054456860) (lf 100617059360931) (lf 100617059360931)) (node (lf 62128917192781) (lf 8634085149367948017748) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 5903651740395191353366) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187975) (lf 1053954472319729740) (lf 1187975) (lf 1187975)) (node (lf 16107577518) (lf 8486529194683838267446) (lf 16107577518) (lf 16107577518)) (node (lf 9076798001593970114710) (lf 101165808181280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007723) (lf 7231916398394055458848) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 954846689523875864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292335) (lf 117653516124224) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 7674593206973476683784) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 909828291610361904) (lf 3260715) (lf 3260715))) (node (node (lf 10478164982626875768844) (lf 963870381587218460) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 44535120437257) (lf 1035945568885194824) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941383) (lf 828750301761896460) (lf 135805726941383) (lf 135805726941383)) (lf 3539301))) (node (node (node (lf 10000375941) (lf 1026920779927552054) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 981884780365168694) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 8412724221582542372950) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507124760752) (lf 7305658333195195957270) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214731789) (lf 1035945571099918422) (lf 2214731789) (lf 2214731789)) (node (lf 1466533) (lf 136347495432250) (lf 1466533) (lf 1466533)) (node (lf 8120868889) (lf 6493884492663606050824) (lf 8120868889) (lf 8120868889)) (node (lf 3326211) (lf 8781532972581023940640) (lf 3326211) (lf 3326211))) (node (node (lf 1253401) (lf 918817891968155672) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 1026937269984591936) (lf 13624729795) (lf 13624729795)) (node (lf 15101198496) (lf 1071957875511640072) (lf 15101198496) (lf 15101198496)) (node (lf 3309887) (lf 999907981276201030) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 4832362524) (lf 10671579287) (lf 10671579287)) (node (lf 129207314800843) (lf 1053967664244621384) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957033582820) (lf 7305703363693911605260) (lf 131957033582820) (lf 131957033582820)) (lf 3441009))) (node (node (node (lf 1140924421) (lf 112159514787904) (lf 1140924421) (lf 1140924421)) (node (lf 1351139265060618276) (lf 1053942375476953142) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 14698569923) (lf 8634103167064992415834) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 8781541974282720559126) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1080992562489983082) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 981901273039798330) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 8781316786604770230280) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 127555698196516) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462601) (lf 7896161310237346398232) (lf 101715094462601) (lf 101715094462601)) (node (lf 117111747289283) (lf 1026943867054456896) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426180) (lf 828743704692031500) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162443) (lf 1044957172494745668) (lf 3162443) (lf 3162443))) (node (node (lf 123705863905425) (lf 125351037042716) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912724082829) (lf 8265105227498765598796) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857656139978) (lf 1044917586854330388) (lf 130857656139978) (lf 130857656139978)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 1008889888475185176) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 1117009263874179100) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 8043744303011894837332) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833839) (lf 7305658332095684329492) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000833945388945089052676) (lf 123154631229512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8634040096878999814198) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 8855491124144743727206) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 7674737332057157451802) (lf 2023639) (lf 2023639))) (node (node (lf 83418980732527781374738436) (lf 7527091320773662916632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115739) (lf 1080987063388209210) (lf 34638576115739) (lf 34638576115739)) (node (lf 105784551419033653416149022) (lf 7305631303900850290696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 7305703380186586021930) (lf 3211553) (lf 3211553))) (node (node (lf 86871821664394) (lf 9150593950447406153752) (lf 86871821664394) (lf 86871821664394)) (node (lf 963883583311200390) (lf 1117004865827602504) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407277777123) (lf 6125012663782550487052) (lf 131407277777123) (lf 131407277777123)) (lf 3473755))) (node (node (node (lf 1409359877) (lf 123154631229468) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1117015860944044060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901283135817486237712) (lf 8855464092651374805076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 1044919786011836438) (lf 1974385) (lf 1974385))) (node (node (lf 1302667) (lf 1008922871206674439) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 8855473083357955145782) (lf 1466419) (lf 1466419)) (node (lf 5839167513) (lf 936845487368699952) (lf 5839167513) (lf 5839167513)) (node (lf 1711434936395595868) (lf 855785095008075808) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100615582834835) (lf 1116976278525132824) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926223028272) (lf 126450682888256) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 828759097586614280) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 7305766433879904206896) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 1053942375476805660) (lf 4228128799) (lf 4228128799)) (node (lf 50033081294923) (lf 1008926169741606984) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266394310) (lf 7674566187574735667212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 9328656442) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 100060390490166) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 8855464093750886432854) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 7305703369191469744150) (lf 958547) (lf 958547))) (node (node (lf 5435957257) (lf 1117010364661170262) (lf 5435957257) (lf 5435957257)) (node (lf 1515669) (lf 119852807815226) (lf 1515669) (lf 1515669)) (node (lf 8120770585) (lf 5682263782215928414216) (lf 8120770585) (lf 8120770585)) (node (lf 3547567) (lf 8781587015776552484896) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 1008889885857742872) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 1117009263874179136) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1044942874816839688) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 999913478834339920) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 119852807749660) (lf 14966579351) (lf 14966579351)) (node (lf 8634058124478226456714) (lf 1080990361923141704) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1925227) (lf 127555697999884) (lf 1925227) (lf 1925227)) (lf 3359091))) (node (node (node (lf 79791760533807327459983364) (lf 123154631229504) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 8043699250522946633782) (lf 3288719403) (lf 3288719403)) (node (lf 6241820741) (lf 8855473103149164445786) (lf 6241820741) (lf 6241820741)) (node (lf 135255098540210) (lf 6051252716781923729434) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1543675923) (lf 819738698689249304) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1080980466318344250) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489179290) (lf 6493929528659879837704) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178773) (lf 1044928583178731558) (lf 3178773) (lf 3178773))) (node (node (lf 101715631349897) (lf 8486457120597125791768) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747289221) (lf 1053967664244621376) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 7453151215494289850380) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457357) (lf 1044949476047454278) (lf 3457357) (lf 3457357))) (node (node (lf 123156108132496) (lf 136347495497756) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362968260748) (lf 8634058123372137234508) (lf 114362968260748) (lf 114362968260748)) (node (lf 1071985919098699946) (lf 828747003763834900) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 100059182235655) (lf 1597573) (lf 1597573)) (node (lf 827429) (lf 1080981565829988380) (lf 827429) (lf 827429)) (node (lf 16040714443) (lf 8855401042256591503444) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 7453367392674450538516) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112159649513604) (lf 128652189450312) (lf 112159649513604) (lf 112159649513604)) (node (lf 1450033) (lf 8634058111277509328950) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 792708309060026376) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 6125057710773940551712) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876933) (lf 8264961083723387158552) (lf 10268876933) (lf 10268876933)) (node (lf 11585104751532957909018) (lf 1117018059967332410) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195727) (lf 6493992579054663139336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 936849888971980842) (lf 3227943) (lf 3227943))) (node (node (lf 981871590588432522) (lf 8855473066865280729112) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8486466157489704943750) (lf 1026937269984591944) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 7231817308207136849932) (lf 131407277777095) (lf 131407277777095)) (lf 3342687))) (node (node (node (lf 2483134469) (lf 136348770959388) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1053968763756265500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573325) (lf 9150639019429028773972) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 7010483406417541988374) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1433735) (lf 1080980468130512980) (lf 1433735) (lf 1433735)) (node (lf 1499315) (lf 9150666024534118629430) (lf 1499315) (lf 1499315)) (node (lf 8120885321) (lf 15570763893) (lf 8120885321) (lf 8120885321)) (node (lf 16510730462) (lf 999900283084193824) (lf 16510730462) (lf 16510730462))) (node (node (lf 118209782161559) (lf 963853888912883736) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 981896874993221696) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 1044931879700398088) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522871) (lf 8781541988576371720240) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 4832313372) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385855918090) (lf 1080983764853276744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870068535266164902) (lf 1044925282898968588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457387))) (node (node (node (lf 188423) (lf 119855827861562) (lf 188423) (lf 188423)) (node (lf 128654538793098) (lf 1116992771199598646) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107586627) (lf 8855491115348650704982) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 936849887629803542) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 1117012563415990362) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 128649974579258) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 6493920521460625080328) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227913) (lf 7674611236765148987428) (lf 3227913) (lf 3227913))) (node (node (lf 2214797333) (lf 1080947480969412632) (lf 2214797333) (lf 2214797333)) (node (lf 55531042021443) (lf 1053959967663112256) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 1044949471886704648) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 1044942878440718398) (lf 3178821) (lf 3178821))) (node (node (lf 35736342732825) (lf 128649974513692) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535388921925) (lf 1117024657037197384) (lf 44535388921925) (lf 44535388921925)) (node (lf 58830516477995) (lf 1044943974596919308) (lf 58830516477995) (lf 58830516477995)) (lf 3539315))) (node (node (node (lf 83572548509830) (lf 112155286896651) (lf 83572548509830) (lf 83572548509830)) (node (lf 3154468903) (lf 7896161326730020814902) (lf 3154468903) (lf 3154468903)) (node (lf 14295908500) (lf 9150666044325327929434) (lf 14295908500) (lf 14295908500)) (node (lf 2023543) (lf 7010483408616565243930) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 918817891967795224) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1053959967663112250) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 7305586267904576503816) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 1044931881713664038) (lf 3211543) (lf 3211543))) (node (node (lf 828746454143238280) (lf 8043744270026546003992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 954875284410613892) (lf 1117019159478976576) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 127558718603460) (lf 8781316788803793485836) (lf 127558718603460) (lf 127558718603460)) (lf 3244369)) (node (node (lf 2617548835) (lf 1008918473160097820) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 8486511192379956658252) (lf 5436465227) (lf 5436465227)) (node (lf 893035) (lf 7674539170375017906196) (lf 893035) (lf 893035)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p32960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8da1eac09107a90f6604883d8847f01a411f423b80d208ea11cc069047108f6034823c84b7023c12d425d811e097212fc08f04bd3e960478fa484c3023c130439980d60e620a2c0670289052e033814a829b019c0a6407f80ca01fa04dc08b01350276045809c8293019c0a4414780ce051a0ccc08d0331065e0468196833b02340ce439b80d60e6a1cec06b07390e5e0358396a0eb05a483a50018d1e40027ebc34f1fad3f160258fc4a17b03ac81f50bb853a418285cc067039205b40a247218392019c0b28720a16f159c01947358fa61cd204cc08b013142d60b7807ca1671a4435350b1829e01f2857c051215b022c0708098873f01ac1cf50ab88d213e2854c6210d891d3e3ce874e8eeb1d443ba4feb80963faa384c7ef0e11429e07b81510259429604681d3213d3e9e10382248e5b1cb412b46f1811e3e9a271c4e309be3ea2055c6f10155428e0258fcca14303c420a80c8a13f03c484ec4170191426e31c8436a133021c82b44918922123c7d450978ec61b6a84ac05d0112412c84450938faa1d743ad833ca12301a42d3839ca0d341a40f550398a1e3ea23b8c7f10ee11d9e047828b01910f5e04883d683e703b40f946ef815640e409746eb81561bac37787ef0fc21b6c3b38077000e0e2a1edc09107b5423e034828d019142360de808501f60b8c82b508987fe01741a29088a1170174844c3a90719421e3bd84368deb1bd4055508585b20c12841c05d02ae04ba840c5dd078141c629e9070a0ff1b7c3bf507d8dd602aa3ecc7f70fb219a283dc30b060941e631b82b28e9b1f143a650778c920ac2818c015015640c436447618fc21d8283ac0fd20bd1db63a8876ca0e7191415946ed8dda02aa7dfc0ab1f7e10d2838c0ab08763efe7df86eaa0df0a443255035840e40d2836c4fd08ba144c273502380d2408a835c2a306791d0e3fb8742a0d31c0438c50538116038c82950678fce1d5a368c6d10f05419635186b70fca1fdc3fa47298fa61ca2811c28d20451e4e3fb87928ea71a1435147418e8220043a947e78fd21f9a379c6f30155418e19b86d98db21d0237cc0e120491b7637c87f10db9418620c80c8a09b037c826505f80ce07541788144a0bb039c0f8472d815640c4396505b809601f282cc2010b1a08b238fc7e10e3d1b7e3f086dea0af017c05590390269415640087408dcf1fc43734fa98cd21adc7d487d6a04f19a481387a4a0a7014404c50518fe21cb2827c1b3034602ac04b86eb0fde1b92826c08b008e0262825c76d0da302ac36886f4a0931bbc055504781560e3437790458fc21d9a821c34509260e4a820c0fb206d40fe0258fc2a07b024420980c8a07740e40555037a06e02aa380c7e10e0140e638087e10ddd40de3788fe10259409604590248dfb1fbc37e5035853201a417782368e1b1f143865033837604b238ec7ef0e3901e603280788e171fc438547638fde1d8a818c7f10dd940be38a81e8833702340cd502d81620ab2390c0fd02891c0e38187c50e4140ae37e87ef0db5079e0f381150e2e40a63f886f8a04f20043eb4fd5811e409a391c0911fa91b3636687228f771fdc3dd5027852a097a0cfc08d020a067a812c04f0131408e1038236a04301a414c820704711f4631e86d58daa1f4280fc04d1f6d4076046819e8e7f189436046d78dae1cfa80dc1230305406610882130ced1d4e3a98338a02f04fc1835015831206aa801d0030e811b4e3f386d30eae0cda809c693061a1aaa808c20b00651b6636c8752a01f0ce4174900d8ea61ce64008738a01704ac17447db8fb619a23c3c7e90f0d1e463c888010e21402634686c0a00f1e643d18748a00b20043c8500390021f8a800c5c70d4d3ffe07682ac9ffb1b4c39e82e89ff7139c33487950fd21f6a7fcc677005a00bc2b54ff7842e0a5c12e4ff5852a096a7f9c29304b93fc61ba83f288ab0f2c1f9444d889a02d422a4fef8412096a7f6c49f092e043a7f5c06501d201e203ec06500f93ef61a78fbc9fd3024420d834f07b53f9e1d38d5c9fcb01ac1cc869b072d3f8e3b48fe18f8a1c0a7efc3990b4716642d186769fbb02ec06080329fb719ec2ba8fd98d6e1ea43f487f88417082c1068676894f1a6c253806b08360e627ebc06b08360e5a7eac41d07b53f4e21280c89fa3040c2394fcf839a14d27e6c0e700ca05dc03c41fb815e02f40fb41f583f602c40fa4fcb8d1a1aaa7e4c0c303ed3f1e34786aa9f8b0194074807a9f87019403d4fc181da0aca7dfc7ef0ef53ef6048841b07a512b6256866d094d3ed604883491f693eee20a8fb980d60d1c1cc4fb780ca03ac03d4fb587da104c1e94fb3882a0e5a7d8c6b7066e1fd43fb87549f5f088c11080329f5b140435883b90bfa3eae27286b70f223ea640087f29f4f0a5c12f4fa5841e096a7d1c6790d4615c47d0c7e50f4f1fdc3d34f9f84de3e7635b87350fa61fea7cdc6750cda073c0e883049f331ac428083b909d5066608681989f2f19c433685bd0b6e0a6c11b4f959f2a30c425a8c529f2b12ec2638c1e9f27119423380329f23181415386409f1f1acc15c832506393e3627e86b10a2611742724f8b8c06141c1f44f899f1212ec25f8b329f132cbc2688b5a9f0f3e1c53284d115213e1e25d84bf14d13e165b18b7509722cf27c1c2a70c0a09ba7c0c22b04913dfe21684331809) (ReplayFast.packedGroup 6 0x476c18951ef854e3ec28f6c63d23d71b543f551db8d22476a8f4c5530aae2ac28f3d097071547960ad8d608dbb045436e8076a3c701ac25651e188461afa8efc0ef01c235e28eec3a90721476e0e58333209e02cc0fc51d985320cca8ebc299046d475608585292039474e07b80fb1ac547461478332a39f042c80e51cd83960cca377c05f0ddd472e02c8032a09f0ccc14e904ea393158c8e3c69d0ced471606380b5238708e400e8fc2a383073c082814ca37f10841ce51b1883646c281dc1b5207604ca15ac1d1052a0cca158c28d05610abe15a80b3055d46f62a98570a3771ec43d251b98d26172435451b788d213d28dac46308f946ce14b8feea3630d3c1cc51af8f521ef21c2c6910d550df61be801f070946b63ef86d50c8146ae1a4837e8d570c4435551a988c611fa8d3c4630905469623191a386ea120a8d0c69f0609467e2308480a33b1f7c3df85e4a337118423f519986ea12128cbc2bf05b946561ba8582a32703fc0cb5191888a153a8c7c69f027e0c128c6c55b0bdd462e1e584f2a3131c4c3fc51878d3e04fc25451858abe00ca8c1c55f0aba00ca8c0c46309e545fe33684f2a2fb06b40ee8548a2bf13fc8af517b8c5203228bcd067067145de2228546a2eb07742a55173853a18d28b7d16f09ed45c61ad83f2a2df19b4361916d83a244da8b5c7bf0fbd45a682a8710a2cf156c2c047778eee1e5a8b2c1e30359458e20b844b0191458620f8634a2bf116c275515d8d2e1b1a8adc08b01c203228acc347072d455e2c987b70fad0cb618c832ca2ab0f5c1ed834907f5430e07790c28fe3017c24987f11fc604d2372c6fd0dc9454e2b085eea2a300ec1d2838d212f425c03b514f87560ec479c514d851e446a8a5c021203913be0e78105032d06662778198a293042c0cb514781d245160268fc2a2870704171812ca28315f41c0513f88d21474279513d8306051289dc0ff2273071c0cb50e5868e127c8725137832e066c08684f2a1b703b486d513581e20aca85bc569216d16be2d485af0ced15ae2b58676a267053c898c0ed03e144be06181f08c8f191c159512d8d321afa895c5230a8d44a607681f101860ab2893c35306a219da396c08705020c643965125869a0dfa891c41507314486230847c8f2b1f143ca84e4a23f189c35f502d818640b288ec16f00fd446e0789076a23310841cf511781c6409288ac06703aa0322889c54503f1444634b85230d85436e0e490daa21f075c0a2510da01a0cda885c62d0d7d20e62fa8838a213005c04c51078ab615fa882c1d5051e433a881c6210be544061489072a1ff0a3c7ff50fd83b20cca87dc319037a063a87cc28f03b2427a7e9c1d91fa543de2b085f4a1eb150421a50f3851e0ab2878c0fd029942ee0ea8067217543be0f480970dce1c5a876c34d07053f4e14e8fd2a1d7156c2fa50e98df61ba2873d07f086943962108396a1ab435408a50e38c6e173a870c04900f9437e0d38114a1bb0b2c33b50db82da07c286cc0310701435e1058224a1ab1bf437b50d3892604d2817c7a3205d421e3d19086a1a31d2c33450cf85e20cca863d0c7066543360b981f0a1970c6c7d450c986661a5c863c29d0d7d43161a0838ca18715140fb50c18d2e1afa853c75b0d6d42862be8382a12b4014272508d890e0e5a845c6e90df60452841c6d70cd1026e07283f1013542061a38382a0fb1adc3ad8338869b0d341a58676a0b31a5c827c5230d7d410e02480789fcf1de43fc4fdf82ae40ca7c5c0e501313e2607081f09f0b033c827480180d63f7a3ffc4072129129e25384a88ffb022484047fb8822146a3fbc28521191fd603190588fe3102482147ef9f123e123f4c1b5214d01ee035807a8fc301ac85047db836a420a3e9c40121151f261d98fe680ef017403b45e58d5e17922f1c6af0bc5178635785e089d31ac427444e58d6213922b9c67b0ae5063e042818e832302140c84193810a064a1c7c063071d0e36031838c877b02241de438b80c60e2a1c9c06307250e460318390845b0184116413580be04d2097c05f025d04c602f81308267017c099412d80be04b21ddc08907750efe04483be812f020c04b47c7885e3e2a23cc67d08f1095e0438256878302241e046a38cf21a8a18ec6b3063913ae35884ea89cf1ac427343218d660c8218fc6b3063d15d633d85748adf19ec2b745718cf615c23e2c7e90fb51ed63f487b48e7b1fa439e47a98fd21ea23e0c7f70fe91cce3fb87328d971f8436546fb8fc21bea3d1c7ef20f91dbe3f787c08ebb1fbc3b7475b8eba1d6a3a5c75d0e951cde3ae87368e571d7439547998f461e623c5c7a30f151de63d187788e271e8c38947bf8fa61efa3dbc7d30f6d1dde3e987768f571f4c3d546cf90021b3a3dcc8010f711ec640087b08ea31d443e4479f8ea21e7a3c7c7510f1d1e0e3a887828f3b1e743e3479b8f8a1e6a38dc7c50e351b263f886c88d6f1ffc35b47f98ffa1ada3fac7f50d6d1fce3f986b68fbf1fec35b47dd8ff21ada334c7df0cd11f5e3ee86688d9f1f5c33440158d9e0052365c6cb00291b26364801486570c640de8281065540ce07d805f2065011e06f804700f1424620a9090a0db1ac483650bf8d221aaa7fbc08f1fed3fce0478ff29feb023c7fa4fef811e3fba7d9c06b1f650f4e04883d2813f022c04f423780d2)) (q (ReplayFast.packedGroup 6 0x18ac5c042fb9602444429191b703a20c8c33f82fb209d1d1e58091110646148c34086830d0a197c33f865b0d6a16a461384dd236e061418f87470e861efc3aa923724660bee17d917506710bee580867f1b5611a429191b720b244fc20f911103a20a7417d84af244201ac1a7862b0192111c1ea42fb9602416420f9111053a19fc17d9115088e19dc625c41f0bce0d5c1ea472189de12a22d4c52320b244448cd81ab1c16151c39082fb08c2129423e8fbb0b5219da613cc2709fe140c50a4c27984e14345154b018d021a0c33f8c5b2472312c29086c30d7e0c8c306862b1602317c91d86b5247a118c60f850d143d48f632f865b09ea13cc0c283b5063e213c2f0523b8cbe196433c921aa4731a043418c5b0cbe19fc32e865b247a2c0491c86bf0c1a18ac91d523f8fbe1efc2f052398646144491c831f0e921e642738503143d48f6341865b0cfe197c3408c5b0d821834315923b16011e5e3df8796a477317c43b92398312287a91bcb6120b218345be862b17022b3491ac2510bc548ce82c860d156e2a84315913f15760ed42f0523180d208e401480c89ff71f943d3856e8f23140c35882b903123fea0d6c4e70f2206b2917c625245b1a5435f522b88c248a634f8676a367181c8d9522788fe12142328380a44b1a4c2e786a6a44715542b7522188d213cc8d884aea3670d8c2b751ab88c6151427a913b235145ae2ad90eb215746cc2f7504b87960fe27f3c5810afe01648d547c78a0e3f9c3e3500f8c1e155c2f0500b80a6027a785c091011e43da124c7af0e56092277acef51e0a17747854f238f521f3a2a1c5110a85375e7918dd704ca3cca7fec6890aae3ea27a1c3230e7f1a5439f4f1b8cfe3afe19186c09d23087c2ba4e7f86460ca26c0c5fd1b0139ee2a9867b1f51362e73d8d9107be362a73dc3e107c6399a717c64308a5382e23085231bef1a5c25448478122023c875808b0056006442345d98c161762455ce091bee068c6b7484787060fe20c3c50f0a0622aa066c847030e0c640664e059c02068c6b340cd8116023406681869bf30244045844507ed379633c90649ba715542b84dab8122023429084f6908f023c4238dab0346069c7024dab908e022c0478d6b034236aa2ecc091011e17fc30485d89b630ee427248af812202344574d9d8d16402a6c0c55504a20ee42f248af88c613e2066cd9d05c6379471781a91b0102064578081019a009c05b8145029a02e41998dd31b620c4441f4df58b921a9a2cbc5970ced374e85f883f011a42ac47081891d2136c60b68169030d22be04080cd004e02dc0a2814d070a22ba6cec08b011a39e46f981a91b2d22be42a832510f522b63ef86d50c7521de2ff82510642178c427c7bf0e8d1f463e887de909b1f7c425c7ab0add211e045808f011a366473d81a91be9210e3df85e2907345ac2f1463f8fbe1b5431f45d9915e43ac45644df8122023c88143298d66486a0c3c08b011a0ca426f4081816e009c0a690ab010217640c343298652382c0d38db0830f033441a884b0d0a0ae409480b9016e022c1998875064a061c1748329063e200e3a1873a8bb302dc013814d0102466c06680b906661764888900e8bb3009c05b814d0bb2444475f45d9825217640c4808b011a37e46ce81a9030e21da2ecc685057219e43598091011e20bc414845b09fe0c94174873b0e861f643e08f8f0aa2176441c44df900639fa040c0b701720ccc04041ab8a461522040c027016e0534855922103560204048808f0bfe182442788528357009c05b814502d2033409481ab0312412c040c0b7004e02040a2426b88a60fda0d5c8290d0a0ae433c86b30122022c047808d064a3a441748f1b1ba63d0c39e84df04d61f72040c123016e009c0a690ab24421c840a28169022219e406686b30102208442388430a06062422d87f90e261e640d584e703c614442a4884c810319e4359812905721a14040882f105213fc1928ffd0fb90206855808110ef444443b52218e42009c05b814502d205344258835010221d2855c091011a42aa825c08b011e02346cd826b1d11213e875884ea01f211c263884c90ef21c426388769d7f3afc2638871064a211a75fc877064a21320c3c68505720c9480740cd904a061c0664da3835206846d148638daa1f7a420c7a70f8219842b84187804e02dc0a2814d01720c444348333030d200e6fc81a91b390ca60d081a31ae1061e91084d110b5033601380b7029a033485f8868819b215c4208027016e05140a680b90666024404680cd21560202066c0b7004e053405c8333015a44440fb40818116488c066832501022182066cdd303463ada040d223030e200c243809101160204194911110c6078c6d78ebb034e13847048ebf02ce127c6898eb9019a13441a2840720960e2a911c08d1cfa3a440f1832524434444431521f8526083c11c521d851a485290dc5ff04a21fcc82a831ca433085410b8676a42f021c13b86f2a42b081c11c521388160d142c68392a42316341c8520f81f61bba906d1b707b5482e29c85189d9714e42a08ecaa413175c12e520781da48160e580c8a4071924157520181da073406451ff88460e728fec28b1fdd47ee0e591d0a3f300bc8e48f93024d47de30091bc9f433e8435151e380ce478a8fac5550ae547ce02c90eca3e30f841ef8d72a3b7) (ReplayFast.packedGroup 6 0x446c6764e299c4e0eac47180bf00d6446c71448e380d63d1c1d588e29e8f01ac032929319c9389e1028e2705ae33aa75cc53b1a31389e05f806b1c4e0b5c88d927e9c5f16344674e2785ae144406080bf015e01946a6864908a63f042a44ceb80d6496c674c3ab07663d32673c06507560e9c6af4cdb87623d92102ce2707560814713806b19b6335c1d98ceb1e99336e66d82051c4e33a42a2806b00ce01941d88ce724fe3d1c0c08eb924964a4422283751c5e204c25f8fcb10354a4606080af24d6114292ec29f048a3bea674c06b19d1389e1028e2705ae496e03580651a8a0e9c6a44e27840a336c713806b00ce01942a28ce71a8a33e468981810a464a5a92acd5d0746355a866c68d0d4d3e160ac81b503d538be92a925d0b95389e0328d4b017a02bc86685489bdb02fc05782b29a0b17ac12e4ceb84860b647794ce985ae3d3a673c2d70409336e682925311ca336c26588b899b7341492988e5040a135c091881699af01ac034925b1e1d16fe1d98f76840b0814035806519ca16fc471c3b31c4916fe032806b040a339471380671bda005c2df854502f6056c1d88e1d19ae204c25988112352452c04d806b1bfa238c7074cd780ca01ac67280671bda056c2a2817b1c1e009400b919b0a3a0dfc8a583f11bfa238e4718d748b7f08142df806500d633940348e17018202bc2298649048a3862102c3ab0409238e0d18804840b0194675929111c6494c34886a7074e0e8c1028ce919ae338a471c06519da34140328ceb2522336c67388e32525339e0338065252a05ea471c06500d2337403580671c5e33bc2c688e30d36170433884aa99b701941d383a319d233b4671820519ae205c26b88e499af019402d8025002e14748cd92951f6a42841bf8cd919ce336c1ee83f1229602242038cc31f0a335a948c06519d64a4492b806500ce335494a929719b10816032806919ba02fc057828704f233bc8398cde8407081410186cea52f05642468812a52b1514949c3a719d14a460328ceb00ce3354682929119b20e9c2468ce90a8a2322948c06500ce07740bd528f8ed241147f09049001204ba682c53724a6134426284b91182341446a528d8aaa17ec2b8528b8ab216027c2c03f1f094a26338866b0955491e05f80af055934c69238d30a50f17542e985590b054a16278901ca50702147c252818aa615ba92ac69b24a916fe0358e288b7716fc33585baa4ff0eac7a8527d89a2206a93dcf4b074a3d4293ccf4d24ef0e947a450a1804a005c8505239a47a48e293ac00d072549ae03580691e063cb43248f509dd749ac03583a700ca3514932806500d635147a880691e06090c77592378afa48da939c57d044944260579108a1d306a48745271832e36866d08e83034e36d26d0c1a9034236828d1c461234549be1e585eea4d70ecc935526d85c60a1481d526b874e494c035806509a21314269854109722354460881b1a2e05cc8cd52458d2a4912907c1bb241d452e05e914a9a0b1a5c92a4cc9998e336466181a319ad331e6638cc9034e3412663c1a90342331a874c09721d2045a934d2651a89499e34686a89d231824748524d80ce0194926484991a6171c424526587520ebc7a3526383f60602929cfcb06221a34929526185520cf28a8c34122a1497e43982a911a53bee035806900ca34b476dcedb048e3bea92ec69124a9496e035806900ca0e9c1d98d2ca4a7496c92b925524a5496e40b9257101a49542628810a4b3336c0aa8cf2a4af495c92c88c909a6222a92cc4bd0982224a92bc817101a12e4409525580d6019c23084aaa4a7494c26684c91125494e45c84d311092126467822b109149460ac8cf8a49b37ac9268ce100ce0194927c15119f149360338deb00ca344a925c021002e049a6f5d24b02ae05746f5524b9c12054c71e5249845a1c0c09a41f9817a02bc0fc5247848234fa6f7c15702ba37ba922c06b00d218942df524386464022323c0bf015e191a75cc06b00ce019472e8d4502ae3ae291cc06900ca34ac91c8ef8a4831a243c8523d848a090c771523b8ab216f2796c06b00ca35141228f2ca473091c76c5237802e008c1124e2f818202bc71752338dc21da41d4838b000e01da806d00d0671488633886750431486e50e84bb145d45f6026807ca2eb007c012802b00621dce7c9848086d70ffc1ef83bb06d61d863b08772a22b3f741cc504f88460e627ddc5610bed382e2d392149a170d241e94c9781f2069c0c84c7b8d321b0262fc27d01a2412262dd019046d2c062708192956f06ec07d813491e311ac477c3570ced23b62788fbc91d709fc11647498212126c0a6474789ba06240cd8d0a87cb070409a42fb8cfe2c0417d85a915ee132c57042fb8d0223bc5208b012222416414e868111de23b43428c5b156e0cc44758c970c5a032417d8c770e8e0c8c291865f0cba196433c8189063e1d243a587130f321adc27583b507ca317c60648ef96024444342868120b2316c55b833105f61d1c191865f0cba196433c86310c5631ec5228189063e1d243a587130f321adc27583b52222416414e88ef11e2032429183e51822317e223854b22b60fda1f2c3e522f9316e3a38b0122220c8c91d42fb8e8e2c0488883230a46197c32c8679236e061418f87430eaa486c58090590d020bec62d4ab7956e18ac55d4c5b96fa))) (q (q (ReplayFast.packedGroup 6 0x240267cc0f101da153267ac3a919fd1f2634e85590b6d16fe2df87c91abd16fe1d585be99df30ec1b38c0e99d73c8c31e4ce98e0604ca673c57d19a308241124cc788c613d2472c1d32325237e281901491ab19dc1a688d38aca00ca468c34307be0eea467c59f209d23261078ff2918315f402c82249173074414a90ce90e73b6c1228d5090cf44b4199485d86221aa2424c567079217ba41ec66b0ce24064418c28d0471205e0298098902712dc25e84c31865204603f807d016a201600f83968e8f181c2b741178d02154c7fd86a28047045c01183ab00ce01940348cf5074e0e8c6808cfd1a0633bc67b9237048233ca38bc24119e91b9e16a858287e300f471342058482343a0b9c1b501b21bba060c2df0569016e7f18392804b11cc33b402380460eac08b4023822e05cc088848d004a081446484d100460fc492b4025822e0e8c1d3806500b635540348d2f19ce05cc0aa848d0046044405f80c10dce153c0128813061e21cc424863705523f0469e402580d2019469780bf004a005c8cd90a10706349c2e48fc1048234f2373c065017a01ac03388d5095a147441e88df0e8e219a060c117074e016c0b9848d022201ac03384cb1172030429184ac818302f403288c510621d1c42e405b82e6055408b848d0046044402d81dd01821b9c2a291e310e620c418888d5099622cc45c847f118a19b435885030e2e0ce419186c28e2f19e43aa87570f821f9c3518681119e1afc315922f11a217e446946e7840a232426883f186222352102d19b24a60fc426284cb11c903060358067102612b42a2820480b70554246811100d6019c032817b102612b4102851d00b634248a580c0840b205c929927c81830194663880480b7019c0358813095a04448cf8811098a148c40b4023804605cc088924d029e38ba011cceb00ca045c102817300ca019c3738cf901ee045c6848cd1007a03041ee83ed1a8e101c1a280230dfe1c5c0dd8f2d1a0d008e03480651a5602fc02d80230ee21b241de92091a691c5e373806502e6019c67c811701ee123409740c18dce045c0b98111018202bc0338065004a005c227837f23361c5c2a2817f1a961224409471780ca019c3738cf9022e05cc0888179252e344a373c117075201ac034801700461b9c93c8f071eb2090c9398eec8dcf045c1d280bf015e01ac03486e724f63c0412290771e551b9e3738cef246e48e2373c0691e1209149238f3283f3124c0974117822e05cc033806b0e2e39740a986e700ca0444674817f03f215148f188c11e9d342600b809a99ff3d941d78f768dcf01ac3738cff248e3ac267fc6e7022e01ac03482451d511b9e373854f19fe1c5e08b82d5248e1c5a67fc6e7022e05cc0ae811100d6019c0328f4d02f23bac40b46e7817a01ac03380210dce06d40d981971c651b9e88480c1015e1b9c22783dd022e05cc0ae803700d601a40338cff1c9e370c07b81a92116334a67fc0c1015e1b9c229811724d60914121806b05aa491c7724717a4ba01ac6ad46e7815e005c67f8099022e05cc06980370e2e1b9c03580c1015e34246a2809707ba1144935924705aa49746adcefb1aa3090c7724d4580d602fc0348dc3048a373c88d8dde9a1302f4035802124e133fe29b811702e6057406980bd00d600840f4910924e123062458812822f05cc08b88c099a706a466946c9810e08043644cd3819e025a460c06500d6019c67f815500ca01ac05e80211e063ae4032806b00ce33fc07b812f0dfe40a400b80af19a603dc01e90de917301ac03391a9116612b428e925307e322e426888c0822f05cc032806b00ce33fc6a280bd0042385c1f88155091612fc2598d5b0a9e34246a88eb900ca01ac0338cff01ee01a469691430dfe40a40578017022e334e04c8cd2822f00f40d381169a13019403580bf017a3cb468483330a4202f405781f1061e237c41e818910cd3cb605e8021032d3c0e032806b00ce33fc05e802103763ae60cb8d089c5f02f405781f09c4f06a487743f187e2389a40dc66d08fd0fc60b9806500d6019c67f8e171c5e345c0a880f702220304057881b08a20f740bd84b3102212141f88cd3007a033c874481b82e60194035806719fe385c7178d1702a204442228e2f00ca019c00b817b097e12cc40d88110b92489a717c06500d6019c67f85450916356a714c671090533961ba8ce49c4f01ac0328d5c9c2f12e425f925311c933be3248dec99cb15642bf4ce38a2e1e7c3834cd79ad21b461228d6c88731b4421c48e384a23e3a102c3ab0746350a0b9c2051c4e338c67588e319ae339428891e300ca0e9c244854724ae23240b98eb899cb01ac032851123c6019c6ac8cff0a72122c2a388c899af01ac1d58cd70766091479d4ce399ca0eac6714ce599ca01ac0348cef05ae385a677ce2719ca01ac67782d71c3133be1228ce299cb338c713806b00d20eac7968f0299c7389c102851123c601ac0328ce31a6e351424483a31a9a350c672925f00d20194695806b1a8a009400b84450c860e047178d4e99cb019c032926324ad338e16b8e27040a14448f1806b00d2019c0328cdf19ca338466a8cdd09260e8c6768ce31c52497c032806919ba01ac6728025002e1114321838119de38be2e18e2e9c530304057845324ae232431b84d111aa0c3c4244e27817e019471388e31c52) (ReplayFast.packedGroup 6 0x2eac25b8956a6bf134c5d3535d8daa1d629adc0c5089d4d661518f80a6af183428892b0a6ab11ac7d7463f854e18fa9a9c6950d8118fe31f8fb126a31834921534f88d649e28f5d1eb0c8118fe153863ea69b079495dd2bb0d6d4d2e2358676a6930ed48af5347854e1f429a2d00509cd4d0e25984cd13014d0625c84d312dd4cfe28883232141198e1dc8f9909d2198c28885e10c1a4ac299ec2a70c791f2e3d887ca8b7b081c2de533b883a0f5299cc46926094cde30585ff17cd4cd622d8f98a6670074018837ea38f15648e35331970e141c5ce532f8bfe182c600532ba65647d2996c4c70996133c4ab532b899213345e55329955a13145395323a6462d32993c2a3066d4c8e2688b2ca6432a0c2658a68a3eb265c4b084c512f909ae0458091015a02ec135480d8046203283bd32320ee47d49905323a6524c9c9915329983230cc25f8b9ca64f12d42658baaa64b11241fb5323979612cc62a5321984212e45d3531f883a107c958531d8aae183c2f1531b89aa12ec2688952a633118493c5317a62e130c26b8baaa62f255c25f8980a62b02d429a53138a26318a92fd25f07f14c461fc80e508a54c3e0638534a61b1fcc8028f98a6170d241ea4c118bfe3042820c05f20814bee2ff92faa61317fc3058c128d5b171435653078cda1a9a982c5bd0b724c0e2118396a6031f0497fc75506794bf6306863ca5f7181464e48d58d2a2352608c6050c16304297cc5090a0e280a648c6050c12324297bc50909fa28a297ac5d10ca14bce22e84e4a5e304ac6c152ef8d3a4bb62b28676a5d74bac6368503146d4bae27e850914591ef63de92e98fce4aba972c6710cda4b92973c9d709fa2762972c2330b814b8e1ad8fa0a5c3118c23e91a90692015c1c052df96ea14244f152dd8ab2170c2bf52db8d3619da96cd2d9140e141c51b52d98a1e14246024bfd97fa141c2848a0096834b645a0850f13b14b66283850913a12ff65fe850f145d4b5e231805900aa120a96ac2a31f61308e61184fd0a062832611cc230a12282a369c6d30d453e862fd8fa124454b4e30487c0a5a31ac47d852cf88b611646264a238a1a288a966c79d0ed54a6e94d83d6944713fc2828a22a58b104c96252cb8f521d5a964c05907053e8e10f8fa2a58f131c5db52c5888a0f5a552c4c715494b0e1208d68a583116436752bf8a0a26ca95ec5530d023e8a8c2c5850b020de48c2506fa0de194295dc75b20d537d63488df4a57311a48c352b7888a152a95ac5c70d514ace222864aa5631a3435f523f8c1a48fa832c6890cf64192957c6810d454ab694d83d4a557014404f48ef86aa23ba954c4b5098e313a94dc0c7016a4a6a603c6090c16301a94dc2ad25354a9e04a83eb8ff21de41f54be386fe160a4ffc9ff17c627e42838a0c97c714242878be293ff142c282850d13fd4a9650b850f17d54a8e0f1907ca543104c2a3529f884e151a94ec5590b86160294dc413083e193a905c5fd24154a6664284b118b14a5e1a7841b07a94a5625a8a1aa52712d462848938046224a948c6af0aaa17ec943cfd90ae149fe35785550bf648fa93ec4bf12b149e634b8676a4e31a3c2e0526b83c6077c4c75263831227ba92fc3db08260fea867d0cf13b5497626884d512b1496e89d8548a4af008c452486b804621aa929d2870b0949368038320a497077419c523986ae0f6a913c6af0aae1a043ec92269d531a542ac85c08caf107c14b92388cab3aa432a86570bca1e5c2754ea98fe643bc8028ea8a48f1a542e04e2f8c1a38ba91cc25d00620f6a91bc4c709962f1a919c4c709962f220cfc1cf033d489e3f286a291e323c41ed52078b8a156490341afa31206ba908c5530c022132905c55721dd481e34785b6a057132481551f5897613445cc519d88da19da8a5c0dd210d429e853833aa283155c868513d8f8a1ef42f2512d872e1702884c1c7019140ee02f903aa1df1abc8ce50e98bf2325286fc4c5098e2f4a867c1e11289405633d9014a18713142588b2ea1431a34361508b83c62e1283bc4c5098e12c45da502b898a12c44a95029897625ba80ac6af0bf615548ce500f993a180464941ad8a0606b27fdc05922813fde0eb913c8e5b06f439643f1819e0fc27f9c0d724650dae1a1836a98bf020c62f4fc18806482a7d2c1d923a91fc60e187f0865b0a0419647ff81ae1ffa67ac42719e91b2603086c899b70eac66d4b01837e2c027a7c40f2421356e14792068ffb102c3fe47fb838a1fea3fac2830fe908461088d5a99cf016467348d187fe23427a3c1d32509334e01e8cd29e5b17ec8fa45a98d2e16a2795c5f9201d0ac607482b09e07073486147e980be1fa2780c0e900f520f62cd883c9df70a547f7419983a60662775c5e91fed3b6e1498fa49d730f5c1ea84630692120a754c66309d539763f386a29c9f17143534e33840e08da717c32318f5389e10f86092379385e146823c9bbf087c304824b237a1e9c39346eb8dd6000400691e69b8703f400d802f23360e0a6adc2eb04753546103823a9a9718042b74d458cea0c1a69ed02b00ed0e3e1a0838e9a1f039404e4d09883e0a5c2f5863491d708044754d078d2e11a429484a49a0314a48db49fd89fe27f267fccff1a02180c3008c069a0333fc6488607182133fe2fc85fd0bf630224fec50d0a1627f267ec9710a06)) (q (ReplayFast.packedGroup 6 0x17ec76c4a239446308a32bc5eb0cad488e2fd9222a3f300c48fc4ffd8d5e3ff2271c6b109c51d4e33c8752a4db0184936503780be40da8f3c05f251d393e3478e4e9fe70ebc01d80768fb7055c7f983a91fc21f6c008800323cd510e042920ea883012c80852d38cf64b4a420c67b108150fe28087dc952f148c2a548538b7616e42b1839690a3214c5378851152d50f634686bf053a4282428c851035550ee3a8861c952f130454b51eb8d2a18cc3604a89a3d61a8a429ca8910a63f2c544cabd14de214425f8a88a87348bc312873f0b8643e43264abba7061cfa544c1ab152d0dfe02b837e94b71a343554a5381de4182428d43910a247324dbc1cb218d214652d8523152e148454f845d0a22214455d81dd136e140c154833d0eaa1e4c273818914a5214e188892490a350e44298851287a2a24a1f85230a4e2a5ca1d86c122f607bc25b8924a87750eca1fd439239b1afc361829d239950f6a1c885310a250f435f86c3223e0a740e580c901de151aa1ec5a9152e50e442988510a4e29bca1d86c122f607bc2608924a8771514292885310a21af46ad864ea8731a5c3468abd28722a5a8bcd1790d4550e625f8a6ea86f0a9c19d517b8c4e45eaa1ac291240150ce290854aa86350c464e8603182550c62fc85fd182950be2f88edb0b8150b6045809107f150ae046809109f150a60a09288a7b7489c9ed5427826e0c1aa12c325066d508e336866f021d5076a0e8b56a84316142c0855d06fd507e0ae815119ed223626184d7111916c62d88676a683155c5bf5331a66214142858b8ca6434c849a04be38abe2f8a9a5c69f2695507659e941b89662d8aa0cc207202d472615f91c8a77f188ca06864e84df0944137524fa77e12d42658b2e9bd714748db4ce19bd6344c9278ce0a82f098c19b541586e645d2574c60b0bfe2ba2a09c61f0be12d0e30585ff1685467634d919ca7c302449f05411815a02e415653398cda4ce2a07c28b04bd50160639404a81b0a2c14885f0a8173f9c8c654098516096a9adc0b126b5501e0e78146a80b02d4156540384120982a00c1cf020a05129ffc44f0c9d4ff60e8901ca7c30d240195283a5062b642658af0a507131c9f043d987b215741a4858287c30f849414be3803a00c45f153fb845630b29fcc12f00121e8a9fbc0f7025d4fd61aa83d2a7cf0c1c18181d5028d4c8699084d127cd4fce9149355a7b64d528d0c13f202e46849f8c29904714fbe2108398a7db124c90753eb875e09329f4c505065148a615f9228a7cf298c53484c714e54f9634e92270ced4f8e9eb8676a6371ee42f14d219fee05e2375c6eb1a414c5e98d9316a7c3134456953df860e4f760848676a7b71a7c8ce53d98bea188c12d53d785820b0c0195227858a4f5a04dc053013534ae33c92268dd734ac37553d7858e00ca9eac417089d4d7e14d8238a6574cac4a884d517394cae26784c712ad47d699591f526be30ca695c247048234aa9e9cd4d1e66091478453d1827e461c256846b0731405e34f9016a79f19d41815341a6522a32991d323167a2d5c2628b74a6474c8c26584c7166548f67c78af89df32c3c7c78aa29a6f40ac9a046eb9df248f469b410380c61baa080c101020619da9e6c10709554f2e100872c996f32dc8d653b7a7964edc26684b3127d4f2e5a48b2d098224f29e3d3c716ad4ede49c84b7165d4ed623783d4a7674edc9da53b1a7664ec426684b717694f2662089a7096e318a9e3cb63096e25321e1c3f722aa0f0c39153c5a5c612129e1d3c30996133c4ae53c39746135c4bc496f8996135c4b74c1d983a132c9e0c4b5176130765d184bf18394efe59684bf16914ef69de84cb096a2ea29decc17097e2e6a9ddc45b09fe4d129dbd3b7130a12cc4ae53b98d3616e29dbc4cd096e2ec29dacc1d12f213045d153b3984225f42608ba6a76325842598988894b12ac88784a4a6cb2cbc52b812b12713e669b28f98a75f0d1c1cd4ed98aaa1782690cd211db2091477153ad88b611645ac53ab86b6045a9d0c36727414ea6291922ea6cf15549b34ceb843e33aa9a2d3450fe54e9e9bc8272a74b4e9427f850117d54e96614850b17f54e8e81391f6a7430d945cb539d86ce4e729cfd1f716fd4e761b28b8aa737116c22e8c20a733183c9be443f888e10fc0645397931e130c62747978f2e3e629cac4bb09aa260a60dc4bb18354c36357850126194e4e34d867711a7158c4695391a5de00ca9c7c6851f454e361b78482a7171184241938980b20e0401882249f4715542fd8fa2a70f01642415385829e0c4a960d2c10f491b4e15386d2a7071894917864d21f2192a9bec6090cf61f043f992910f9a1ee431e826326f9260626784b513014d969b28f2ca7030d9c1b28b94a12b1ebc3958f808eef1ddc1f44dd3a12a1e92675c5fb055233ac6e953518f5e1e9c3ad87cd066e4d4431e537f8f5247da95ac693061a4ad2648c5ff19214df62aa85e2a6f71abc7ec9222a6f31cdc3d75093a12619029bbc2a71f224d7419b4f239e4619029bac2a723de1f0419187cd25fa4022421c7df0aaa210a9b9c5570d12183c2c9c22b0b254dc629683c509ed4dbe20f88ef07b54db68af87970bc14dae0188472a6d314e41f453678d163ea2603c5ff180d4d9680287a4a6c7449c1cf53618cf64a429a0d341173212f44a85343a686) (q (ReplayFast.packedGroup 6 0x41547c74da99d6e055c72d4da79c0a37c26d0cda71cee069c7004d1f8a121acc0f19300999f069c6d44ccd9b4237f2665cccd1a3e332c1318cce9a3f09941348d1ea9f702b400c8fc29a67068c0f44d1d817202dc1994ccd999a34741368d329de71a542b08ef29c530dd47149194a9f31abc2fe850f0f814bb634a92ec938753e44e38505138553e6284850d15e153de017846f290b13e4a4284f2a9eb2d3428489d2a9e7285c2828a36a9e314242828a0ea9df53bc5828509138953be28184fd138d4b9e97385090a062d92a76c08f012243aa97bd2f71466140c63454eb8a5243023e8c6790fa153a628487c0a9cf0d9c91154e58c0218f2a71c7531321419e83392aea04f409c2b7475f8ec61d7a426c553109949062a99240a9c317ec9bd51798d0a45e2a6fc531223d536e22594da92ef30b426a8976a9bb131c2678990a9b707bc2a753b98baa4ee2a6bc5610be1164e3448592a98f519c70b864ca3730c348dc54bb8ac24a4631585f09033076429a4753903226543a9898f29ae4a429bcc32529b14a469488819132a1d4c4c794c70d2a1b0435f82a5043e24c4a5d899304de4de494654bb8ac2454ca5d942f0be20d3ca3a9495092e44b2a6cc6b31f6153069e684a4a5231d4c4c7821f103226543a9898f2522531c18682bf132e250c15494c1251a1ebc3d3872b0f9a093432083b312ad530634a89930ac219dca608956a9af18ac4c989431262087ca6ac251251a4de47c15291a5223f1c4cb54d3843e4a32a66c29918b552a61aa84ed07b54a469488993299a247ca548930a99f040401954a98d66158434a82bf0cee18ac8a994c70ea6263c33d86c10d7e0cc428894bb09da262c29a922b120e52a44b954cda522264c31585610be2250c342824f0d461f943a18f8f12614a463a9898f0cf6533410f9290a99b533ca6654d1843e15c2a67c35b08ee25cc8da898b0a06241aa66c753131e531c33d937b0ea6263c91187a50f721554a63893104a217941da89070a0614344c5897308c611fc472c4f911ca13ca75fc3370c1a3afaa65c6770b82532680c94c89de718ac2db4d279a4e0eac77950d9803a4362a64c29905f208daa2cc04f013d2066a2c835b103219c43a9898f12ae0d9423e8972a8b320642b089930e7e1d4c4c792230f5e1d6c19193271285206640c889328b2265c55dc5c7157551663a9898f2992264c39f9447052a52d4312922f0d2a50bc12d94591fad53267d18685262e4cb448f8973057e48aaa63c7530c12263a3a9d4c70ea643344cb54c78b8a265c3a9c893103250e44ca85590ea5531621686408ea7255c98b932d298225cca6189690c0610b43a982a50c811d4e3e787e70ea648a448f54c386ea11f29edd3db006550e631285c32872192aa1ac42528695306265931708c225caa5fc62b25613c8e7918574a97b1a5c29986c2a977109420e91529dbb1a5431585b89a6311a49fa4d299dba34c46944edd9dba09141218ee89dbb3b741238efea967118434f813f095552ae3058cd28ec30d0c1de876106d9461e23091869ba713fc22d855506ce1d1c1dc8dd29b6311746d854138ac2504a6cdd4b32956366aa5cc6451a1152de22283f2a96b187c8a954b38352366a6cbc1a90342365a9e7c66d279d475e10382ff23ad52c60db80db0de952be31a84250d8552b6344822b05cd418e20a839c9d033e3c19290629c1f3bbc79982411e1138362a380ef0a9136ce33e850d0f81367e6cf81a7034236ca6cfcd9f03523a026fecdfd1ae937ce6f98d689bf737ec0d18e0c9bfb383c0d18dfc9be737cc0d18e029b3736bc0d08d9aa957069c73e54a983124eeaa53c5dd113d529601c8076a4a3058c9284cf782c6056467b4cf382c6056467954a3847a08e417a9018a94333dc1d58e56a93f00ac1c0549da432096aa4dc41d1a15526610785a10471525e28b80f509ba4072a4ad2191fe9524e2cd8676a9230b8c099548f868a101c1c6548d8d0a1a0c532548b81620314228548982120532985c4132615520600d9480a90f0ae418f548583a6065aa0fc1d7029537a66f4941f19bd520e202840f1bb952060178380a0d306d4834812ca8ff407c2a7547d81d601faa3dca31121607944ee5479936608ac51854778ab217142c05475841e0a4c11b5407820a501aa39c41b069e0e7a49fc93f03ca078c481493f927e07844ea50f5874e43d2a38c4110c3951be1e584f8a8db148427a546b82d251a607e8148a8cf0a6c11e52a183aa052a28fc51f254213caa32d09d0a9d518e09f8180a8c30ffc21b541986160afca0c91a0a8bf19c427a84f906ae4ceaa2ec6970d7e14a4a2dc41d07a5459633a866f09511c4615c850922ca0c943889055063d468618591a0a00f401c27348438cf6210a84dc0dd2135516624e84972431515e80c823aa8ab169c7dc545384220e7c9b1803105ea08eaa28c1c309164fda84ec0eb00ca076484e544f81ce153a12fc407068a0e2a10bc25f04b6085c2f7544d820a3d1a869c1c321a51b9666986e50fd137a60ae81571bd13ace7598eb1092638eaa25c55b0be15126310864ca88f18842f847c78c061f1a836c18920d9400e801831ea88b0e947b552d18e860c72962c32325a1346e0a981511a3546ee8dd859485cf0ae419282e6a51f38a42c15155a58a455276cc5b326bd0cb60de832c9847) (ReplayFast.packedGroup 6 0x35840da8ce9a03e35cc0758fc3207e23b46b38d75048216746b68d7d0ed245347f094911ae123b60258d67048235b4a868d611ade03a403f81771aca06d40a78d7d03fe01840268d73003e233c6bf828711da35e48a691231f6635c42c3848705c633a411648ed9ac206d403f814f01b63efc1d68541080a35dc7eb841b2362121c34d94431ac64fe421a83dd11da34c425453f98efe1dec38093f89f7f0ffc04480db228a01fc7e18d7323e2007c4678d7f2a3235a403082871ade05bc6b08541075a06d47df55198b4e47141cc507f80ca03a4064406d9aca04ec0a7805d00da032c0c182f305e235a46b88285036e1e8c000907f0c6e0aba3aec0f11af203b46b280cb016a02c46b991f11fe60ebc36d86e30eba1e0c468843509ba14dc29e85351af5545e0db827b0f4552660cb8d628503021c1409048827704eca4c816b82da35ba09dc16b2a2e04ec6bc5517827e10041ff8d751fae35daa4cc13f07fa060c17b82ed027635e46be8401080a35d46bf859f26c504ee09d80f101d635b4661818328c30bcca03c2451ad104ee09f813b00ce4cb4661818305e60bdc1768d69280e35d48938fb2a80f0ff4203840f1aee35fc04880c905221b428e5c24321eb35bc1798d68a0e70d348e547659ade0bcc6b04617874e036c03183ff0112185c6b6909b280e1dfc82481b7037235c46bd95030c721d9230bc0db068a0ffc03280e9228e47c4a4c8d7b0c2e06dc0da81b31ae235846b1808d1fa643d46bf877f208a097c1c684870b1a470417f8d688c2f451c6b980e901b60d1403183ff0112185c1c690450efe4124a30827520f1185e8a391f101d2036c1a2806307fe022487a877d0ef61dc43d183bd04ea185c8398d7eaa2b075c0a35499a28e47c406d83ff0a7a10d43bf90450912097aa03d04504be121ca4c81b5036635846b1932d280d526684d806301120ffc06d87a30ef60d14822838d0b0e097c06d83ff21ea540c24691f10c6e35848be85d302de3f2a84dc27504ee09e413e8d6b1ad252646bf4ffb81ce091c6614fa5881a426c6bd47c399861dbe073807f02ee35ba1f5cffb1ad2081c06e876f0ef61f0c822879d081e018c1d4843b07d6161c90f92151ad60a6490b8d710382358411d851585e635ba1f5c3a9081e1f4c844839107d635dc28a8fa51af5544e20e94a8aa2304ec182550fa8ea53361778d6ea89b0d0c8a28d72a8030b7c6b582b51ac54c2e12082451ace330c851cffb217a35e27fdc58d081e037431c8245198635bc8518d652a060e9c3bf9045071a0e441a283eb091235dc7fd8d7aa1730fb4985509b880e10046bb8d790122427284bc3ed1ae51e063ce87809ff706d40d98d63289a35827d2c4011ff61f0c3b790450ef60e3484d833f06820f747d28d729ff709f431c84010c353e966be949b09e2358c7fd81bd0376359c6b88d612586037417f806f1add0fae1a08d73001a0cfc6be827d0c72037420080630dea421c3c1875107ba10ec1f586190b0e16346b48ffb1ace098c45cd21f1ad51dae1238d6687d7141c1a283411942328c2fe83ea894305bc24cc3ab198501be0d8806f1aca42e40b681050296358c0de91db1ae101be0d981b9036e358c6bd8d7123821264250806f299a35a2037d1c1093e22e46b58d75280205bc66183ab090e053c03787658d7a35fa037c06f1e9e001c84b406f881e1634043828700ce01841c6824504861d943b590450eda35b46b386cd0dc61fd416f806f2092543c0a7816d22a201dc6b28d73006a06cc0dc81b71ac635ec6b8808d020a4704250849904163e941a6803280df034c0378d650d9203d485c550fa802358c0d990dba1b63592a86c0e92a1701fc996c16f1add16762c68341081e0e4a2cbc59d0b2d4cae064917b223e105c3274b0b8d5e2c2a8fad1f526564cb426b84d112e53a8e2a085391d45366e26784d5185522ae6cd88aa893b125c24e90189c7b344c0ad8e3c9bcf056c0b081631bcd36166c2826904c636226c2cd8504ca3932a84c4a30ced38b634f84a896171ac43598b0a9c4347c471043e3aa1238b41f18d78aa130f9c1ef8d76aa0f055c0994ed988463b642d98031073d33be6778c8eaa0b06d42468132aa0710042a083a70875540600f8398a9ff149488f54fd87be51842ee877d0ee20ef2a30c3df28c141fe06b83b3087641fc03b4f098dde479c008838a9ddf3bbc78482431a9950360f68548a6370a34156504381d6410a986d30d141213344f4530d898212dc4f352db91fa240425989028c475034311864ca4ff07945964eb787520e846ab48cd9b32233273bc5fd261937260f188de9b33156431286951cee16da466c5590c4a48bc34a8eb70b6d22f623092da916b19e47d848a9843621d6185919690df0ae4192832890cb219425a84c71199219645a84bb1179215e1288837854e3a0241ac82910f221d44378857105b0944048808b011e023404a8dc91b320ee40c48864830f20dc0c388350a0213f44164837915e20be417850d0a1e14244548df9117920be417850b0a0a20b64168df9106d061e2848503030e37e446c50e586ea50b27ddc12323353ade34a85590b7202dc056873f25ba4a74326903521ca3f140fb81809cef02ec015862520b20e5a72dc67b24fd3816048808f1f751cc6137825126361cc2700c60523dd37f61288e809be3))))) (q (q (q (ReplayFast.packedGroup 6 0x35c6be859f100235fc143944323aa358a0ebd07f1ad904f60e78d79080a04f20e7c421072e127c052813d80e635fa097c6cd11d502963b78d311ac9016e0528cc300b6472c6bc80b1228a0eb46b940a580b6472c1d98d7880e7233c6be405b80b635a48e58d7900e6100c6bd81d91ae2075c6b082e3039a35940e991d303f235d41ff8d77069e10146bf80d70a8205648a190690e0e073c3c18637087a0f7494b8fbd0c3e14aca874073a39635e40d882291aca01cc6b881d503a207646b091d31af60564245812f0e0e1e7c7e04073a39635e406b813d0f1e330c05282291aca016c6b4806103620a14055871b00e635840eb8d7b0a7a41c431b81cf2a6207aa0e7c0b101860cd4159407380b635a48e58d7901ae0a140fc8d752492121c03940a5a39635e406b81f91aea016c6b480c5011202140528d771ac60d3c0e781d11ac235c484692488f1f08a46b291cb1af2035c02d8d690f1e021400080091ac6073c0e88d611ae2055c69e91428f1f35f41148d65239635e406b81f91aea016c6b480c50f1e35fc2cf8fb91ae61f0c142827f04f235c46b58d6d03b254aca5c8d7b1fe60f8c29e90e68f8703140fc8d750f1e35fc2cf8fb91ae6472c6bc80d700b635a403081b120921b7ca528ff28f1f472c6bc80d703f235d402d8d6900c206c406294a5050e412436f82431fe601dc6b38d73006a0d1c2be839723364202114d1cb1af2035c02d8d6903621dbc0e481c70396330c6b08d6323a635c4042828505c6529481b40d781ae036c3e1413d8b0e08a4661876f1aca07e46ba91cb1af2016c6b480c501620e641ce91b1003e0d1c1a884871aee0fd403c808923e2053c09e8d6124da35c40e881d91ac613ec6bd84e1171508a62c381f91aea03141148399068e1e3c6b9422980b608a46b4478fa94a472c6bc805b1ad201840d88ff30db608ac37e87a3010a00246b1812d039e358226dc077000e0e320fcd1cb1af207e46b081c91aca075c6bd853d0a9a54c41d3848912ae04f45d541f9a39635e4200805b1ad212340fc8d650ede071c0e58cc31ac635c406b87f683f312348e58d79074e100402d8d6900c206c465180db0a8205640fc87070e021db43c1878f07163d3c21a950309b2136c00686030a16412413c87d0a397472c6be41f982b2016c6b4950503f254a28e5c05b1ad254cc66190bd1ace030c12091caaa6b0d3c467553380b635a46be80c3048a472aa95c1cb03aa35940ab8d60aa530b8c6b854919a0a35da939c0d901aa1f0e3e18d6483f306c40ea81d103b235848e981f91af52016a668d708ed3169c11c4765a3fa35aa039c0c5016220147e1405b8162030c02d8d610ed201cc3b28237003a470e99680788ecb016c3b2476980b6358405880c3029e52946618079003a145411b405b8ed2016c66194a500e51da605880c3046e00743b4814f00f252946614769818608dc00e80b11f8601ca02dd1c30b0e02c46be85a10b4e35fc6ba952d081e02c48a28d7305be1dbc6b280c30ed235e402d8d712a5203648e5d11b1ad91da6207834101b60e84a94838d1ae21da40e881d91fc2474c8698d7aa38702c406191c29183103c6bf40738362030c6618d7d00e6485411c921f047a359ca958d6b05be091c8e58d7f010e0a0c6b68d611ade0bbc88d88c11af23594a4880d7038e474c81b40739afa330c02e81b10162030c2c385a10b4e35fc6ba840f00e635840ea81cf039235c46b18d650512021406986f30f3a186c31b82a5056501ce6be85a11afe169c6ba840f198654cc0398d7b03b207349395533998602c40618237040e359c12382ad1ad949ce4608d6480e735d42498d7f0b0e06c416f81330e0e1db4a29839300e60034008903705120a0c9398d709fc73f8c099552b9ace091c6be952b1ad954c6a528cc3029e02c403f552f8f361da2a96c14f00fd52968f2816303923592a29c49307210ace1598d6c918335f466180d31ae206c4061805d11820b7c7199475047a359c6b585a70b42091c6ba8d7f1ada103c14086df294a0ea488d8d78918335f466180d31ae2031406188c11ace091c6b68d6f2a5635fc14495291aea169c11c921f28a635ac243849d010e35ec208903aaa5702c4880552983620a242079527092635ec0e98d6323a6021481b5527a3ce40ec0439525801a35ac1c98587243d23066be8cc301a6030c1038e0b242a35d42c385a11afe103c8a888c11ae5548e16f8236aa4335e407882471ad952a62f894a8aa1f108c1cf5273aa1e35aa90bc27b051235b46bf80f10832423a84ec20724e5016e14c80eb0ede35940da94fb203e3f0c84e8d73003a35ec1a082390926161c02d8132a12f449c1cc40dd8b0e03746bc82931ad60a346b6829b1afe017c13a80c70166485c140879d208a186c30e86370bba35f46bb85a71aea0e4c1a0909708a103761498d6b010e0a346b6829b1afe017c13a80dd080a18e437a87510c35547e18c8192a493070402f82e30016412482b871f001e08b2005c0090016492255bc275051a0a3c6b48d7104020b8c1168703156d452e31c914aaa3b35fc2078411081635d46bd8d7729ae14a47f4551b8b4235f29eec10727b94c0e0788d7907fe100420184051aee35d46bd8d7f069e127c981549187fe10042018d771aea35ec24e9472a0e3100c8384fbf9ade40d46b34d31890e) (ReplayFast.packedGroup 6 0x35ec21084171aea35e42c683450c320e3421683bc85cb0ff4017801b07820efc1a183dd070235ca170c3fd005a108c212841f1aea35ec6bb84e1068a41a209cd0611ad201840828d63010a201407a802d037a04e424c84db0e1a0b841fe8423084a107c37a8d751af635dc3ba84e116020d1418c84a107810b8609c8109020e0b842cb8d7c85c3009c010805b0192136c3868139093204146b181bd20c235a4084810701ea00bc01682c509460b846bb85af04ba1c8c6b584dd2a3d0b860178139094612640828d63037a41846b48061020e0424013802100b6032416284db0e9a1c3407a802d1942102412e8d6b0d72080418c832d0cee1cb40c982e505c215442ff84e2881301842eb86b90cee17a420444a3827212640828d63010a20140de90611ad2018401781070212009c010805b01920b1437a877509b61c3407a802d1af642346bb84e116020c646b5825d0bd2175c33b83c1068a35d4251950ea11b358c2d787fb89ea0f6a2d7c0610bae17ac204d3cb1ad50b162d78d7b081a10246ba8d772a1e0b14a8445af8b5e35d42008d790ff6101c6bb47fb8ff61124310933a8b5f127ca8744db827212640828d63037a41846b48061010a04240838805005e02ac26d8d7b211a10041ff8d751aee127c2d79472a11b00bc0838109027204146b181bd010a20148308d6900c2126405580270042016c1fe80c909b635ec6bc909f01d641c66b68fe9848a330a3fdc6350e5f179c35c867689b710346ba85af209d1266010802700b6032c06b80c9083235e209cc1051ac641846b48021004e016c6bf81390196035c0648d79082a105c2098d751af635dc2708489093112862eb825d1ad51266909952f0ff504e66bf81051ac606f48308d6900c202144028fe91fda02ac824879b208a1284243813909b635d42ce8f4f1ae645f424c44db890e04146b181bd005e127c6bd8fc1224635e2250c1051ac6021440281bd20c235a40308fed0de61e74366802f094235ec26d858d073635d226dd0611ad22014016805b28e2175c12e8d6b11d60b7c397814a89433fb401791191aea35bc8308d690b1a01840828d63010a20140de90490dbe4114838941f029e05bc25084db198541c68308d690b1a01840828d63010a20140de86f30d9a0b7c475822d1ad607fc9858d6723fa35b27f6c107020a1044207840b1af635d46bb8fed28e53fa634a90708e5f04146b181bd20c235a40308085100a03d4017802d04ba35ac10083190e5e095c6b785dd02de35dc6618fe901561c3412281931ada1374a0283daa0e335fc0828d63037a0c8c8308d6900c202140848107100a03d4017802d0cee158412e8d6b04020c6439782570bba35dc7f480ab0e1a064c26e87230d8d3fa60838105005e1044202840f1af635e46ba8fed1f651cbe042880501ea1cbc828870d0dda064c207840b09ba35d47f48d76a0c3145483045b58b5a16d433b5069a4120f02830c02d046d20168308275005a08dc83090691afe0a244025069a0c209d4016951b047116c62d585b0a0c335a41428d7104fe35ac0168ff49e031aec2f486768e3b1afc33585ee858b107c2f3920c838b071403782f11ae1083e162849d1af6084c1078031003a0e646bf8d6b016a106c6bb85f70bba1c743a4cfc319851c7629c83b320b22f1a162c031073507f630681fd006200b400e805b0b0e15943a482df058a4bbc34e8233093616e46b481471e020a1c116814f19861c7436d8fb31af2035c7f982431ae6359c2be90d91fae0fda3a4c02d003a016c0a687490d36082c80c8d671ad23c041218cc299d30b1497292ee8fc31014207840b1af235d46bb80910fc122e66b6829b1afa1684008d2150ed500060e0805f01ae055c0008d3d0db61b7c3b186fd2a0e04b42438009002233a46bf8ed91aea10043e982810b0e22e269ec0d71a630ecc03b40018382017c06b8001000e000c01c812d1ace1c1c380921d0eda161c3e98d750b6635fc674c40505124122468cd71038235840db90da8f87108c02d829120fe0064780478f8916056403080890372100c2a080d700b609e437a920f0dde1e7ca4b8d628a2f121c26e8516856303c403f805b00ca53ec3c18d7f1f860ac46b4878f11da35d23c7c76f1aca053c06c8d7b037254346b0849319d10ac632482b08f070a448304771848242f46b340d581aa35a421e86e3a61635b206ac03b0682103c1d18587071a1db4371904500c61dc46b680d5048e01dc6b391e5206a0bcc6b8947500de1df61408d6a8ee30a3438dd11b1af914ae069816300ed10f63068387240616ea114c199299503666be80eb082e04f46ba876f1aca019402d80d91ada53ec064908f21f20a446b48d711afe06dca868d61091a33a206cd01f217a03ac20b813d1aea019402d8d7306820e8c1148d77012203246b7909b0ede359406c8d67223a35840da848d0566103c6bf829b25850ace8f3838a845304f46ba8d730746426c3b78d6501b203ac04484071ade44746b081b5091a3c2209ec13d003e35f47db81f9803e3c046b6909b0ede359406c834f1aee02241a38d73005e35e41fa83e307fe15041d6843510fa1df43bd87710f46545c46881b31ae213749fe8d62827b4fbc09e81eb9ad2075e2d38d7c839f016c13a827d03ad04f62108397093e358424b848727de016c0e78d79027a)) (q (ReplayFast.packedGroup 6 0x35ea0c8c0131afe01c46b081bb010a00146ba805f100a0ff420f842508321bd46bb8d7b1af21db41a28493074e0e2a03dcd6d00e235841008d6903220b8c6b882df00f60b120c8cd6d00f608046b480051aea06446b881931f4a3fa20c9cd6d24e60eea0c8c07b24e608046b480711ac200146ba8191091a1fda0c8c0051aea0084013805b07fa10040648d7901d63fa203dd273002635fc1008d6900e235840dd80051aea03d401780c7053a0a5c6b88d6b05c60c6403d83bb0326101c26e8d770c5e0f6a009c2011ad201c46b080051aea004c1018d6d24e606440ff8cc305c6075c6b84203802600146ba82011ad216340388d61051635ac2468ab6802700146ba82011ad216340388d6100b6004c10183bd07830b8c170c3331ae1080e0388d61040235a40ff82e31ae2004c16241ff800a0b846ba4013800a35d420782011ad2163403881851ac206ec042805f100a03d46508ca305be0b1c0878457077a1bcc37a903720ae1b343b68495261608b400981ff04060e34392807504990ef60028d7500e2358407a8021004e016c06580d7019235e420b84131af61fc46bb4201805a08041de9273106235b21dec201077a00b405583ba877b00146ba8021004e016c1fe840f081a10046bf8d7b1af20a6c84f80c901d622e46614201805a080414c94cd046d08066be820101ae49cc6bc8d6d051a446a100c5871ae235f42cd85a1040200146ba8d7f05c3103c17043bb800a35d4170c0711ac202140dd80f5100a123482b4201800a35d46bf840f00e235840dd808500be201407a802f005a0b7c09c8d6d24e608dca3a86ed0de6031c6b5870b0f3a0c640c984dd0be20f6c6bb81318bba1872002c0711ac200140988d6905c635c41008cc305be016c0eb8332858b016c19941d7851e1b42098c1d7026108061008071005e006c09e8fc3016a0e5c7f2846d0951080600d90b083d70b8c35e8d70837f01c46b08021004e016c0df4131805e04c41cc41bfa1f203c46b8908f05c635a2098c00505be01c46b0880501ea00bc00d802d018e02d41fe84210836105411f8d7b1aee35e46b481c30112035c1718d711ade04c4377814f073601e48ed8cc302ae3592098c02f090e0e6a002c005084235ec0388d6107fa070c20a8d7901ae03d4402841b1aee02242459056800b006c0028d7902623edc6614131826235b40178399048a07aa098c0051af200bc1cc83970042009c02d820101e21e0c3b3951c800b00bc1cc8587072e01c46b0880501ae0b146bd832b19860b8409891e5076635b43828fe1037e1b343708d6900ee0014116432b8ede04f40ac8d6485c300bc1cb807102623f848f286e104ba501a162c0d7005e0e642c3839708da121c0388d61100a03d40e1840320ae02140058d631ad2042c2da425da4e63fcc6b994551af906fe016805b04020a340df413180e2358407a848723ca04c2100c0711ac203d40178201051a0a3c1458d691ae235ac1cb8399090e161c1f282578e0623aa100c0711ac2201407a802f0042009c02d80c920fe032c0768cc31aca055c0da9037010a358c085810d100235f20dfc7e11afe16cc11c4139851a00b4a914105a0ae02ae16f823a80f71c3c3a782e305460caa038c01b015602cc0388d7f052235b414d8d69048a470c6614071827202ac0828d63010a0424083880500f635b414681bf00e235f410085a31ae908066b48061081e1bb406b843d1af101c60df80ab00f635b41468d6900c204146b1828f1ae20a2c6b58319027202144028fed0dda08046ba858d2a1a35bc66180d300e235940b68934840302ac063802f073106fe0828d63015601ec6b6828f1ae20a2c6b58319051a35a41008139018e201407a802f20a21c2c12b81930bae177426e83db1aed01ee03d8d69005a041c0848d7d1ade0bcc11d85a5292501ee05580b3003609149858cc300f635d20c8c2412146359a09cc0ab018e04146b18021004e06cc0de8d651ae21dbc6ad829919ae330a055c2e10212041c0178d7d015620046ba40ab827235c48308d690156123c6bf40ab827235c40558d6b020e04240168f0104b902ae0178105020e042417080270042016c06490611ad235f42cb82c5019604e46b880611ac6021440280f50d7619dc35e8d7b037e02ac37a870d0f361dd40c88d770bce1fea196c2f11add06460df8ca119460d142708b0107820eec0c8831b0bbe176c28784910a350b8609c8d7120c235a403081051ac6021440280f5004e328465180b507fa0ef41708d6b094235d42478d7f2176109420f8d791af635dc0df84e1074e0d1405590490dea1c34822877516020644196825f07820eec18d85890b1e1022247d30b091d12868308d69077a0b846b583fd016a04e46b88061020a358c04288050842106c2118d7b1aee35fc0df84e10dea1dd43fe944d19860914247cd6f220a35b2204c48f0bb640e21dec1391ae241846b480d7093235e46bf84151aea4c2c6b6914d1af90b8609c8d7105c235bc172c2f100dd0b861fe80b520c235a403081051ac6021440286f30dea1e743ba82e11afe0b9420d8d750b1a4c2c6b683bd0bae0efe83c8618877b00b412e432d87fa0e9c1c642e5820a358c042880507fa41846b480610dea1dd4170802d04ba35dc6bf83fd010a201403086f50eea412482286f30f3a175c8c682e509c2) (ReplayFast.packedGroup 6 0x3a46bb8fd70a2e3ef2074c0ab1ada02946bc81d71ac21dbc3c78d6481b302946bc85a72a324714108820f06a60e749a5823a815753ec06c80ab1afd03660528d790ede359402d87c303fe35d430b8d768157451c6b980e929f63f0ca9680d9003e02ac6ba9519040102ae0528d79075a121c20280d70ede35940eb8d61036a0e1c30b8341056602ac25640d9a28e35cc07481d71ac254b406c848d091635d409e8d7a81b302946bc83ad0ede35942a0840501ae075c6b081b5175615341958d750c2e0d0415980ab9aee10740e740a5814a0ac46b640a5815600846bf81d701d654b47e1801f1f66546405240aba13649cc0108d7f03ae35843b78d6501d654b406c8d7b082206d46ba8fb70926007402691e71ae616741a08d690726161c055952683af075c6bc80eb2a15075e0f5876f1aca001402d81d7037206cc6bd8d63093e35d430b92851aed075e0eb950d1ad908064768d6883ff107c148907e83d7001402d932d028d075e002805b03ae35d46b7816f223a20440a2807d016a126c176801f1001075e0eb8d73009a42d46b741d786820e84200909b01ae35bc031800500b605bc0a38487071641148248085293106fe0da848d0565064e20083a1218905ce0b984231afa0646107876882e704bc02d92308273016c2108139051a04bc9184139884235b409c839f090e127c24e8d6123ca097436d86fd047608e416f8299026607046b841398766035c018833f068e0d3c6b98d7707fe487c9af8d6b1afe18e4a7e412f825e385a09acff71af504be0768d6501e235e4000cd6f05be0bcc1778d61000235c2085c2ef0665041601c852b1aca091c0768d6c81bb103c13e927301ba35ac043812f01eb0eac81a8d511ae20bcc6b091e5091a070478440dda43e04ba052c0a51ad101ee2ad8582804303740758cc300f6008206ec07b1ada35f420c805b014635a412287711985028e14d85a1246102861a388ce80f70a4438d4071998601c403d86471ad901c6050805b00e20a4484f40a1800a00a400c802b012235dc6be84071aea167c88a407b80d2501a038ccc3004335b412288b91ad1004e719876a800b00bc0028d750026358c085810d00420ff4207840d080e35fc6bd8d7709e21cbc1ed40218026358c0388d61100a03d4010802700b601ec6bd8105014604d46bf8191084a03240508d7923be42940758d651ada330c0ab8172814304d46bf80dd1ad201ec6bd8021004e02846b2876f286a41c2050c0a3026a35fc0c8807b1af6028408280051aea01c46b0880501ea006c0da87db03261bba09ac07b1af6028c05081050026358c0028d7500e2358440280f500360084013805b026a35b48528d79027235940da87db198641fc074841d00f235dc0a780890ddd04e6051807b1af6008409a8d6d004e50149004135800a35d406e812fa61635a2051c10501ba35a40028d7500e2358440280a3027235fc2c692491ae20a3c37140a3818e041406e8d6900f635ec0028d7500e2358407a80a301ae49cc6bc8d6d037e0a4414581351afe35ac382858d025d04e608280dd1ad201c46b0880501ea0a7414b8d711ad607041719098820b00146ba8071091a358206ec0051aea01c46b0848d020a01c46b08139051a35b493982991ae2070406e4193829e01f4661410580e235840028d75091a04e41468d6d24e601c46b082991ae207041498d6b010e201407a802d020904e60098d63021a00bc00d8021004e00b411b823927ca166c6be40a18042009c02d80cb01ae032420b8d7880f700b403d8d6901420a64a91807b1ad2028414c80711ac2070c0028d750926004c6b1810d0216201407a802d21a61c1c3b6813920ae021c044800d1ad635dc1c98587119208fc2f683010ced04e60168192814301ec6b4802d1ae2028409c92731ada0a340c9c3bd0b0e08e209ccd71027200146ba80f500e2358405090d30e0e1db4380807b1ad2070c24980131ac6042c02f8805005a415c140800d1ad60e4c1498587047e1a641824139800a35d407a80711ac2028486987070eda1c0403d8d690386124c02f88050272415c14095248273004c6b1810d24e635b414694a30b0e0ef2050c07b1ad204e46b6927305be01c46b081c3000a35d4249802d0476037411b407b80e2358403d82e3014235c203dc07b1ada00146ba81d71afe16340ff80711ac2070c249880501ea0ef40059056814302846b280051aea075c28880131ac601c46b0880501ea006c16f8d6f056a35ac95880870326032c06987488327070c24993850ddd028603d8d6d000a35d40eb8d7f0b1a07fc0388d610386124c402805b03260284005924905be0b820c9c07b1ada00146ba81d71afe16340ff80711ac2016c0f58193077907fe0028d7500e2358407a828b051e35ac6b882e304ae434a0f5c0051aea01ec6b680711ac2070c249880501ea016c89986ee83af01ec6b680711ac2070c0028d750926201407a805b052212640c8905703270b7c1e04191805a021c04494911ad501ee0388d61038600146ba8493100a03d400d9273048a330c0c88d7f00f642c4377407b805a01ea0c8c005261635d203dc087011235ac6bb82971a09004e03d80131afe08046b480711ac206ec04280051aea201407a8021004e016c14884990322032483f80ed01e2330c6b28d7902ae10049f6903703d6))) (q (q (ReplayFast.packedGroup 6 0xee008800b198603b4074402185be004c6b08d710382004406580b50016330c02e8021048609146b38d7d1ada03c46bc800f806a1e8c82490370db61c7c001800f1fe601dc1168d730752161c7dc8d74806b00440788d7900263584065800b1986021c0048d6b025a339c7f08d730dc23fca010c0131ac200440058cc302ae359407686d0802700440058cc3002603b46b28163007635a40108069006a004400980ed1aca032c0058cc300ba090c6b38d6f05e235c40db82850f46021c3b2406980224c0c009403b8a2a008600980210022002c66180691ad204bc34d803a80d3004400980ed1aca00840348d75093e35ec0dc80f11af2100c2a0800b19860ecc67c8035019601745348895044e1e8a034c0350ec6004400980ed1aca03c46bc8021090e032c0058cc3000a0ea42008f4f04be0e446bf8d770b0e35f4a5c8d6b04fe040c0dc806f026900ee01a87630022004c0788d790042121c059800b198604bc2c38c5b093635d498191dc806b0084008800b1986004c01a8d69025e1a6c36d80ed1aca03c46bc80cb015e02b400283b302c604147f98d671ae6408c10382fd20e500d63c686db0022004c0768d6501e235e401084870196002c66182431afa359c6b783b302c615042958ff309b200d46b9847519ce15f46b5908104fe35d4200810305ca2342009c00b198635b4a03800500b6004c28a81448027008409f8d6d002202cc005801319850086002805b029a43d401d80211ad900ee002805b029a00ec1968d70807700440768d6501e235e401d8d75000a016c0a681470276053c16f80cb0016330c02e81b700d235a41218d6700da161c2c68d7f1afa19140448d730eba3fcc6bb86df1a121df2044c57d0b9d01b600880cb0016330c1218d6701da35940db805d22a235cc6be8ce7037e35aa034c00500b614540a6403b800a016c0a681470022002c661803b1af2477c078818328c235b201dc00500b605340a38011016a002c0348d7f007635b4076818305ee0bb49b1859f1af901ae25d84c7169101a6034803b1ad901a60058cc30766001402d8147029e053400880cb016a02bc05680ed1aca060c2a082f705da01b49b191270db607f4019803500ed00ee0058427000a016c0a38011053e05ac079401180d600446b4802180163fa2008c06b0016330c0088275053635fc0108d79080a18e401d8d75048e359c1f580690b0e186a034c00b198601ac939801104ea0a6c6bf82931ad600846bc803b1aea091c6b38405010e03d46b7403b804235e400882931ad60a6c6bf80c700d649cc0058cc31afa51542d38d73236200ec6bb40219afa01ac0108d750b4e4244891835300d235449a582111add01a6005876b198500860058cc30042004414d8d7f00d6091c6b380dd1add0086008829b1afe02e4034806b0b4a08c40058cc3000a091c6b38d6f004203546b94021859641ca008c06900d649cc0058cc300ba016c0088d79207a35dc04480a31aea101c1a282470042359c6b78d7f242a40d471982f304fa161c6b88d610382412482283ab0719028e0088d7900d2016c20a80c9005635f42d39122802335f4035800b1986028c6ba84010022161c2d08d7f04fa18e41238d6707d6186a008c06b0016004466140a38b4e06442d3805b084648c2035c00b198635b46be80a3027a35e40358d69051a169c0b9406b827a35e46b680a300d6016c0e280c1080a0ffc6bf8d770522024406440c19ada35f406091011afd03066b680c101b235ac13f813d1af2035c0058cc300ba073c04390490e3e23ac16f86f50f3e0714051806b000a016c0988d77012203241478d7105c635840a68487093e3f046bd41319ada030406c8d6b04fe04f46bc80d70016330c02e81cf010e1bd43a88130839f35bc0eb8d6c838b03646b5827f0016330c6b7813d1af2035c6b680a30182017406383fd0842106c2118d7b1aee35fc0e781c5038635820e7c5dd010e1bd43a883be81b303646b6413d827a35b2051c0a3027b480c6be40a3a80a35d40608d7d0016330c02d8d7901ae0ea4200813d1aee4224822877f014635ac047908f1ad2073c31b843723e2339c1218d668147093c09e8d771aea002c6618d79075250146be805b03d635a441e80a3211e17dca538d7e83d703040058cc304fe1ffc6b781d7a1e623420e7c05b1bda1d9a0dfc2810e3e23aa09ed40500b602448478d690016330c6b7824305aa359a074c0011ac903066be80c1240635e2060c0c101b30a2c15640c181ae35f48808d7f018235a42c68d750b0e46c46bb800b198635ac01d8d73280a3ee201dc5dd084e102c01d83af07c60d0c3b094fd0ada438a060c58700b60a34a0292308157406411c400b801635f2052cfc3238a5402005c0a5001635fc0558d7503f2233a055c76f1aca075c6b080a51af2035c0558d6d2136003620081b502b20e9c24680c1001a3c22005c0ab1ada426c0528d7901ae1dbc6b281d71ac206d402f84050c72002c6ba81592a0612349fc40c182b20e9c0df400b814a35e4202860d015635b484d80d70ede35940eb8d61036a35bc06c8d6901d2021c04480851ad635dc6b18fd72362121c2c3800b249203046b840e983ae3584074832b1af503a60528d7901ae10140eb8d6100be02ac6b6909b0ede35940da86f50f3e18346b780d91ad218e429e843907ba) (ReplayFast.packedGroup 6 0x3e7413943bd8c56454a1ddc69927cd0ebe33d867d173d0e7e1cf84bf12dd0e7e1cf84c3099e2e621cfc951096a254a1c6cd3726862e744b984c118310a1e1438d851b0d0e2e231851d1bd644fc1a484ef094d0e1e25580fd0949028668394eb014246d2055c305060e0a640554353853208fa1a7c18903be0c9446f9169290d0d0e1548f3286770ee43cb85e0865b0624a43432b857e4fca180c3230d8d0bf629492b885ef46b43e0854125fd0bd635982b90fb10bce30686390a861b1a176c52908d2462a172c0390ce251ba170c30f217d0b169c08ba506c62fa2159c5530d0e19a2158c5a128cd0a4e34a8525051b18c435f4103883a040a145cd8b1cc90a1e0498d851c9609b47284285a24e0e5a140c01d005a049a13fc29921f909ee059912e84f300b40189333230a0e0a131c05721d90976070809c84af014c876424d8d661f02118c6950d8508b686386c2844f07548ec4169a8d605a483a94bd0289084656c81e51581083e20983d2840b02b405b81f68407094402d4201857e47249c841ffa312237a0fed127073507e686e86a883d711c42378fae83af188434b86c0839f0c947c786d9067507162169092837f00c412d8261052e21220dcc6950d1a17420d7c3cb220506460c881af1a22090c75241af848e08120c8cea11a1a091474f4173805a006c112416ba74e15c20abc42f0c7504f62fd884282771884360413986ce1d1a09ac67104460dec2c1413186ee120a06cc2bf0616047c16e40d78d0a03640988a9d01ae31ea090c2bf0616463a08dc461233652cc23e812102360e5491388d481af04c446c868118ce224c09a860918ca50e430280d6826b04d40988b65160a0c8c33c82a31446536209ac1310d0a2a745b28b0506461a0463386831886197c23092290ac231a4993825125a21d52098c0d90d061a0432f867f20b21b044628c47118e0c8c57d8b5902623114a1c80d705520cdc3aa8743063a093ca258251189104c609a80d920b21a0c3428a8f0cfe1b045ac832f0d7e149c292865b118e23140648139026225fa09cc1ef0616519480d413581b241643418c171432143406c90590d0619fc3608b5915f60c8c4638681188e231432c867905463804a6c80d70c1250e46224131843e182415185710f5e1d6c395906b02c60932097c055009605fa07ac2bf0616405a06ec2bf027e0c2c80b918f0b663f4c25640d981ba036431280d701ea31a42fc860d0cb604bc31e87cd0f76178c1288b04825f0a9c5b2410b87f60fdc081c34907b503d634280f514ce18cc31880f50216148c8888331111e2244081410b81ea1a0c5d440f58c6218cc341868501ea237446d8c49153e148c88883310207383406440f58c661a0c07a810322222bea081c68315f61af40818546820b0a9ca1b935d0c79040e3428a4f10be21841988a53035503d62fc860d0cb6040c213863b01ea1f32081c6310c661a0c2a385230a4e231446380c909ae153c0f7897e81eb1eec91a40d981ba1a046338c750d021a0c6238b0922220c8c2d48c250cbe19e406c832881d314344f540dd8d061a0432c86790c56188463b8c67188e16a48888c2506462da470080d98a1a289a06bc2fb18d5030640980c1099e135460c40d5a9ba25da001c0031ba236fc1318dca8183204c62a881309923082051ce5f1c36054c6a440898112265c4be84b113110226044898112e50226263902880ef19b433a830480e7329465381ae80e314042fe83b90eee36c2037d4ff29b60322036d2511c7901a623094c280bb182c953405b8bf24c7201cc3cb0be900d6a79850d0a1230ca010c3f300273e2c1fc40118d62003e33e93ba8017181430785570e61001e14e9204800b03fc80e400380063c641348ee8800709b41328ee08003000c0008d6904f20a1c6b68d7f1afa19141574001800a359400180a9002202b40058cc300b6001c6b8827b242e35b46bc80010071001600880ed1ada000c13d8d7104f235a47fd8fbe8007000c0078d75000a35a4009840507fe35fc6bb834f00e5004e008800b198635e407886d0800b00440058cc3000a359ca90800f1aea002c6618403080a35ec6bf85b30271003e0058401081e10346bc8d7f00e235ea002c207002202cc11c8d7d1c1616844608d748007000c6b48005000f0044059805b021635ba001c0050026358400880cb016a002c661805d048a090c6b68d7d1ace03c40768d791aca055c0da80210f46412436d90451fe6003c6b98007000640dc377822b090e1f4c8ac8d748043004c6b0801101da35940da800b1986055c0438085280200d2007c0110196002c6988cc2800b004c6b08011019602d40058cc300ba35c40e080211ada03c40768d791aca055c0028d6905c6090c6be800f1acd00160108d6d000a35c401cc00b1986408c6b380390022004c6b080ed1aca055c0788d790382032c02e94751ad60a0436f8d3c804300140058cc3048e09140108d67040e35a201dc0b3046d008600880b30016330c12282371ad100166b880211ad200ec0428d63000a016c0cb403b85be004c6b081c10022032c059800b1986017482490450e0201b401d80691ada35cc1238d7d1ace382c90a8d750b0e064a036c0131ac200440058cc3000a016c8ef8d651fbe5262034c00b1986004405780ad000a00ec6b68d6f05d60bd43b5820720e5)) (q (ReplayFast.packedGroup 6 0x37c6ea8043029e025c78f82651e623fac0b08d48812f053c7f7827b02be3af2021c1a7007a03e408a86f70e12025c79891fd00863c7c0ea90fb1e89025e0d380f9007a045437d86e90dee1c24068809704ca0f7478f8edb1fde3fd414b8f071e8a3d6c03081bd18be10442058c971eae3d5426e945a806f005c2778e931c3600dc0d081a71d7a37540e480e103ee05343a49110806f005c051814f006e01844138823103e3c1c19282271e89028e0a2814903aa52f201bce1b002e13bc74980f9006e0b7406f8dd5007a045437b86fb0e12028c06181b103aa3fbc0c78f4506323c7a051c14d00863cc41328f1f04123fbc7fa82971e8a3d6c0de8c5f0822103c7ab849f1e99010e8fe8f1f21f647447a240379c36005c2778e9301f20b3c1608eed0086045437b870901a637548268d49048e3cc4a048f1f21f63d140ea91d0802f005c79880a3006e42bc8268eed048e352200bc0a3011600dc82982dd232e42b4337801723f61b04a1a86c2814737540518eed05ba0b040678f31281209a478f40cf9baa028c1368eec8147386c6ea803d006e397c07b80cf1e6247f4076931b1e3e3c1c05181511e8a0b8c8a186ff0e0a1b24366833f11d6161ca0282ad05220e647ad87f51e9905460e5828f06660afc34c83068147053c7f580a2819f386c6ea803d010600dc72f80d1046e082476d8fef1fea0a5c78380c304ea3d147ad81c105c6054474981a7019e03dc86a903282a300dc70d8e5f01ee066c0679037081610440a842378dba37520a8cf5709e23d52067c14f20ba028a01bce1b1cbe03dc65d8cbd1d7a05440da80371baa00f40d480cf022a079c37b86fb0dfa1ba438c87e9012e52ac0f482df0a0e034c11b8f451f623bec36ec2651e3d034e77682dd04da09a41608f3128123c7a01bd04d1a92037c776803701c6091c798403781be0b7416186730cde19d475e904d1a92034c0bc8e1b1cbe054404c809d0262014c40b8f490b0600dc0d08e93229207447a386c2806f386c6a4803712121b741b2890081bf014406f8098846f06dc07b811503ce1bdc19a86fd1e62450c8118f0681bf038475e8e1b01be35240ae803701c63cc406582371cbe13bc74980f9034206cc0f383351e8a09141138f06846f038406f8ebd036a386c07b8d4902ba00dc0718f31019602c40598051059e08dc74981a10546079a11bc197005a04341228f07044a08dc8e382388dbb352470d8e5f014603dc36e4087810e09dc824488f81e2114a243c487262e2f2c25e896090c3111432883f701c6205a0b5c6090546087c0b5485fa62e26245da84d318a9205e1fb881707e5210e30485ff192520f621394329063180c3f948138aa646ca408c6990a421b0a402c5111f590fa6288929f07d11ffe14285c08ffb530c33891948ff73eb41dc93688fef174c8b347f18e7a52b23f0c6011cf51f6e0f187d983121d023e9c1890e3d1f0e33d860104991e76192910d29591e6e192878fa01a52b23c6c71f0f07200ca56477d833a066c0cf810d005e03141cc84ae8eef19eca70477583a6066a0ffc1890d66004429d81fe8e830c943a0871e8ed711843b547718d2e0d1c33483988ed711f4a59876b230d1dbe21786408ed70d1c9f7476981ce40fa3b3c019293d06ae34b85230d8626dc0d54765864a1d323b1c32522f11d860ac8cd48ebb0aa452447518ce619c40a0810e8e9f278c2818b6c82db15240b681c90e8d1d36286818908b6145e803948680ef01dc14c85168e93148c86447479c1a07c42a447318a124a8a397c10f11a51c9658c850913991c86283850f14691c7e19294868e37384c68d8e468e1f45247fc81968e1b53d4286850513b11c2e2c1807b28bd1c0e22286508deb07940ef89c68a3b14748bb46f388d214a468086970e411bbe2948d010d2e1bb636186e383a208b2370c9951296078c48746df991a422c52446db989613ca36cc1d122911b462ad85811fce45aa35dc0e70a291a6e31094ea8cd314c48f046638a2610ac0384655885e01c228dc1b30a3505a6302933c800f03bc00340fd81fa05a2323c40d28a5003606d800c8c770564a8245c38b86233230cc5c31b310f1e1e394f684df17fc137458f839a444a2a1c6710b1d0bfe2a1873e844f0bfc113461780963e9a30ac5611db917a60aa94508bc71a5ca6f45e1805647e22efc2bf26a9176e03294408b6b140433145af8d6219522d2c2c727bd1676357937c8b2f1a3c896458f88de4ce22c4c6af2731150e9229382873f0e7c9d8453da0564d0a295cce327ed015602a90108a37033c69945178cda351228ac51507560e9c1d18d548a2b14541d883ad1ab114567b183b31aa5138e9348f4c83fb19ac33981fc89b70a6411e44d9a45e09fc39f44a98d66429a253c667063d0a8615086150c7912962948d07252e4602251c325086d128634583890aa608ac2ca449d8cf6126e154930089334154a4344958c123f6471344918a5a447a247c68f240e48ec945829b1c6509ce39a8272887b389c965906a82af180c0ab4439846608620e2c603038910de15c8d9c884b5224878847e8847140c0c49344883747b435144138c0a1f72003c419000d10261158f10880f118c96b90d68807148495843ff9c1a11442a343fd8a9e407c0bd43eb86fa0e0c02983f687cb36a46a043c1a26e13da1dfc0950a1e) (q (ReplayFast.packedGroup 6 0x36da041c5dd1e5d018e046910880bf36840d481a11b29010639b826e8077022c001400580ca012c1038fc3007602b405980b5242a001405285ad00820d1c91380c1072d0016103804b00763f0c0599215000a16842d5804b1f86019405682bf0d3a114c33b8f9301d602d48268ef30082042c8924041809600de2bf8224801b493c004cb6309662d5a002c207009600ec7e180b3242a1a742c3905b029e03ac06580b5016202b47e28769209a0194171859b014e427413e84ab000a00241d3800d006e010472a8e410a82186a020c3a7032601048228d891b061dfc2a08274806f364c0208e6a801b10041d382df001a12342498391208a1dfc01b843500be06ea01bc2070a6e00dc6dc80411d95017e13a84351d5e0f9c6d640098d3a161c0a782df019600247228ec91b6e3b5c24683410746020c207849300c6510c0544009815a12ac34e8587029e0b7c06580b50162017c0048085091a18ec383876d0146103c93a903a81473db41d1838e810b161c73a8d911cce020c1d18691036e06cc73082291c6900262a68009091210345d588cb074640ec733405f85be14dc29d8037001339cc7be8de3091a103c041903a800b0194025820700763f0c05680b3242a0b8c13e84ab0d3a166c84e80eb016a02c43b480051da2002429b853b1eea00de29a91b508a641dc1758fca8013012c7e180eb000a3de40599215040e00ec171859b0d3a00242058f7301461b02004c06500963f0c059921520b6081c01d82e304fa03ac0028e6d0ed23b440da904d1bba020c02f80a70b361a740a782df01963f1481d87a3206e021438a80f71d2e3e14712829102ea0be4323400580963f0c0599215040e00ec171827d209a3f1484e80a705be03ac0658769000a36346da8de11b9e376402f81b50a82520c1d682750efe1dec38087a3001204b2002c04b1f8602cc90a905b040e00ec171827d1f8a427405380eb0ed2001473183ad07ce390c73780fb010615040998639006e193c4504133829e395c79c816707ce0fc470c40fb800a012c103803b1f8a3f0c059921505c6427411292dd026606dc07d86391cae475c79b413380963f0c0599215040e00ec34e87690266390a07dc00500964134103803b1f8602cc90a82e3213a03ac0db80fb1cc6475c7ae40fb875a0f9c1fd8b94800b020c02582070076416c7e28fc30166485434e806505c6166c84e80a7029e0b7c065876900be04a41328ed31d623b1c2028639075a0f9c84380fb03823a0c761903505f2532c002817c84cb012c82682070076416c7e180b3242a0b8c84e80a7029e0b7c065827704ca38ac0ba8f5284cb41340258fc30196081c01d82df20b6053c0538fc501664854171909d04ee15040da812900be020c20280850f461c543bd82651c3a38641d6827484cb3b6c82d817500963f0c059921500ca081c01d82e30b361a740a78fc50ed2413415f852b0c8e3a2c132833484ef06d404180f70dca40dc20286cc81530d5474282291da90106020856d1f4d01061f3804107420d040c9875f06d9029e7e280a71db61ba2051c207009600ec7e180b3242a1a743b4905b23ae40d417c80a302f9029e0258fc301664854103803b05c6185c76d944b00963f0c05992150b36081c01d869d0b0e416c0a780eb016a02b47e28065014e02a413e8e5304ee396213ec04b1f8602cc90a820700761a74099d1d70d8102a67e28289050609f472891d71e29029e05480a705be123409987070eda0e4c1c8833f068a0e9c913845307b63dec1418f288dd31ba479f82831e2d1ba613b827d1e4d191e00294ca8927070c2498fe30c8d0d560da81c11d89021604290408147024433b835501451b76276841d27e91b367b383e71bc106ee76783e71b7500160468f9b08a6001207dc40500be02140dd80fb006e40dc06d8eb08d3f3ad46e881a31d1d186e13a8781080a09f431c861a871f3de41c78f6c89571a7c25592890cea0302364c67b0cfa30e2348c34100c503069a593da81130304044406380c6103c823452b8d3a13c228dd35f18f513c615f907a893f11745a544538cee10ee238846f0065104655f8b85064a2ca21eec35523910f46338872e8517362c1458d8f07ce39c2096c1b502b204b21c3c9f9140e12d44fd43359d623a346e785410a350b8e3e48fa685230a4424683351e750a46730848d1ec109d62028639087509a689a80c7111d08de301876e83d342fc34890012242466c2308fbb061a3ee41c341e78a9e07342a341bd88f63f42003c6c30a92001c2a341b18d621404908418f818a0f4a0b0c44b0c9d05767ca8c8d18c612c462041518712333208acb3b13ea078c5e44107892614aa07ccedb1faa0c0a06fc721140a142460140a5aa32169c01880a5016608e2069ca69154e0e2454840d18162031422940cf9dbe36f41328ee6807700ec7e140a380ca0124a6740978a1e142c4f34043a54a14342858a06807b159c1e885f6806f10148a540179c3632ec65e801709de3a4c07c8037232e037c6ea803d034e010c08a86f70df61c243748719012e0c8c77d8f1f04ca3cc414790ff055a3af406581b303ce07a4a558cd30a0e3ec204bc1a701f23d1487d8f1f1fde0a5c63d4043829e010c75e815d20b63522021c1c904f607c47f780ed1e3e09947984037802e13bc7498e1b006e00b4017810705ba) (ReplayFast.packedGroup 6 0x142ca70419f875e04340cf81b119fe142c1d782110fbe1f743d587e706ce488c09c8bdd0cb61a8a15bc511245906c65e78bb908b6498c73b419f95be2b6c56b8ae307720d9c05181998c1a102a086c1b1021a09bc34694bf0ac206640e991cf0ced0436207810c801f003c2888290821b06c40cf8185021a2e2c5cb8b87171e2e445ca8601080213fc1089065001e298428884b51c5a2e22086c39307e206c41c985cb033e06141be83e706ce39a40868367177e2f5c1db9280821b067c1b3850b030a0adc3368199021a4ff436143b78f5a1e2c3d290050a16116c8af84e708f20edc24581c30bd21c1c3cf85191f8214dc2268f6a856f08441ef8bbb17b2003c25a85111bee2eba0d8c1b106ae0ef415b4435864a29b215bc26f056d10a6016936a856f0adc207c5d50805102e5699283096a416456a44039de63ef41de42b783620adc5cb8b870803008c440866d098e0c5c5c684b5000e148c5c442b787260adc1f8cb9b174e2e84340850107cb08446f243578cda4fd436e910a856f142c0d885cb07260adc1be83af07ce0d9c74a821106ae21345eb4357842203dc5dd818913e10ade1be8adb15a62b5c5718367096a100c2638ad507ca2b649fa862d20b10a86300821105523ec4192830d14c10a0e108884c83671b3c3f192ae83630ebc10881b1076a3ef4141868d263e0f4c1ab8677056e0a840d98b8b172a2e1c5c7845b09fe180459583e9a68e4d5c05f42a18d1a19dc3159271299240220d9c393263e0f4c1ab83f103662e6c5d28501075e08442f8860d268e2cb20d9c393075e084428581b317722eec9ce884c83670ebc1f481b306ce142c1c982a083670e4c1d781b287e34c7c1e980310bd63fd480443e988b60e4c1088adb15ba0d9c2a990270d124894525428383620ed41d7828317162e5c5ca8b87171e180422d84ff098e02fc18b8b8d0a2218b41ff4317898e2e3425a905917110a0e0d88fbd0506175477942c595c6131c56c428383623ef4108831707260844280840f0506172c1c9837d075e084422d83e915c22f7c5eb8bd1058a1a042a98e951e4a0c6c81343e988b614041c983b5075e08441f383670f8e0f7c5e287f9017e1de41f442838a020e4c10885eb0bda103c1c983af0422116c1418bdf17ae2f4416284b50aa61a045d99027056e49e2141c5010b960df41f383671d2a3d947b88edb1e1a163456e818907e106c60d8828321ee09ba150c211043e3f6a0d9cbd1166a2f3428082110c7e10bc5e187c10f9a1adc3ad84310852116c44d889902d20a843069009256241641918511175a50dc0078423036612dc8174283836243dc108828317162e5c5ca8b871722181427f840a850743dc1be8211062e14041c983af0422172c1f3840f0bae084422d83671e4a0f9474a8f69076e100c18c831b1ebe1af42fb8f710aa2159c141902727de3d942c58401291d100e57184c7096a2b642918ad487cf008c44e8b9f17a612d42638bad17861a5c10ac523000e41620d8c21503621a3480492190c5e096a1efc21101ed06c610a81b1172e2e1c26384b5171a44445c441b1842a0ef410881b1062f2ee45cd8bbf17764e7428580f683630e4c1de85cb06fa0ebc20183e703622b4c0c480951d2a3a6c6d283df1a1e3a720d8c45b06ce3d7c74a818903620c5a201c50107260df41d782110b960f9c201840f974e2e84205c6811bc9100e280845b06ce3d7c74a83f1062d1006966861c862f08445708bdf17ae0c5c3408553204d0fc610880f713e106c60d88adc87cf2e7c5e984b5098e2eb48888bc287cb3dbc7b484e11d29085614a825b042e085478043938c06181c5e84391879645b427b438f8ba616021b6c5d31fcd0d565d393a117a50d1629086710cd613cc2f382ea86831a3419a433f804642da19ac0230a4236ac00382ea85f307bca1942eb8a421afa13ec27d24c10b8e2b3945a85bf121c42f42118d66084456042918c5648b2144c5210a910846359821115c61ac456b828915b214842a485470de646ac56a84b515a50a26359853704222b8c3588ad7051203ec94142898d66084457184d51259084652d86b30d622b5c496828915b208440fa8caf061a1bbc25e8ad485131acc3588ad70a42100c3578adf0c422b8485083230c1a0a1e153833704fb1d6436a816884ef140c9a24275867a077c23e89e684df173c86641fb8a422cca05fc6b11f5502f69ee8146815f144c211406784824962032c19119ee058c0ac871719e5008e0fd886b017e02bc0338065055a0a8c67b80231a22056c71d4023815e008c05e81f084cb332c0ad82868453206c35341fb804620320e0c60f02d106ee30492bc836f19d424141b599e2055466c4193864a505c7c7406d8b9a34a2011c06d061601b40118193062222920c9c023108a008c43586850d461fb43ad8193264d069e358943e8343154c4254175864a0f92036c06700ca05d40c0806d101905d605e80af03e2019c032817f02463f2c92b81fb02ea148c8f14193864a21620bac175099612fc4594175911612d444241338a060932096c5610c56491a07dc123235103de33d9210818303046af94451eed032e2f785f5052e5272060ccf51d6e3572054d3730f9618f2053c0e7228a1212052c55f040e1602051d223235e308a02fc05f1b4d021604281a703463842042c0010342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180410887df29c21cd436a835b054e09447c88271202a109c04983b507e9021e1d7800f017e021c06e8bdf0c0213fc5ee8b3d10de29cc18b835e81bb02fc1d7800f010e13fc22d8211031a2cec59c86010aaa1f043ee87e5255e2cdc1558a57004621b4267924f264624e482c80dd0a4638320c6c3af001e021c27f8211031a2f6c2fd8de505f648ca0ccc10d0d7d063605f83af001e021c0c681990d32180422d8211098e12d415b91f520ee04844f6832f0662108c28888668333084427f860105c5063627f82110c020aec0d8410d8a22108a043c4ff17a22cd45e780870c1a063205fc00f075e2b5c5708ae315be13fc5608199010f17e41089346801f0ebc043800f177e2f0405f8bbb0c56131c5db9059277902fe10880e90d0218046f2400f875e021c30483af002a021c086825f057a003c5ec862b06bd003e27f845b075e003c59b862b017e4c8a007c4ff08b60ebc1b480bf0422131c5e2800f031227b205fc02310921a644238c7b0d7e0cbc1988511087e02fc1da83eb07e50da627f82110fbe1b54306862b267a2f5a15ec10d04be116c15e8bdf167a0c5c34c831c86bf1a6422d831d84221afc288842313ed0c5e10884ff05c71f7c36a818a857b13fc1db42b78422416435f8511084627a212fc4ff08b6084412f86b70e960adc15e8b3d166e18ac927905926450af61088f8f049e0aeca5d8bd885771a146f242b794da0ef431583b5056e02fa12fc4ff08b608442a981b105721a247d441b194e6131c53484b503562992086cad715c22b8c27f8601021a2b74315840a821b008c42d810d14961a6494184b515aa102c2918006821b0844832408797a206345e98bb909fe18343028211098e22b45e184b5084e44ac5d64015802a021c1d7810d17162b445c38b8f1656116c27f81b1172617ec12f8283256a2e42141ce27043e0a8c020c0410f5d097e5688a6104be40045c8425f85723ff20d9c19f052a085c1ab9494821b005404383af021a2e6c5cf81b1174606cc8008ba083672b4c596825f08ba2e641dc86070a02084414182e112a206cc2918b9d03ca1f7c3f9920b20fa1efc80283190b690a0e5698b2d0422298c3f887dc84bf20141dc850103670fc4958410d802a021c1d7810d036206cc1ef8bbc83670d9c303850b04a60a0c8008bd483631a34310813b256207640cf829520260cca086cbb908b60434917813d0a223eb45e7410d9772116c2858bcd021a2f3c2ab81b1100a4ac20d8c3b90bfa084491f410d979a2ee4346862102764ac40ec819f021a0a543438333175a0b8482c895909922f0a086c62125621444346813b03b2116c809810c833f440c1719446821b0c8c56d821114d60ccc15c8295063a1544a234015810e0ebc0868b871716116c5c78ad1042200549178511027a2e4c2fd81b0827b1cfc31286950ac20da4a5a4015972e116c27f8b8f10fe21f41088b910aa61a040cf8b930bf64d84a7087f90fe639ec18b813d008a0d7c3cc87b1057a0aec30684b5002a13ac2c8876d04bd067e1088b97171e116c5c881b314c2220431085d12892067c325431d8f8a1e543a283b5063a093c88141b38d02154c15c81b285570ae434287c484ab1a243e2410d810e0ebc0868bb917362f049ce850b096a2ea412a94e1177909563109059258d04360868087075e140412a860705560f9c5d183b90aaa094487743e787ce48bc2888dd317ba131c5e393a918390f9e1d783e687e3183472d43e788b60d9c303850104220fc41dc85551ba6488c1f385110f4a1eac30686bf200a1ee433f93350bca0c6c3eb43f1842221345ea43e78772028a155c2550c0e14040868087075e08441558ba70d6e1d2c1db8ba1245e52d439f94130a220ed4191824f017e199c18e43b784224ba43ee42ab810e188415586950ac252d439f83699f7a0d5ca6542ab84aa021c1d782aa8603008c310864b2892137c38e85ef21f219ac09d42ab8c420d9c303850104221f743d4928117b2131c25a8bc520b22eba12ac501021a021c1d78211173e2f4c22d8255179e17f41dc8e771f5a14449178bcd0d02155c865920a84ab18840c6cbd321be06320cfc0230d3231ec87c86be831b12d45e19059175904360438adb15c62b5c569850b021a2b7c1dc81991cb50436310840a810f043467f819f010e2e2c5688b2b172a0ebc1088b8708b6063428881b1884627920c6cb8709fe08443ef86d52562062e306933c810f04341d781b1010e2e6c9ce83b71779021e0d8810d19fe067c18083af07ce094c5d28b2d04a6220c44383b90a02084441887df1cb6405480287b90daa183430882550b6a4ac40c5818d0a221394979845f173241645ce87c7046e0da415586cb010d0f9e280810d19fe067c18083af17b62ce41aec2111f960aa47d8830d064a29ba0d8c10d033e0c041d781b1173d0c0656f8adb15a62b5c129c3670772374c9ab80a2833f043467f83af033e2e2c5cb8b95170e2e3c5958253042213fc3ef86d50552539209ec55504220c5c7d4860d063604f2129c60d062d067e0868cff075e08440cf8b9b15a6221c5d18ba511062e7c5d383b907ce2e8434a8b2d07721404418937b202a396c802905506ba0da412a82530c1a18441f884011cee13a4333851106020c7a200c18b031a40c21f8c431055646b21f3cba50f7a3caa1efc367076f) (ReplayFast.packedGroup 6 0x18ac804833304fe0a5401e8596846f2e1c59682371739055e1d7800f03160a741f382110c024ac430687c10f9a0e4c595815716650e4e0c583af21420c8c17ac2111c010a7600783af173e2cd41088b8f0a160e4c5e887c10f9a0f9c5e18237855208da0c5c015001e0ebc0c582f508622f7c59e829d08be14a483b445f8c0208445d38bcb0a0a1f043aa845f14e61a643618323286e078c4fb445f84221fcc82a82b90e3e3e3c0c2824f1a0213d41728bb508ae4d9c5ee429d974e27dc286829d0cfe0cd214ec0230a422cf430088a704221f043ee87f30eaa415422f8a730d320bac3618323053a0cc421f924b2865117e10882b90e3e3e3c0c2824f28da0b9422b8bdd0aaa1f12218c431001e0054991907705fa340415c8685064a061480186a288b7141428689ec8863003c290801508622cb419a85490d3207743b18a628863003c00a8521096a0cd42a486990d2e0774927876314c9103e89b937087cf148421842f58316003c10882f5174a2e9c30083e7081e2e92218c33507fe19b428f440f970e2e9c04b860104220aec205c2c514c50bd60c582f52646102c9198bde88170054998800f075e084430087f320aa102c5cb835517961f1c25883b5176a11a429484fb030a1c7c17e440b842218041f3d33106d30aec17ed07723ea0bf499042f5801e0bd45ef84b517661a5c19a42f5801e062c17a8601001e14841d78211172e0d5428580f70fba2f643d4829124462f7217ac2f505ef143428589e485eb0b141088601057612d43798a6483172e7c1ef800f173e0ebc0c5850d13dd062e5e88605166a2f4c10887df0daa084415d8a6b0d32062c175401595b60bdc00a83af001e2b4c1a08ad90a0a008c42d8abb05ea2b7217bcadb15c20054569800f075e08443008ac106822b642828087854e0bda00acadb001e021c00a42c58d320cd2043cae325062b8c0438ad1020b14848bb408795a60d9c303811715ba1894205401595822b6c570860115c6003c00a808714964a0c011869910b6148417586c30c1a0a741918331020a10fc0ee9432810f180456986850d461f941088db3137d005656d8ae315a6003c1be8ad106ce00542ea8f4b0616133c496401595b60d9c570860115c60b1452585210d0a045c7d08add05222b7a007c087001e0ebc00a8b9b173e008c4f3850311122aec5d082f58422125212fc55307cd005600a8a23010e003c1d782f520260fd412f8b3113d62edc5dd8a6703c61e6a12fc21108b6097c1b48b3714ae273c200c55305721a24115879126ae455a1b4c36907e10fd60118abb1a3a1cfa1f8cbc514da1f6c4f8436988b608442a9836903120f9c53484c914b624521f3c2b90d12434438f4369842226a415c8689210652b217ac0230422216c56d8abb092a2b7200ac02306d20054043800f1bf22aec34694ff088a0ebc1f382f5166227ac5dd85530506087c0b58bbd01261884424827702760fec958864f03b20e0c1318d5b0336016402f42f5a026008c22d8df9157611141f8851105ea2cdc52b9241139d0bd617a8a6d0eca27c21f8c68d214226dc95b42f588b6154c1f8868905ea1ceca5643f18aa626a40c48e2702d61e94049900526920fda1f4c1890f190f9e5dc8b3513de2f340c4878d076f404c5354369802a003c0438adb1582008c6fc8abb15ba087c1518e270f5e1cac7c0901314950c76a08864c85570824a2342778cde19cc160813b1fea511a043c00f075e08440438b9b15a62e7c5d3860913ce140c0cc83b71741066628187f320aa0624917873f0a220c8c2538276810f003c1d7808706d2288c99183df0c1206649638bc0833341dc34b821108b606644fb84230a221afc310831c8333116c83b86970422131c15589ed0c4206621efd0df17850c7683b85e30d2e47d422d8211055627dc0c482770fe60c7428890550c4a1c7c9e88a72855741dc2f191f508b60844263923713da15543ee842305561444990922f27a10da600783690029095640b825501310da606e835f888a45dc2a783c301c242b440b8255803e1c8a06ec4450c42212482c864b0c9e037429283970ba206e40d8c561285d0376310854b21521afc34c91fa810f2b8c9418015001e111425a912b15a9003e0078087174a2e7c3008b9b075e03740c68b2c810f003c00a83af036208440438bbf1662404c533832513d61434700404180824a32043c21108b613fc1af80871676404c53882b9064a21bc5ed89f503121d3438f85110e8a52fc5eb855304a90b8e15c82110aaa094443b83210c1a1d1482c87c50d162cba043c3690c0213fc22d82110fe64154171836909fe116c10886010fe6415415c89cf268e0fa40438f8f0c1a0ed44f9824f0be50da630084ff08b608443ef87f30f56401482a83690312108c8af8511076a4ac4850860d064622b418f84270cca45c42b74369a02626a21afc4ff04222f4459a860526e90c5e192873085c70624211933f290d0af610889cf056f0c948f7425f9786132452d895883632b6c56b8ae11582180427f818d84224dd2074c1890931021e2aa86010b3a0ca47d4860d1e35003e0078b9b174a2cb404380dd8a06279a043cb9f010e2e8c05fc21f26c1021e1088b9f0c020ebc3ef93470c1a087c39a87ab0c023e0c2b8824f0aa217c2007c015075e003c05f808717722efc5988bbd01d2)) (q (ReplayFast.packedGroup 6 0x78c25d8bad05f629ac3a08185031234045dc42fb913a003c08dc11b0ed5035e00782110d22035c5e88bdf05f627d45df86090d95035e00786910b5214dc36386cf063e140c5e080d70d990c7e300867b0a6e08443ee87f30fce415418f8ae3114e2ed45e0818908ba108c38f851114e61a64372c0070d7d0c7e300867b04221fcc82a92af1bca197432f868301ae2b545d7818908460c7c288832304611b3e2d489f713d21a0c366c6a30fca1e9c1ae46c7801e1a442d489ef17a62eb45dc86830a061b1a365c5031bc91b1e108863b8c0a37921aec123090a0d6c74842758c7609d45ef8bc909aa257a13ac63b001e0b7c23086650cf6180434f847504ea0d7457144758a12140c3798bb684eb180433d847504221f743e087f91bca1ea43aa87130cb6352c1ad8481236a044413a892d12ae37244aa4275855209d234fc9f711fa13544f6466597a649745e1435d86ba2f2a31dc00f0b5218ec5ef8bb30986257a31dc00f0d2216a42c586650a9a140c31d469188c646a4a36852124b518ee300867b04221f043aa863b067a258231dc601042219ec3e087cd0eaa379431d948c8ccf140c2878b8a8ccb003c2d489f713d2130c47e46478a02279231fc60d05d5147e0ef851e8c770a9c0b48e2f066d18e6300835c8c3b118ca36461b93da23f429589e88c2f26a42848a688c0f26fc2848ad88c070a9c0e745df8c56177a2fbc9a90a06299a2f6c9bf0a062b5a2f5c2110f821d5419c8fb1055204522f4c1d9261e0cca2f3c2a70d3d1786a45854a8bbf21241cb8ef28b7702cc7e445b58d8a072c43345ab8d2a18ac363459d816a03140f84597a43e17d2298c531019116466798d0c8b1b149c361428d8d2e14c4146458b97a625642618bac8a9b2f044aa84c31751150619791ea8a7b1a3400392b08a770c9438f8803086d14b656d8b35178629ac5d689590a570c940f2851fa01a10da28cc62b0de113ee05e830889d319c433a87fe89cf2f0c25d8bac89cb27dc25a89e881c7038c04e44bd8aa605ae04a816a896f087c71382a32129008e011877280c7008c03144538046114a21dc02308750f4601183d0800f008c00340558046015208dc023023507ae01181ea84f3008c13c44af8046234a255c0232725129e01193e28933008c55d420180460802037c02300dd1256011903c8927008c839448d80464caa245c023230512260119438890f008c8bd445f80464f8222dc0230bbd0cae011832a887f008c9eb4431804610fa207c0232309102e01185e087ff008c8ad43f58046458a1efc023213d0ebe0118fae8193008c0644033804600ca1c9c0231f250dae0118f9686d3084415d434583c6498210ac0230d1a085219ec2a905fb077c19e42f78ace4d3a17ac367129d025e82c8523225610641ff403da4c23e440ee883c802b14848c5400f802a279c5cf8097007a003c1d7821105ea2e8c1a085fb173a142486687dd0b8e1ea47138ba085eb2cb44f3868d042201140d7813b173a2e1c19182fc802b003c37982f5002a00f400780970d1a124417b8341068a0da41e3839706d612c45978bb105062eba1b5c6250b8e1cfc1fa85bb05de499a1b4c3af001e005401e809705ea0bdc1a0845b068a12c45c48bb106ce53821a2c0231666225c5e38abb05062f1218bc1d1032e11c4387430f8a4251b49da84f685ef008c17a803d001e025c26f804515760bda17ec6070e610bde304845b075e084417b42f5801e0bd40078097068212c45e142f78fba1ea4713830e812f003c379800f007a025c0829076835f18841e581af24de085c335818b852a04ea04bc03d002a003c1d7818b173e2e1c3038ba704222cb44f3809705ee2e7418b82fc85ef0844290922f17424194205429d9fae17020c5c00f05ee062c1ef8345053a0da41d7835529c22f721b4c21106d10d16007803d03161a6c83b430f978a12c45d742b58c4242a435f866d0cd61a6427a82b5288d0bd63798bac83170bdc01e8015001e0ebc02286f3180e062a14ec6070bf62e4a0c5c045058a062a0c6d17f05d5062e10887f320aa062c59e84b5165d062e0c582511f1e29cc25a8a6483174f045ee40458c4214841758345215219b434c9447056a51b201ec18d174a2e7c300803d0316005400784dd075e0844596829d173a279c28487dd0f520bd45d1922326c20114300863f04a20dac80a42f5973a279c2848ba504220f2c1de8ba101ee0d6c22a82f501a214b420742f587964c4422a418d83160ebc14e818d17a22cec5e4830f1f9506360c58fcb053a116c0c5818d16660c442648938831b0e4c300829d002a062c00783af031a0bd21c9c29d002a0ebc5e189ef0c0a0d761538d1e861f1824187831112bd0c3e282821126990bd617a8323064a42842948bab14ca1324187895285e3154c34393a2831b063428282a705420c941868a6885430cdc3ab873d06220c344ab843714d10a760c58341001d08de17892a0807b062c007803d174a0f9c5e484b1176608dc17084c912bd08de29490a129d611a4346822d03a2075427d84af2a6a433201ec03d02af0bdc04b8b86807b0a74300800f075e08440ab85210f821f3411b800f02ae1484294803d21862cca01ec01503160a7400781570a4214a41d7853d1f96433418785cf0542084430087dd0f5214bc296852906ce04e4a70855106ba) (ReplayFast.packedGroup 6 0xd042d48199033e273c5988b37035a295a0ccca5b0332149c1a0844506be153c31091310c9d067e0498a5b05fa021c800831f1f960d040cf82d70126003c04390010b5212141ad833d043e0a8c74880410f4a2ec44ae873909450cf64d48a6d14c247a40b5431f9582292c25b8adc862f425471342fd810e024c59a8adb076e0a8c19283371d021d5c12782510e7a2f3ca56941317990bce91785e90e7d0b8e29790a103a2331a0fdc1ad03f509d64e7861b1351097e29a822c83f70fc459b41ad831219ec108878d08021174597419f8d1a188409d92b103b20ccc14a819e83331a3435392b1027b190c2a3411784a244f208ac18908ba11d2051c3b908ba062492684ea8127024c0518bd30c1227dc33d8ae3179614241268755167a03760f1906a8127028c00785a9176a024c4b0869117821174571808713ee06245e98123090a03741ad821f17ba0d7c7cc8b96821b108414240d78a4e5032051c00f0146035c599810d1f7612ec59740d7821a035c05181150c12003c09181170a12140c8d48bb6822f003c04381230cf208443e087e5255e045c43a8fbb027a12ec3988f43175d04f634c8087001e084456c8bc50332101c5db4117810e19e410887c10fca4abc08b873106461cfc21a8adc822f0da45344115821a028c0078fbb09cd043606b80a3010e19e40498211127225644ab860929d21f9433c82110e624abc191873f12b5035e04980a311fa003c09189ed0976466c4f440a38126021c00780a301ae2cd45608939024646a423f84851662115c336835b03120cf410f8b3906be3e6459540d78146021c0078679022a048c8d4847f090a115c336835b067a04f4304835f0cce045c0868323010e003c091847f0cda53fc24285a90cf2084483e81dd0a92153c293844508961d9c064832f01ad0436108873f0d862b740868bba827b003c0518115024646a42d4821105fa2eb413a8bb8822b024c00789590c120454281869112a904562d489530d060f92051c087001e16a44f780a3024627a423f86830cda3e8c19e89f2814723f4049c2e30126028c5e58509167a2f4c33d82110c124d32051c2e3029e024c05185090a062edc37982de81470b8c0498087014604540ef86090cf208443e0907d0fca0c8c957873f09aa2f12051c14f0cca024e17180930a1e140c007814f010e04f45e98bc1172e0114231852117ba51b48c092b7076a09ec89d85b5090618341ad80a2827b0b8c049850f0a061ad400785a9010e0c7c2618b89175211142318521286651b4917913b175e4eac2414093863e10dc00782e315c60bcc2d48bb5010e024c022846328da14840fd922f14e61a6418b4093801e0b8c57182f3167a077c2d48bb5029e021c5e0845d01ba2f740fd847514e62e5c34c844529fe042c04985170a2206b206ec00f0b522ed45e0845d15c62cf433d80870422037419e813d0d322f6412f8a72862f0c5c36145178d321b0c95b83311f1110de00785a905c60c7c3048437010d11d63cb8d80886f19ec10887c10fca130c9578ad5175e066434a862505d62ea218fc00f0b52053c2c542fd810e182c2ff831e85c70bf40a7869e83f714ec33d82b90a6e2ce42aa82e304a221dc22e83210c1a2cc43a281fb0e7a1b141918436867b188402280dd036704ec0d986be863f2e3c06e8bce85fb003c2d489f7098627a217dc551049e00e2179c185031218745e042bda95e1b02150c62b2485035e108948d1bc9021e06b8a5b01ae021c59d8b351582273c00782a1166619ec10886010a121fe43cc812323522cc48368fbb165d0a860438b35167a2cec30089cf001e08442d48691165e2cc413ac6830d95035e043893916762cd4300867b139e003c10880d71f9643348098a570b9e09d40fa8b3303c214243ef87ab055e0a94748821f06b63a8416c848484eb19ec560886d0b521a4429e8b2f1662144422e868b0a06062428b879106461554804862b1671035e0438939001e2cf406b811589aa2cca06bc5a909862cba043c0d71f960c4413a80d7219a003c809808715c204545e4895f13ea29c42958741176606240508bbe810f035c80982f31f9609d486682bd010e0bec28484750c2e2eac19282a905410bee300867b0f8617ac3aa8325067a2452179c27501ae4334007852d01420bca043c21115b62b64303867b0c02021a15ec00f137e27bc4f689a905f619ec30082bd014213f44f5427581ae003c34885a920260bcc17e8ae112be27d45388275177d0bf633d860105f60c7c17e85030bee2ea44aa83250a3d0bf6300867b04221f0c3aa82a923de0bf41928914863f084449685ed03be126a17dc9bf11fa26a44f482a9064a443425142f395b627bc4ac8bb914d609d60ef87d882370e4c23f40d784ea035c17d867b02362b8c5ef8bcb0c7227da08dc2fb04ea035c007831f05e611d43638ae1022a046c3798bbe8237228c00781890e82046c53846c78cf6084430087dd1bca1ea432d8d4b06b6048c8cf42f385e62f2425d8bb285e70bcc284850301f62eda179c6010cf608446f287dd0f82196c32e867f0d061ea43d08d4b15aa2eac1ad8d1f03c61cc48da832317520bcc211853911590c7e4fa89ed063e1b1c27e86f313d51b1e300867b0422379415d87dd0cb626a43d48571024622a218fc9ed097627a217dc27501ae2b6c4f78bd31786))) (q (q (ReplayFast.packedGroup 6 0xefe1df886a906720cc50c83af034e1ff44fd486d9436140c621486b89aa135c2618b330b522cba433c4d7001d0efe42683be8a9b1abc35085fb1f4237941ad8503236a153425f897e90bf241c25d890290b3259425f894e90a7240c25f88fc909b1a1435187e30e720ae419282e902b245e2425c2a728492126993832515e918fe34a863e908f156445e484583be1fd241ec2a51e6520e64de94f9158516563868de48b27155c11585930b2a18341c4905913a9209e2ff8db286e70dcc21f48238cda1b0a40fc22b1d4d206e30e8de4901b416439784190b3a2a5a387c66f0e1d20164718af28a6314cc29843a5a0860e946a6480394c612fc53f4801a36a24723ffc8e312651fd64f081e514691f5e3eb926b219e2dba3c0c6750f010cf634b833c8ee31dc49d74279805209e236cc41d29511a2e33786d8869711141fd41bd869606f2334c6970cd1170e2e184888c331864244458f81de163a2aec55d0d151b2633c86c88fe311949c644238d66108a3f4c6af10710176287805c88b719c422d448f8b8a123a19dc5fd06750ace33d82b284f3007413c47db857e46823e5c7cb15311f5e4ed890903ca28ba3e5c42d1f211f267a58f5107423d6229dc53b098e12ec50447c78f8e133c26589388f8f24f426b8b2c8f8b19b427447c389ae12fc4c241d5a222148c3a481d522c91e5633a82cd0f2911ae22583d5018a464c23546d98cea1b64a3647bd86ca0d8c4b141db8d2a076a3d8c4510b7d0dfe33b834d08f60dfa3d7c2bb1f0d1eb661b8db31475076e25781da8f47158c9a747a188fe0e7a3cfcc2f0a12284a3cdc79b0a1a13fc4d8479b9502140c4d647978cea1e569c687808f23276c2848b6e8ddb118c29086ed28d91e364ed850316cd1e2e3f6875b0fd61b541538ebf02d11e0616082fd026210fa3bfc4d109ae1d4a29fcf910a7e49823bdcb5f096a2d4a24fc49f16911dce29091cd28651dbe3b78a290a02280a3b7c5030a1e2fda380d2f90e02143c600456f8cf21f746f287a90cb61a0c342856f15251db69ca93968ed71a54229436b823a11941d7435180620d441b547678a062a823b2c14928d2119c23f4763805e0f52367c9b9148a278447189ca8d9b1b3c28786cc8ebf1a5419a47158ebe1c54541475f898e12ec53f47459556131c545438793fa0e1c287850317c1142e28585050a1a28c2285cc2d0a12284221bc4371426142c50144378a1a143c5f3438793fa10dc1c3473b8e7628542848c308e7714142868a348e5f44448b990588e5730dc25a8c568e4314cc86047198d0a1a045574715896a2a42384cdf31b2e333c73c446f8e1211ba205d2a908151bfe34086fe88df11bc5074713954e131c54344d99b361362387c675298112b60ec81d50959141e28385090a1e29e2363c6c7150614244d647098a1a142c50047078bfe182455847058c1217fc5bb44a983c612a22dec5bd06d5141e4d5850713651c0697c8a3284cf53c41338c2a822f0ae408b46ff8d061a1454a46fd8a02141c63346918cd61a4237dc467075d028e15c80a28def17fc3058b928ddf140c63846e98dd228142808a2a8dd3143c2818bf88db3148436c86c28db7143c2818a768d9f28942808a008d9b140c5f946cb8572024a363c50d257d1a7e30b869909ca01ba348c6710a421b6c175468b86e215fa333c3312a211996a2590eb0c5a0f4a323c101024d18e62ac923b068e4c1230dc699057a186c360461d8d661abc565461b85360c2230bc32f0c5231ea303c60b168917b62ff89a28bd751fc0c145e986160b1c1d745a58b3a152a2c6c5030a1e2fd22c5caed09762bc2035c06b16b612d45a64549a65e131c99b453ba52a2832296d05b22fa161228fc3af0aba0caa207c58506e2103a0bec17f0ed205f228bc44908820322273c0b5018a07da272c6990662163226cc98f098e25d2255c5fd077206249b644758062007c112446f8a1e2f92235ccc7083a112a10bc2170be5112e23188e483b70e4c33b41438286076a21bc501141510d623186768817306c615440182e611ca1f8c46f08e20f5489c84f687cb007c20543bf8986135c56a42fd824a0bf212bc3f304ae0fda1dbc5b309590da67ff854e86833e9c17140ff81fe067219ec5230dc90c7e30583be85fb047401942c7858e509a179c43b04010b8e2d293e6853b185413acedb2975099ea78850d145d07ee23584aa83e7199c32389ea83d3099c19b41ad94c6133c48a419f89ca279a0ccc29d22a5024e12880a280e7078c04a8072810f449c400400f8126404c17e80930d1a021c0078a5b033e118c24882e30dde101c0a581f328ae066459b8a5726ca08ac10f8e488333003c04380930d1a067c24886ef03e60bf40cc8a5b05c6101c0d6867b03d206bc13a860904222f141418bc683e71a3431285c709b2214a0f4c08701261a340cc800f033e0b8c0f484630e1e4b8427c41e9845a188409d833301660a3c9ea864e835b052c5608ad9149624b456a821f054607940958e3903e639320cfc09314b6066417e8087033e07a417981ad04ea2cc40fd8a5683d3024c043800f0bc607a20d6c19f14b619ec17982750c1206b4108c2a31a3d06b65e28bb7035a29a20cfc67b04222b0456c8a4b15ae182410f82a309fa1adc7d8872b06463e0439f8adc8333024c80982fd0126021c0079001063e) (ReplayFast.packedGroup 6 0x3072094c123090a03ec34286a30fda1d6c3f1873916160aec57482b9064a04a419c413383aa025c34286790d461f9c0998b810c3a104a099c1ad020a07cc04b81e902661dea12aca29007a29120f4c105012e06b40f4870103e609363cf85050a1a28ca0f4c097020a1a140d682550d461f943f687430eb6093415d835d03d22c521aec6850d461fb43ad860501ba064e34286a30fda1d6c3f287431392064c34286a30fd61ca452293590b8628fa12ac10504aa025c0d6887916e20d742638b5286bb048c2524255812e1a140ea86a30fca1fb43a1875b049a0aec57481e9864a07a47c7424d8d0a1a8c3f6875b0d66272406e8b1483ab1a145a1881a820b025c34281ad0cf2041435187e50fda1d0c3ad81d51472095458d83251f1e07a412642558a1a140c61a80fb18dd075604b838b0d0a041435187ed0eb61f943a187a7035a182412a835d086e075427f850d14522724290832506720cdc0ee82a7256e1b3a1c5c685020a1a8c3f6875b012e0e2c51c80dd19010e2e34286a30fda1d6c304825507160c94993438b9392142458a42558d0a1a8c3f2821f1081075634286a30fda1d6c4244105812e1c1434281ad020a2d4c4ef850d103504167dd8b5f097e2ce204bc685020a075435187eb0daa0e2c04b8f91084e44aa04bc10503aa0954237809700d20e2c1df86850d461f94357882710760cf21dfc6850d460efc45f833c8717041404b846f00d20e2c0ea446f820a06b40ea82551f76324434286a3077e1a1435187e50d5e4e3c3d643bf8d2e1e2a1c5c6850d461f943a186af08dd09560ea8097020a1abc34281ad02663eec2a686850d461f943a188e31385075608286af035a3eec2ff81d50d5e1a146f282550a1a20a419e425590e20cf20eac6850b29069e286838a82674644222851d22ee07bc12a83c2812f04140998097026604140cfc69729fe4ea488885232192075484b84ac82af143c28089d68267041435781ad1f761522082c6af0d0a06b435081330d461f940ab81a7077e07cc08284cb104e067a082c6af099e04149de85030bd5041623b810508f911de34286a30fd61b543f2874303821d7c40243bf8d0a1a8c3f286af077e12d423b8827143911de35785fb1f4211dc6f243bf82661a140d68157077e1a8c3f287430bba003a1dfc1a70d5e1a1409191a9090a0d6c7d083bf05760d7c64843bfa3520efa0d3c6850d461f943a186af034e07cc237c5ff11c6270c15d41f3824646620d3c6f70d0a048c24292e3034d055e2ff8133035a11bc0f986850d461f943a186af0576055c26585dd897e238c57641f3824646a423f846508ce17fc34286a30fce1f943578679057607cc25f883329f2140c5f645498a9227fc15d446f8d0a1a8c3f286af035a301c2ee86ef0c7e4e3c23746ef8f4e1abc6d986ee8bbb1abc09193c50bb91bde9c7840a8ddf12d44fd94e7143918fe99b8de48bd717fc15d42e98ab21daa094c2e903ba04a41fe45dd81f61b346038de48b2708842c6c2230045133e3508a09097e067a23ecc1f097e2e9220dcd471a9e177469a43bf801e12fc50e8503188907b63778a3a834f069c62784d11759069e25f800e82671a141df847d03da04cc35786a30fca1fac3db85ff034e133c6d985ff0d5e2d546f282a50a06106c31f8b4a899f17fc35789d313c20a945448695084e1dcc6f2838b89fe275a0d3c38b0bfe1abc6d984ce826706b407d81230bfe12141ba86790d461f943f38839034e04cca7c8b3e899f2d549b98b50834f27440d389d683db493c23e83bf035a03ec09185ff08fe5054242845708ce0dd441a83af253a1abc34286790d4637943f287eb10721edc15c84cf1a561632053c48503da029c2f544cf939e164c4ee447da71e2d7423e84b5169d127e9d6849e88fb06b4091848501f61a141ad86af1f421e3423e41ed88fe060c0bf846703da05321dfc6af0d0a0efc267870d0a9b17fc6f244cf835a048c26785ff0d5e1eba267d2e7234a2d02252c3750ffa1fc437d8482877f1a141df870d0d5e11f21dfc685035a048c35783bf08fb1c146f243bfa5ce469c1ad8fa10f210e2e4f0937313b90dae2ae83af081d06b60d6836b124a135c537436b835a4f0c1c581ad06d616a44c984d112b90e2e0d6836b0f8625721b5c1ad099e13541b5838b16a6284c61781df22f20c8c888438b86d6135426b81ad0b522f1a1b5c4c3035a2d7c4268afe835b06b41b5838b1232132c48a438b86d606b4357838b077e01a448b85fd11ee143c23e8de4877f0dac0d6891b097e24521c5c36b035a24841df88f7071611f634089230b521dfc48a43bf86d606b4490891b0d0623dc1c5c5fb0d5e3e846f2835b0a0620020d6c36b09ae06b426a84d706d60e2c2d48a688717135c2618a6486d71abc342836b077e0e2c35187e50e8617fc4718de508fa143447c447d8e86238c49743bf86d6135c267838b109a2b4a1c5c7c706d71a14357867907160efc35187e50fce0dac03485ff05761294433436b8d0a1a8c3f2867910a653e442c90e50ffa530c1ba836b09090efe1c58685077e1a8c3f287a70e861534230847d06b6488c3ff454d87161a14429854d0ded219e43394f90a06259a433c905034e23fa37bd27d13050efe1c5938f12890e2e34286af09ae1354433886b109a2b641df912100d21bdc1c581f31bc9)) (q (ReplayFast.packedGroup 6 0x6dc197916107811fc63458289066a0b743b3c66d227651b238ac767137113ae5408a4d135a062427544c78cfe27fc3e04391807a0e4417686d30e2a18243ff84c70c0a30da38ac71314463792369c6b10d660d148338b0887231bfc03587151f2a0e4425a458b8e8600f433c858b0f821f1c96986d30fe20b9638f82e51f1d1b4e3028b1c8b17270c38686c70da61cea25ac58b096a131c57e43458d661ac43778ac5138a0d1458247138d021a1438947ff8c0a320a3fdcde50d02135c26894e28327064c5a044bb8d621acc57d84bb160907a631094490c965024018820e83271ba40f4839103251fc63028ab2836718840d946d38d0a0e4619286d2802b148400a839110451f8e58b87cb898e2bda3e3c6050c122de20f2c1e503be28da172c24f030a0b923a6c74d0f5e079451b47c3867e10d23d7c94d0e9a278a3d6c67d268d15362ad82190a991e7e61d850d14851e6e2c48b828f234af40724163987e2be454688e316ad056e0ad816302b233ea0adcd1502b638fa2f3cc951c022dea210c911134e179c4a644158ce219b427485c10842167420a854a8e371c6c4d345fd88a21dfa2dec5fd0b7a33b23c6d1ff20c6192a2b3c49305b90bd64a882f512b106863ef81a10acd1dfe0f381f10a9d06560ca84f4892b43b424a837c86e70dec1b9477b9a42152a3bcc251163d12561c1866b037d0fe61fd83f901a203ac24a4777829a05e22dbc5b715d51dbe8938fdd26c516de5a38a7d11c6304a2b3c7771931158e61f825115f10d662b183590b6d0f262b381bf837e0f22388c0eb086d0eb61d68f6b074e3d921d6c3ad07463dda1b1cc33188210bc5f5436183121c421aec36306c230e20d6c35d1852140c50b41a7834e06b23b5c189142d1c1633587048ebf17d414bc2970bdd0d861b0836518150d8e1b1836517d517767bf85dc8e9b07840ef8b748e372afc0958c628e13281c5758a7d17f60d3c5a347078cf64a1a10bc399209e46c406382168e0b4f642f743678aea46f41b38c0c8e03264c25d89848dfb1d346364339867230e237dc6b10d662c3a30ec61d0c3d1bde35886b3160d1bbe35886b316191b6e43288c311ce12c446b46cf98822afc5248c7f0e9a2ca227fccfd0a1a13fc48243c9879217d2341c9a118761324644467f8c0a18243058c088cbb31044d384c9191918fe3028609192918de26184d517dd187e30286091335187630286091906132461b408381063bd202fc05f199117f66f7871a83f715848ce81fb00650f8e1f18e211c3d17de2fb83b1075a357a2fbcd5707663daa060c3f3236203022f5c02f070517765ef8b97085e2f2a2decd1b1a051636110857d0b19165630f81b08abf157c2c1424392be253c217895680bf017c1218708885710ac4ca842d12d115bea3a82b12895104e02c838085bf104c16f442b885610cc4b54413a62e104a1acc66d06b1153603d845f21d51526a09944b0ba11476265808f19a20cfc1b5940a8a0f334426544e39fae167c8c64297852e096a267c5bf001d132e2f885f301220cfa20dc0570c8d091644f888110b620ac41688908107020c122841a81073c4c0418f34895b12b469783a71a5912b61d583b31e1d129660e8c61187e12cc5ee447d8c0a268a23bca47187e2c9c3a68c7c88df0e5c28a443799b64952123c3b10756453c1238ef0883f19c433685bc85f3138c17c92771a91104e20984d309722622209c997098231521ead1bf23fe4ac21dfd2a10717507c361435d8a1a13fc5164339947a2c7c55a874d18e50be693283a11a850bae4468815097e203a15dc0511c51039637e8bf509fa2ffa028c375282a497c0288099016a03941ed8ff080bb4644222805d03ce3e2212ac4e50d3237e430b806e83d307a42878501138907a657285031381055e0ab8b3f0a0627420eac4e50d32148417583c1083e0f54187802f032d06de34c82ea835b274c2818b4a812f1394149854108620be4064405d888a0f0c8bb403d80ba00f4428803d00ba2aa42688a6e80bb01740d5803d012e200c25a84cb14c9025e04b86af007a06b433c81f301f63eec2ff8193036e1f043e68de50d061bfca468a750b861f2a0dbca59097e295a0c9c6db135614044d8409780ba06ac0d6803d012e064c0db8a850a1a26d20dbc1ad007a017404b81930f360cd433f8fa1001e0d94401419381f63eec2fb84bf151e140c4d741338df20264223854e82530a6c360409780ba06ac04b803d017e2a4c25a8a84812f06b4091848506b63eec357803d0e0e15ba02ec05d007a06b409486c680bb017401e81ad0d42025c0f99320812f00f404b803d035a04a67dd8f8680bb00f4283805d007a1a84990405d807a1abc0d681230bfe379432e91a91f0e467c1ad805d14c2134453c405d8d5e19e409489b3153a0ee402e41298d5e19e42fe87f90ef213443fd8a66820b06dc16e4097817e2a94542403d835a1a1404b810503d200f409481f302661a8c3f587ed0daa1d6c0c981d509fe143412a41d595ea212c61e41938d0a1a8c3f6875b03e618dc424850d032504ce0d68105025207cc01e809716a614344ef4129807a025c0d6843701f61dba01ec1ad012e04140f4803d03e606ac60e403d826607a404b81290d0a304433c86a30fce1f7435987ed0eb61fac36a8b25007a2c2a094c1ad012e07a40998129033e) (q (ReplayFast.packedGroup 6 0xae48a04129825221f20d1c1a316f507fe37d80350d6e07fc3fc44eb8df61f7c35b87ab0e9613aa254c0250b0511e64e6850d15f10b96364863f0fbe1eac1728b7b16fe47dc5c242e58d9218fc3ef87ab08f21adc3a582e5095246f464d44a9a3ee290c55c8c89064a0a9c25442e5956a0b94437447996462c7c8fb8b2883ff1e643a585f70f0e11e40ff884d0a611e1e50b8a21096228da0ffc4790a6207fc0c4871f155914c662684b118d911e66108c2920da30ca159c6fb1936318c5948c41192a2afc1968459056503de17881ad0df6003c404847901ee0d9457c8a8d0fa630a2275c32d09d64e7c5bd432d94922ca42088abf065a31fa275c2f109d646f451e433996f6068c19c4009801e20240d686c90df61f7c35b87ab0e960024275c2f1237a11e658f8ab50fa631ca0b1c0ff022206b41ad93af0ed613ac37d87dd0d6e1e1c3a58163259e11e2275c35b0a624ebc07f876b022213aca0e476b8cfa2be461d8c2118522e9c1c4876b195513ae0d686fb0fba1fe435b93470f0e1e643a5860d231a512c1da824f1df24e6c23c923d09d514c66318c4109662f7a0a1c0c90a620cc40a14827963e28f46478c7318b206241c48e988d0710c41e1465d8d9218fc37d81ad0cba1f24341937f0fb91f26435899c874b3d447a583a50f911ce6339843f06f2160a0c5c85b031604ea0e5d0592222148c314833303964ada251c87f1c021fcc4138739094520c626f856906dd204e31f8813129a134c5ba481390ae21fc41988448f374b7c3cd41c7866a1484144866d0e8e071c27a4789a87a18d21aecb1716e60c9455541a18cf606821aac35d06a91e161ae804302ae1b2c43b92cf08f21e243c287ab20aa16dc40982f08e171c2c2c1808d091510ae336866b0b062394999845e8127024c591413b8c4210ac09d45f796062c642588af88b97317461d84b1191105c6007835d02e10bc65918a4318f21f4c55c423f85720bc2074c6fb18162dec58f8c95147a2ad463981a301d220c20d1cb1f064a2ad20b8c5cb1bb6202474a81a31d9a05c411f85f6910b324c64a8c8f0ef2016a2d7cc071816324c58f8a3d18e61de40c483b90b5d21be5bd8c93163e21bc55a47798ef2324a3b1c763096631844428a9a907f20fc55a488591c62c0a365cc0b19262c7c51e8ab518e61b2c62c40939486317463c8093181d20fe64988e3163d1eb65ec8ba717ba183c3d6435389ce0d4a416c6b10d662b12405cb6316ea12c45ab4809944212cc50b436198162c7c51e8ab5190a31cc04a836088d742ac2fa444b88d623bc225407383ea01ca182c699060a5454361442d91e620fc43488b1105a238200bc42d002d0e066f887f2820b032c2f881050c5a342a066c809100e03344054297852e0e02441c5f7001d2206440867b0799220642b87c103ca4bfa43fd07d0936104243ec0811a3a20fc43480cd10a921e66cf8dfb000121de37d8a8d1852308461d8c3915f21d8c9cd82b385721d2c1594763951a30fc4718af88ae715cc796855319310d4e7e791cc847f418c21b4129847e0d4c09443f183ea278c52f83f1168d01ce039894c87e32d8c3d7809525e10c0602282890a4216741f8830f09e61d8c89c41e9860206cc0f4866b288d14ae4dd8a21139a14ac51b471d980a2bac53e852b17e1055e4f18a5f168e2d8c567815716da1b2c5c144a383be128a2c4ca471486162451e4073a5b225b44888073132d128e4dd8a2109462732374cc9d182a2afc6318a490dd231fc3658b28879b2dec3eb87d8870319b4335871d090617d41c083cd1a150a5e336866b0e3a120ca4090d908be0a5a438c66d28d921ae61c84c91909219e33d93090d6e1f7c3a587ab0b6e46cc40985551931219635986af164d1e6e5c28b7b0f362dfa1c5d10f0715216e3788fd50d811f666398a3d163e1f6455a4857932e24444138730857b0ccc15e41cf84a2073a397c937134e24a44a688571349178639791110a46031486441c9a83e052c0e485e083a7066c0e381d30bc121360ff8b7490932c641928aac906720cc700483b9652269c5c28abf18c614ac646483984b63fd431786c0906720cc24d48359fea3bac360481194922ca44d38811170920ce0f2882690232afc1a78c7e8d9f1044367471d803e19ac40888330e3a17c40c786c49067007c00e862f0c5a096c1e985f48717417c3614237846e0e2a415c19b03a2074c361418f9fea0a541998031031d209e49b83251251208e30586051829206e1e6862d0bdd10ae87e86be82a737a47038d1102a638ea121c42b04850be622882f890330dcc98c4025869a009240ac6750cde032c1a4868b07a6526c062822c90231ae4a2d85ee901f0b141af43f39bf2111434c861709ca53fc87683f3019223bc0f78805a8660f6a1c1c437001d0cfe0158383285906fe19f81bf0065083e310820f0366193c3359409288d110631084450882200ca23866b0276206435f48039fde3fd406187058a6a42a2107c1b3041e1c12072cb0b0f4a1eac3dc87df29de039497b82030dd104de15f8119026e0b723c5c4e50a461d1a30ec6991446035430e878b255d200634c83350de6022209bc137058e00140bf436f867e00cc477875e80430dbc47780208f1719e43c547c3915e1f0a3f1c6b30fc51e2e3f387dd0d621acc377878b15890f0640884e50a42) (ReplayFast.packedGroup 6 0x2b8a10bc2a302f609447408aad14e629f454d8663154505ee1398abc821f18842b3855b00f6512c8c68fb5277e193c7ff825b205a451c016814d02f503de06980f7021e0d7a0d1c273164d043e22286210ab6043a07bc05101a6068c07b842d042e08fe0d6823e85330a5c6a88092852f2f8c1ec823b0125045e37d8a2d140e28844e68a431376291c9cd83b90d0e045a049c2a304f2038c14b82b904e6238c3c18092852f29cc2598a9a84e731f41f48c9881c72c8c52a8b0f15d62c9c11583b9012a3bf40718dc4847f055c984823f054607fa11fc1570df64c2415182790cfa4b3c3ef86b71f621cd43a587ad05e216dc32b85570ec602547d48ae3062a09c210bc47f0cda19c409a839305aa035c0c5806f043218a414c86c0834700f4310855b01ee1114087d3bf0c9e3ffc8c840f78c424634a25855b031e42a4a4d86e681a7043c06986fb0c7e03dc9758441034a068c00741a58df62db45bd8a5f16fe2d8c5678b8508ba19ec0d241a38346326c36f843d1929068e31f8433034619ec43f91ad03c61d720d1c1a326ed07b637d81ed16f6278c5a3867b043e0c7c1528b8483db4bac31f86fb06c219ec35b887f0dae1d2c0f182f1139a52b44dd40f781a61bec08785cd00a205dc36482b3035a179c0f681ad0d9203da0f6ca5f16fe2d8c567849f034b087c11f40f78c7e1bec35b874b01ed05de23f866d08ca121406b822d084a44641fe81771e06133a069c10f04e61bfc3698297007a064c1e486a30fd61edc3f287430b9a0abc007821701a60d146f294ef0e2a07b4192871f22f2069450f84a114810d1626887fe852f1f1c9738de481a71bfc35187ed0eb61fac36a86051bca53bc425853f054e034c79e41938cfe064c6f242738dfe014401e810f0b9a09cc14b81a7834e1bbc6138de50c121caa0d3c6790d461f941a2882d034e1f1c3e043458d461fb43ad87eb0daa49847c881dd084e153a14bc3c908fe19b424280d7001e085c116842507fa05dc78185be84e700f4087867f035204e637f83870d4637943f286b10cc21acc37b87a715de04e457241a988fe0a5c3388357090a17d486c8838815f02bc63f86cf26263232057c1a90c0a02ba0d4ca23055218140d481ff942e27344dd867d26f106a630286fb144609e433e81ff0fbe126c0d4827282df288c10d803d0dfe156c23583b50d461f943f687930eb605bc1a28de50c0a2d845b98f8d16d505be37f86a30fda1d6c3f587290c7605bc06e881b86ba4c9a31dc6ff14461a8c3f6875b068a18ea3e9c44d0bba0aa47a040af8df62db45ab89e316c62b3c5ba849f0cfa02ba087c2d5021d1eb63e98b26881f08ac04a8dc084f330a45468c3b07d22be20b7c9b926b22902087c051055e206c3d685d324a6160413c86710cd620d411d882b02de043c01d840e82df05bc69447ad8fee00f440d85630cfa06b497d8b0b02ae1ba435b874b0ec64bec3d6481b88fe201e338838e8a0f05cc2834723a27221c2028c72300a2071c8d4808890074e248d347a5879645aa3c8c57d27a51c8e0468019011602b405b808103e201e41898ce11156201a38dcaa318f22c3c63e822b04a23bda08bc557022d1b165948c7f14921c6c0c48e368ccb025460746578cbe024c3438689153518de0c48e308a3b147494687a50f7218dc49889691b02262a31bc63709862bf46c08c428a3b31442618992822b315458c8c6d191628dc08a8c0480170a9400544418df63154636845d0881132e96c879117f911065568c891632321434482b91cf5014602882de83a718842b3817308ea074c2658441003a174428e44cb8c9e414c8fe83fb00b2132a2b3c6210442156ca2588871036200a155c66528b63bec32b86c483a706cc107866b05550726a0a847480a3014418982dd08ea50541cf405180a20e7a08dc03d0ac64bec33e884e80a3159c18982dd00a2046c189800f0ba2416c1cd8d4d0e464e2493d411b86260b7411082230235014618982dd1aa20abc02885cd20b64f4a028c22104460ebc02883930392074c08745678ace0e7a443c20f110b1104a2393bf1fdd204e2e991068b1b513c3bf456786260b742c686710cd6156c2b4848302e6159a2c6c31305ba204c2c6822510fb0164242458d86260b7411183af00460e4c2c683750cee07a40e481d32845204e18982dd1aa200741048221288e1734157807d27a51de61dc8eba83ab07540074603a22237ac0e8874883ab1bec97583cd0cf6204a0cac195045906de51e8c950ef232145bd8b1f156a078c30140979b5606dc04b862b03a91f4e4288a470fa631f2435cb030966003a427d3c710ca06b425193c8869f2c9c42889a5148e0d3c63e47098e1225b2371c2930d2a1b8a2f3c1a30bcd1c765a3871d12d9213634a935304fe16e241fc463235222bc97682fc8dc7148418786e304611ffe30487fe906f18149a3480983c6272a0a8c909133205444c143f788620fda2fdd00f0bf643a23fccc3f0a1a291a2b1caf9151a2d5c6208563106d1e665948411191a4fa464e479796f620fc42788848a0727342818b0e8ccf1a64333472387b62182313c6c9006a21bc42185b50df6003c1b281a082530b0409487968b6b210c3648865006a2be45468b570ac60e021edc72307b64adc06386270b6914c637d86c916f62c7c6478c39156a20fc64992cf0d12))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7a08dc279142d0176004819505b61ff41408161038e017408d41618ab601ec8b3875f07da174c2a781e70efe18848988160832b064c004811128b201140ca830101c700f4384815725360d3c15181a91c2e503c0d3825101c627320d3cdc7034e3c720d4cf2f1b9a069e1dc80ae832b516408883e7031f0abc01e886526121c240ab86e90552373465980af0a02128a022c0090ab60654022836b288e063c854949b05b601ea0cac00905b61fda0c9c2d7001105f610f876c82df0c7c0b7414d9646273457584bd159d041e6428a3d03c62dea02dc21f00b615ca057ca2d012a2fea051c6cd0d95016e7138cee80a30a94307863d0f9a1f3c3dd87b504064dcc52a400b8daa002c31e82510c1e2c8a005c7350f7e09c402d86648013014405182dd0012002c05786c9020e053401e817990ca16d401a886f081a00f442183d882df00f4313414d82e618840e982b50a0e14bc025814d02f216ec7818fff0c9d041e364821b0b9a018c1c8863f006a13ac66082e480c717343648d51043619fc95589ff020e202c2fb86b30fbe1eac0318c4106ce3252083c9ff0cfe1bfc6608de4815f05cc05781070ba20d8423191a7290a0fb4328906f205a3f147ff8776820f200c18a40af8b9a0abc0b98d5127a640fc058814d02f9024e37f84bb0325005682690ad0305002e00490770016028c16e82230442002402881f3002a46a401e842d042e008a00ac4df0ab6511c011825b0afa188a005c00901460b7410d8051002a07cc04980af0f4a002c5948abf18820ae433e87988017041c5bf8acf00162e0a083d2fb006a0abc15481ff014f32cc0ae4093807a1e940b74063904627fc15481ff055e041a017c2a91969005600a80a305ba01442e9802f0da205f4277836328be0db2017d1a9002b028c16e8009055e174c00a803d02ae1f4c3744015a2d61b44a0a82aa8013028c16e8051002a05cc004802f088a018c3b987232865018e178835e805f014405182dd002a002423a8173005e148402292ad22de5212017c05101460b7400a80091aa20bc401e929b02ae210c05386c9035a024c08b400988ea354415785cd005e00248d493d3209a4b2481f844707f5002610d80a700121bfc0d340098c7e0022017c3e725561734157802f2806375a017c67f043606a409c8008802b028c16e80510442088c00a8195088a37e411f802f041e14840f59433078a018c27a420f841e0f6a017c445005e0d241a5904d215a1dea11fd4b70afa21820cac1951b5614840f5804509ea13cc8e092ad005e44e40cb8179016240fa0cac0a71aa2065401e93092536055c0d68093142e19f408b406383de42bc03183fb0afa41ba107c55b1109065605382210c42156c107944b005e3bec0ca90a90166030c9df903f029a15140bc401581460b746a88051055e005411f85d30aba4f4c8268769207e02b405980b1016a111c40283f6847f0054053823f1b5614840f5869106da13ca11fc03d047d0056053855b22d600548b582af1aa2174c88393d31f6a1da42a74015802a0db21ecc3d904e5103652f8b7f16c62b3c15c86890aa64b0471343d985460f640f18d1f087a2c8a1e7c5b506aa1b2401e886f10160f3c1eccb19083a322a1e7c1e3096210f462e436b8c42440c2f7866b03150d8e27784f909ee14bca4440d396c612c45ba40a380a2028c06991a920ed070e310855b289646340ca83cf03850d564f18273854609ca187c2a31d01070e059844f277d06567f78be304b506360c685cd055e070c8d48035032a2dec5ab8a5f16fe2d8c5678b8508b20ae434486b30fc106563648035032a179c10f82e4838706348d486ff0d461f942e6806b055e162c0cac2a31971063633f818d25b246a436485f70d661f742f387a91c4e172a0c6c5cd0dfe1a8c3f28679055e46a426387e3054a32e20aec03d10ca4bec43f86df03c621248f7410782ba208c154810703c6424c1b1842f09622fc2083caad1912103c60240d389ba053c29b85212352034c022803d032a110c222830f23820634831837d06aa17447b28e231ede39a420681c3020d063622286910a420b542c085830c8642e40c641958a42151a069d1a901a60f9c00a800f02d700f42b1941b007a1e5c2b1816b0f3e11e414187f882d700f43cb836510ca4bec0d040d38a4236ac1f385d305aa0dac2c084710cd60652051c0d3014605ac1b0c31f007a003c2e894c70f1a0f6452f8b7f06c22d8a1ecc843054609cc08783d9083a347c0f1867b0fb11076644828319090f665918a5516060d861c48408863f1744078c6212892192ca02902d01e243cc3824315862a00f4585884302ae4bac1b0867b022a0a8c35b82730eb6037218ac621036619aca2385ef031e42a420e945b0a6a00c4061825a82d7028c06982f106be034c05182f1007a210c0ab83150d9214c408b810f0aaa087c151804102d62baa18ac051014617440bb42f18c4203dc2e892b281ef17440f440a380a203dc05181f320ed09ce4e689bb1bfa291a0bdcaad07d23222087c17b164d028e07b805101a6043c01e92eb2612055c94d82a304e60b545f1823b03fe09e4071867d02f6347c1288c6d155a31540518c0484e700f421682170b264a3a10bc03d02ae0d6c1398217145a28dc5038a2113ee198c5234217807a085a139cb0f15d62c0c5938b190cc6) (ReplayFast.packedGroup 6 0xa4c074885b022e1a2c6d585210ee61b8c118822d03a20a14a3684f707da0fbc09485d5083e000a094c67103d6160a08bc2af01d200f434a885b1056046c0d68563022e19f43069353064621941528e0101ad046e5948a49193a2e1463f825103120a8c7434117807a158c33e81ad25f6219415782a5268e035e4f18acf170604a45b640558012035c917873f03b20ccc063827f0c4a1a5402a812309d211fa02ac0d700121a54917873f03b20ccc14780c7016609fc68e84890c4a0c4c274807f0dd611d40b9820b00aa4e1c01941118aaa03ee10f870681af035c08b811b022203ec09c414d915e15641b9843482730abc18981f510761cbc152874d1d59044606b811702364bec43292eb022206dc33d87f320aa0cb400788650cf61f7c39487ab054a087c74893eb2359044697d8111055e21940f981570dd20aa4975812b889a177465b4111a5d60abc97d8865062607d441d82a519663ab441987ae81af002434a81170526046c088812b0246035c212847f090a08b433883fd03de04e42ea884c8273183431980c911ea23cc43d8ceb11d104ae376882b055e0c4c1df85d5107a1b12088c0090d2a0a4c2ac8111245a4d4c13f85c1072e0a1416894148223002434a86ed0526045c08d860d0c6604440f9812301ae121421283fd03de10b406441118236045c00486950dda0abc18983bf02221cbc09589bb14be077c13e412b82221cbc97d8865025604e43a78325050d044637488110222057209cc2a50c7a32cc431412b96062ca45678503025632a4251412984a20624743411b807a045e004869501c6062ca0940e3801218ac34a829d01c61752074c2910a4e18ac9a98333052a535a071d18d1fae06c206dc55703120cea005c85f09aa002a051d2991871024e08d8b5680c3018458c407383c61d02031c1e30f5d01865ba8c6d02f628da005c4c31435002600580090cea0184031803d00e6024c1e3942b0f021b240bc4093801219bc005806100c601cc049803d02de0d4c1688128812700f433a879b01260f1ca1587810181024e01e81b70cf6210c975821f09d501ce031806100121a2c1af800905861a2c0ce8063001600f416082610cea19bca2b82af0b9a069438d807310ee0acc0d68589054e21ac0c48e8e80e7002400585cd055e19d4337945700e603a433a847e80e7002c00482cd02ee0c4a031c0090cde002c13b85cd055e19d4a2b82c9059e383a030c00b001219bc0308063007a301c96c8093014612441e7803d058619d4a428eb9059a048c03940a381260184005831481270184031803d25b2219400581b710ce003a031c0610016002433a866f28ae09dc15785cd0126028c06d80631c1d036e2e682af0cde101c70740a3859a0632049c061001209dc005867f01264b640f6844080c3002c004868b00c200f4051815700ba0a8c10f804102990186004868b00160b04339866f0cea09dc41c82af0b9a018407181a5022e036c1a182b2822f0b4c082d4590005038e082800b001209dc34580e2820b0184005800904ee173415782c10d1619bc41c867528ae19cc06d80e985a6383a06dc483020a072420940618016002413b867f0b9a0abc160868b0cde20e42eb82c3033a19d4a2b82cd05960c4c0bb86c902720e1c0d286fb056603a41538fb109364d1c77491ad1dfe3c6474780db080a0874030872c8017002400582cf022d05768d282ba822f0b0c16086730cde19d42c0858306f20dc422f843f1fba174c04680b71bf213e412f400b80120b3c0058009022e41dc01e86730b060dcc457842c822f09dc3fb400b80160b3c004400b80120b0c345819d0ce619bc0b1803d00164c24216815729fe0e742c18373274a0a5c3b58116801700240b1868b02ba002a0b1c673102a01ea0aec15d007a10b41b981618ba616120aed4ed06e601ea087d293185d01166308c8b096230fa004c009008903de0d781c280a301445c140c1806a158c139867d02b9025611d856f014901ce0fa94690222516438e807307e214ac0f280951b5d0116022907680bb00f455e8b830346291a004c009008a048c16f404580120114144876706690116060800900ba048c0228111001e174407b8445256621842a386210d724dba07bc1e9007a1e12071c67f02710306004805d02460114007816b0012011402e812301c6003c2e6811f092a03dc8268f8b018103de004805d023e048c02280e307920e6c24a800f0b9a0fec2238fc3086d038e07f94590cfe0df409c817080bb002416d8045001201742e880e30e064acc4309405222e18848aa40e3808a00242e8819302220abc071803d034a0d0c40840e38012438402285d10326043c777947528ce17c202ec193008a0024088945900ba03dc071405d8012064c02282af0b9a043c0889459031e173400790e100ba51cc2df8fb50749043e338866b28ae383a02ec00f0b9a17d42f7862f23fe096c86c83a4808b064c004805d023e048c08c804505b61fc40878161088a37e42a3848b078612a488b86b90c9d0586087803d0012017416d81930fe2048c97d816324a5043e004804500ba0b6c08c811f29da459c0df856f0ba61534222862104b20da432740458012017408c8123023e0114005869105b61c2c215837e801700f402188652612055c08d867d022e043c00586e925360a62005c2a30016)) (q (ReplayFast.packedGroup 6 0x174c049c00f086e448c441406d90e634b41208d3a80c70abc0364045a6c20112030c10716f631641518eb280bb190c079848680ab046408f8032808751cc021405198b231cc64285131816316464a8c730caa3212021d50f0be500f6105856a802318bc31680c88013002434b80110a521b0c11681d1236d004602180110012067c028803d00aa48bc39f85c30a220c8c7dd800f00ba13142da405d946e30cc55686fd16310156028800900863eec008819f0d2e00f4049806125d62c2c02e8055012a4ca433e92eb0572018c12885ff25d60e049a087e8812b17fc33e8acf03c64aea031c60d1cfe1b0202ac03d06a9014600880090d2e04ec0eb80bf052a504a021c0090de600240088043275201448fa404380a200440048697017e00f40498043039607d40308055007a06b4189882b0316018a02ac313159e24dc4e6809503c6044c11d82811c11010e05f803d16160c4c00880090d2e20ac2f183d7013a07d4030805503164c24021409d817e002400885e307ae00f4189869720b24444291874928ce02c4060803d1056062c04e805d04a23c747448dc71e42138405740c195d62c8c52a8b0f164e08ac1dc8f04817f004400486970276075c310828f052a512c053c5d12891014600880090b52029c3798050814f006405680b70172020426f820500f200f4189833310f621a442a81751039014600880090d2e20ac2d48051245e1cfc244853306460c4c199829528262c2c01e92eb079a210c33d80a7008602fc64540a7959e27343988b1880e71a2411591bb1c4d014600484610d2e515c008882b0b520c4c0fa818b00e600f40288061012a018e1aa81f500c639f47558cad03120c6418d832918f902565678b2314aa27340f1881e80e71a5c09d81d70c420a3c2a4864c80ab2b3c57589cd161e2c9c0f1877880870d540fa80631cfa3aac656818906321cc45b64011801200440218055018200f443285fb082229245c28c950cf61cc40d58c8c80ab010c0048055157e2ca45248b85035601ca02ac009002201542ac8697007a18ac13a944b014e170202ac0430022002404a8b85007a01540604095808600440048095018200f443285fb193a10445948a49182a325433d85550e62323482c85a90c06183462084ab18fd025602180110012015401e8abf1652292404a8073991a01cc0c281891a0231fa04ac0430012004402a803d0d2e4164301882b055e1bc408d40558ab21a5c3158275231a02542e040438022002406f8043018221942fd805517062dec0d592df0221015606f80430012004406085fb10ca045c07180d70d9200d402a82b702222ad206bcfbb062607d42ea8cbf1d82079442b40c18ac218ac13a93b88087037c008800901ba219402189e3170617e40608157167a2d5c33e850d03562dd421982a52359030606080df01ba0a9409540c181be010c06e80090d2e180c415885b055e0a9406b404381be037400880090552010c09c80c102af15648ca91a305a622f209cc009222216a43018323035a4bec09c40438552037c06e8043055204ae15792d9286221940954043a862002488885a90646010c09cc8651f6219f42b140dd8022156400486970c5609d4a25918d01ba170206fc01100121a5c01e85610c5609d42e093b92896463406ec095014f029c14a87210665029e1ca862b1c0a158434b85ab092e49e425382230e7102561ca862b28b9014637992ea8023002400885e1007a014455f8b29170a1b7c64e82a3039d0146008803d25f602540288b7e812b002400885e1007a0abc15480c104e63eec379831325d6029a008c11701ba00442088c9b157e2ca45c286df0f1d004606e81170012181404a82ed25d6018437d82a501be2b3c4f18b6d031204e45ab867d002214e48d6413980120bb406e81171f76055c0ea40df822e0374004809505da0a94975860501be04e40ff40df822e0374004809505da0a9437d92eb0c0a3eec0ab8880812b037408b8605055e4b6406f8acf16fe2dd452f8b470d6608ac152842f235a19ec658809516f5037e08b80dd0552002430292d901be07fc379813980c2024c37d81e30cfa21fa06fc11701ba0024379815703da018206ec117001219e40b180dd05da1bbc06f816b0fba1c5409c92e681bf002406e82ed022e058c06f816f16fa1f1c5aa8a5d16d6278456692af03120ae43f287430f260c848af824f076a43aa0b7c74502731a1435187ed0eb6206c993906b064a202206fc009022e055c1a2800e81bb045c0b1867901be04e40b587570fba1acc58b8acd01ba272a0b5c6790fce4abc6438b21148208445be4139822e058c004867f02ae05ac09c860682d7182c53d41398d0a04e41ae83250f95058e00486f3022e0abc00486d30c0a058c51192e71f76055c18985d10685058e0b181570cf21f743f387130d45058e6f2865b01f61c620abc55b29da206440941398d461fb43ad93270c0d045e0d5800881d3174c9e940e3939a2c643928b29163e2b3c0f1849c81a7313463684b11851015615b8abc801b19cc1e8400980aa002406990770e7e48bc34a818b282600f468e848906461444290833901c6003c006821f0546010458184b315f1038e23b885081a7015400480e9022e038c2b180c101a504a627185d4822f1a5401e862b04ea00f42b0819881d30abc02a80090d2a) (q (ReplayFast.packedGroup 6 0x13600580090d3201dc044804d0436081c90a902126be02e4061861722224574294819b01aa033c32e40d5857e147c1958141210a1d42026c009011201dc00580db01aa022403b921f055e17340268281047202cc812800281ab002404480770016035406dc61704720a048cb82ef222247d206ac009011201dc34c80d50502038a06ac8070271022603b800b00121a6415f922b08c2084c07880de80ef018416d80770112018416b90e10ba23bba044c009001616a404486f316160184092811d057e48ac06a87fd091617640c3842d0ff60912044c009001603540308699057e0bdc26f86210d36416406d82810112288c0539409288e154406e87c90df603de30480fa81bb136410f80ce81b70afc915856905f9035603082db00c2174c15790e11a51033e26c81bb01a902be004878b001501de004805d00150186004800b006601763c591f4809b013400580090de600cc3c5861d0cba087c3e4404d801600cc1c7855b101a47d2019d19b001500c6098938a8017013416d800b073d0086312831d05fd002e00480770c2e013434c82bf023a049400587fd05ae00841dd83051db60cc41138031006648bc41f81288067002415f8699024a008416b8617015608e409d846308f600a4094925f0a2e447c826812a8063002415f8699004237e40198213086a511c1af400b809a002403b8699057e036c225800b07ca037411980ae8017013400482bf0d3201dc06d844b023a185c06e921f047200a4018901908f6157ca2c80f703ea044419882270252447c35f93632462017483f80eb0016018408a821f1d46033a02ec0930c8a0172088c2bf05ae0c1207bc6170d321394a7f90e10e8e0fd409540dd80120afc34c804d023a0b5c9f3400b82fa002a038c0710ced036e092811d0f8606ca03bc077073d02262ad841b00f501de16f8009055e01340928699057e0b1427287470a4a438403b808901b604cc142800f0baa177c21b885b037a435c00140db8012013403b82c5055e1a64a2c80db0806216c16d800281b71754044c009057e013403b83e5058a049408e91c7037a022406d813324bd036e02680090d32047415f807707ca0b148e381bd0112216c2ac82db087202be06d82fc80ef0134870800909ca04740a382c5015e173403b81bd08ca024a03bc077001102be0578157298502be004869909ca0afc026811d028e0b1409280af0cee156c06d848a815f19c40de84650112186c0b082d920420b8a044d4ed075e01ea03bc699057e0b5c055404d80121e8433880af00ee511c026880f05bd01de16f804d0f4219c40578009058a13943a3852500ee4a442a0951301121e840268009058a13943a38525015e19c403b92910a82544c06e8699055e0afc232848506ee45f400785d5050a16fc982809b1f4e044206ec15d0113022405ec027005611ca044c43107ee0ffc2a74077873e002434c84e5009a1d1c29282bf26c61e8433880bd058a20ac15780af090a055c1bb85d1001e01f42df809b1f6a15142fa85bd0c36108419782eb07ed013602680dd00ee045c07b8088826b1894917810d248d03de3d08009058a046c07b41178012013403b873f066248bc30b87a10d32118c094804d00ee0374242938901ef18943d080f7082901de1cf811705bd002e3b680770016142428e41178f42037433880090d320afc242811705aa01641a0411781820abc06e80af0223175400140dd85be0e7c026861905261e84232846701ba0ebc05685fc81bb1e8409a846700120b1402680af297619c415f843903b6036e175842c80ef1db428e84d526c21c02038c2190725013616f804d073d018e1d6800e809b018c242800909ca1d1c34c82bf009a185c3d08671017a037408b86bd0612436411c406380121a643d0867109ca02f403b87a1026a19c4026807d090a0d6c00484e50e8e144406086990c2e02bc05e8063058a115c06e80db199609944b0896d131226344d283b300e1036e3a380c105d60fd42a7864f03ba183413280db10a6143c42c40db8cf22c2c132885901b6182c95d404d80120b143d08163009a044408dc475080104460b180af01820442031c2c50ce20d5c2fa404d80121a643d0867109ca02f405782bf08ce1d1c36e85f50c36046c00484e50e8e1a643d08671017a0afc05786dd0bea186c35e848502c6465c07b804d00c5058e3d0815780121a6433884e5017a174c03b85808237408408d40db9276252447d89471282036c495407784420b5433882bf05c601dc11c413b835e0c7a09cc0090d3240649af80f6825711bc0074129820e14d415680bb0919046e16a93e6822f174432641118b9a0abc001410781624c5207bc009232e0bbc63d40f18b624d7a071d35f01bf4fc436040dda82244c41ef854e81830974687854e809b01347e6947e80a3014464940af815e002434c885a815f3b6c0048699057e027433880af04123fbc7fa80c309f502be004809d018202bc231880081af0a4427683bc815f002404e86711db61a6405780d701e2188495981b281af3b6c004809d0ce21a6441c80af0c2a007403e80628183002404e86711db61a642c080c1066a118c07b85d30c5604a475440c18ce216040048699057e20e401684a9232a06cc1ab83bd0ba502fe3d38e26815f002434c85d10c56066204ec699292a52743178c7a812b) (ReplayFast.packedGroup 6 0x2418580110fe20132008c00900160c2c15f866710ea048c06c80030c2e1a64183816502ce01bc12a854f011e024426f94112842190c002c0830949000e00580030022002407a813f04660c2c0028025025e0892012c009057e000c005801101ea0c2c09f803704661e8c43a80d900aa02b41028fc30301001600482bf0006002c00880f5027e00dc18591c7004a001422d820528c500de82c8523076d00962ac80f504660afc3d18fbb0d3221d406c858100aa16842c1905904d64492008c0110012002c18586990076009400280371f4e047c02c817f0706089c76c86c0804b004402284750012002c1858699058e000c01d8025005e0abc04b86db27a6150c2ed404580120afc005830b0cce1a641638197000600ec1818011004a471c2ac81eb0b72024435e84f680870114051403b8baa00de00486990016000c0088025005e025c15f91c70db607aa017c123080e05348d3402580220b6c01d8011004a0014001800900160afc01785b10b6618ac021811b004a000c00482bf00160044002802f0b621a64185803b0b6618ac0218137006d010e2338465008621f47d34043875e088c0f980428077004401280050012000c00585a105b600be1858c7b044e05fa012c02505b60042012c00900160c2c34c82c70022000c15f8025005e00dc23a84730076006486b403b80120afc001800b06161a64163802f0022009401b847508e60abc2ed93d2806f1564019857e805f0094004801100061a640178029003208942ac86390afd00be004800b06160afc00881c90006009434c82c7260a19c42b2849309050096008800300120afc012802f0052006405e91c7044900be2ea800300120afc005830b0d320c0c163802500220ebc8938ea920ee001e35e8006804b0024005830b057e00440018699004a00a400c80ad01763c2c112857d03e60a141228fc305f10096004800b0022072434c85e90ba900460018009001621d406c8119055e009401782331db6004401d82f280230024005830b057e000c06c88750246046400885d4805f00240058097061621d408c812301b21a6415f8303005e1b6c15f84af0402086421d402f9faa035c04e402580120afc005830b0006036443a8123023200443338699005e08cc11a804f006e01442578055004a0f7489383590c62032402ec38301d6018a028c0bb017a14d407886be806f002c00488750246013c511830b005e3b6c15f800301b2046400886c90d32166c2d08677252231ec35f845719222c2c19185110d6e1d6c01b85f70f0e108c069404f8012002c185802f1db60afc00180d910ea048c08c8011055e175401d800b0006002443a812306160afc06c8119002200bc2ea8293046a199c34c84af0192009400782850e220eb2017c009057e002c185800301b221d4091811900220abc2ea8e0e80231a648e385590952160c06b9125012e03e4135843905d1000e004800b0616004407a87db2832487c43a82af005e17340018049a09a1be4a31402f8ba60292008c009002200bc81082070a3500be017801100120afc005869910ea048c02682c5009e0f1c0248263012a41341fc404f8012002c00882af005e21d42e6921f0209013643a81230d32013411386c126be10a480c404d86160afc27880ab08524fc2017c01100121a64017902104424d7c360402f8012002c008887501b20464017838e809302e41178054805f084c24580b904710046004800b06160abc34c82bf060e00440b380e880230024008802f058a41da01bd32700d500be005800910ea00dc23a85cd00220c2c1578699058e11cc01790d6806f0044004800b06160afc43a8699058e08841118031006e0f0436d848b08a500de00482bf0d32002c18582c710ea088411180310ede004401985d310ea088c1108037091650b4021c0bb015a3f0c3d88244806715ec0124031a9da0dba008c00b001221d434c82bf002210d4203857b234d0046004800b06160abc43a80310b9a0044017c04b27a50046018800900160c2c15f88750d320c0c1978fef0436199c1638197044a435c106801119222c2c00a80330d7e1b640838535013207dc20b802e80670024005830b057e199c34c8303065e21d40188011002a2c2c648821b058e065c9b78635016a139c20c8099005f205c242835b005e4b640d08050805f324433c80e50aea22ac90d4015844a00a434c848527121b9400a86828023002c00488750062089401486990b9a0c2c15f81c9055e0c0c1978fef0436199c16381970a0e004402186bd001e3834242835b0fde00bc31f92eb0df63f6c413402f897e1344629886d189e1ffc0178fda80630024005830b057e21d40e48699058e17a4110822303e602b405d94ed0ede11442e982451f8616fa005c00900160134019803127520afc010859b245647d2018c00b0de6018407f8009055e0134019823500160a3405781f500620124027805d003203cc0a1405d80c200c4027800b00120afc02687a300663b6ca5d805724be02bc22640318012002c026803300c200c434c8647024e16b4a14403180120abc0198edb00c20134119800b057e1e8c91582fd0062166c01d4033815e002c026803323ea00c60048699057e211c23090d7024a00c2019c00900160174004800b009a0afc91585650f4600cc09282fd015a504403c82d70dd5)))) (q (q (ReplayFast.packedGroup 6 0x22616b8083062601cc00080850112464422291770b3a09ec89481cd0b7e193c1ff86a50c420cd41e14089810a0c4c1be80c10a2a10dc0dc8237066a01dc0d9882b0062013c0a8890111fe2414129890c810b46fc1ce90630b49020e000800e80f3006c2f54073800209bc189405780ae1a942bb864680db151c2a7877f237e1aea000c2d7000100160c8807502b233cc38b8cf680030004189868d046e0b54002406ba6ee23ea002d0cd0b9201ec0028067890a0e3202cc07f016602c415e4005855e0f543468335090a016458580b304f601fc01884ff0a9e109c00293b72766019c4ad895112be183c33e883680cf091c033897b0966261a033c2a9193e46b2000c313219a1a342bb857d00020b3402b837f02021ff4093400186261a3411b800080a301b47724031a76e379c98681df0369000686685c900d60004346857d066a20ac8be806307aa00c42a781dd04f6079c19990090c1a01449db8067095a09f403940598d1a016415e4031a19a15f42e4806b00021a3419a882b0aee45f403183d506e60dec1ba847f00e2153c42d81dd00621834028807900ce24e203cc4ad00e609f4489822b128d01ce493822b133d0146157805100ce295c5608b3126ca273c59b822b0c6d019e13e89f517ae29c457083e9177d014603a84ad00ce337c0aa94a0800343342e4857d0aee1a341c681f5055e45f41b9837b06ea10d404f882b0002090c028890711fa01be25c890280d743342be917d0b92018c346806b066a20ac04d806f00ee01cc02f92da80ef163c3724073855e0002037d0cd0b92018c035809b0d1a15f419a882b0aee45f41b9837b00e214f4157824f0b1e000402f88f711f60c3c47c400182a6379c2c8826d00020554662406ba19a15f42e4844d0ffa0e32031c4db28ce4022030c1e103be2cca02eccc900a20ea46664059818a149c02c405b86fa43b421880530786152a009c013089901663c492b080ab21e466683a100a3021474280851b4637fa027c87907463332021c55b00850136306855b24dd012e0fe93af0afd01169e784ed0b2d00ee0d783cb077a173a01cc56d0c3e003c154856d08663c8c320803b06ca1f343d3873329a615c47c18841008a154412784fd007225c2024c4d3098a24f2022c9790a0a264a021c3cb019500f61e5845520961d7c00e8f8a806319c401840218cf21d543ab80210f810026350800880771ef417a40378aa601ca019c2bf0e1d00c61ab85ee805f21cc0368d2480571884a25402588da1a5c9e692788043196472e40118d42000a005d47d0b1900162f685f908f9000e004800b0006001400880f504660afc3d185c32752178c09f830b1f7600840978fa6804318942e1887501b2008402a40118016002400280030bc604fc07a830b1f76185c15f86670d321f6ca0c921f246202ac109887508d2511c4788011004a112412b40258012002c1858003000a3eec07a85e302420c8c3ed94190c2e0afc3339231027e1a6405588750052487c109944708d20cf40088a23161600942d78c070d921f7c3d5805a804b288c9918c071616005615188b4802311a45f184490092042a002c0030022189400585c30012185c15f830b0cce1a640028475002a1244017800f25920e5c67482250032047c02580c9030603bc28a40158006002c008922f0012185c15f830b0cce1a6409480030022002c2e1800508ea002430b8fef28260afc185866702e61a6400a847321ae006403740158c2e0afc18586670029001600180110c4a002c2e180090d320afc43a80d9024604640028491012e0a1467482f3004302b4a08833f27fd0016004800b06161a6415f80030022008401280f90b86199c43a812301b21894917861702520a4c1f983d700de02b405e94111f8619dc2cd8004804b15842ca85a70269004601580090d3200440188025058a101c364821b006e00d402140318012002c0018025002200ac0b98699057e0c2c30b8033014e0b6c0258fff030500ae0048699057e000c012849126c6004430b800b0616199c01892310056174402e403780d6102c29d84b50546182410f8d1f0082043a018c00900160c2c34c82bf0006009443a849126c600441838167006100ce3108831056a17bc2768676804b0044001800900161a6415f802502e611d4019803708e60c7c01e40378016000c00880250066002434c82bf0616185c90a830306463fbc333812308fe19c4a238129090a1afc88f805926de089401480c9006e407c83f92f4806f12141ad8b0b0436060c0ee90af264a301c01b92d91fb616ba01bcb0b0cf200dc97387f31fb640145ae8b6f24362b248368b66806f19e4265907c806711d40b980090c2e0afc18586670d3209540d9803d08e6005634f812300320052012c0110012000c30b82bf00160c2c333869910ea01341838167004a04a488f9363006300ac2e883828057002434c82bf0016004443a812304c5009609180090c2e0afc18586670d3201bc2e882630056024a008c0250012004400590770442088c185812308fe0e4c0568205207e060a012c01105b6002415f800300220884111869900160c2c30b9215058e00c43b78667004a01bc1628255015a02f401986770af240fc21b8244804b0024005830b0022000c30b92150d3e02b4a08903f0f221212008c009001621d409190770016) (ReplayFast.packedGroup 6 0xb842598afc807f00fc0048b10807f2c4c52885c921662b640258afd0712531c204400995b2002458c821f200200fa002c045000a2c42022cac70b8a011458b82a9009a24c41578ad90a5a01d469f40058006001401c8fc700b60142002cac7162e0aa4300800526a25344300867b0cc215547d882a1162900ee58b8a5100762c4a02dc931158e294437a805b162608ac02f8b1115b201d46ef405f80d237d456c8ae7162e0aa40e2405b958e400458b82a924c21d6436a805b162217146728ae70c0a531456c405b958e2c5c93087590daa0aa433d86010c7a183486680a120122c14a7792c4808b4b7424783471bea0112026c68f10b9011602d928a807f294458980bf04561c9c3d987e504961284957807515fa2c641c28930805700f400140218c020ec41d98f22802b2d3400a802115062bc419280050d6600fc615867b00564b5200ac02b00422a0c57883250d66001400a8c32807f00845418af1064a1acc00282a3007a30c47008e81066e194c12782510eae30bc39e94bb27f60b9a01ec5c9219900ae3028c310bfe30bc3048c2b00420a8c5418af11d02093c015402195e200f445b88bb000a1acc01f8c310c0a0a9c0228c330cf2379401088b5106e46b43409261064e1014a1d94b0808b00fc61882a70c0a1acc002830d055e32cc70087c106461f3497e8c7a807f1acc001800523724ad46158c2d0aa603da01ec003007a2bc48dc92b518560a0c616403d95e222dc0028c31007e00f4619403f854e09442ff86af0cf21f443f986b71f3e379401091ad0c22184c82a87b90e6e196c32f92610bca09c4190803f07c100f661882a704a2175c157803c8087183c15480a8808325cc0f18900807b1a4c15f830d01f23c4a01dc2a5043e0c5a01ac2491c4d001601d8a2300061a3401a8267007a142c379855928ee171400286ac806b288c4ff8003043e00d439d82a500761b1c35a870d13864d44a6a8e810ae20bec1264035806a099c41784890a1600f601d86c70e1a270c151879c806b27fc51181af049a20bc01d8009006a1264285870d0506270a01dc9ff144600f4285870d1386000c186869300761cec91280410f9a1f543dd875b04064c9c12683230086156c02290a080771c344e180030d260c34354803d0a1627fc51191b904ce0a0c01d824c808327fc51181c102d20134126403d8e1a1a744ff8a230546270c1e38003256a0c3415786ad04ce087c7718041259209342b0803c80330064370405d80ba0eac1d38d1880bb3b441d98d168073048c01c847e80ab0154001405b8ab2171434793051c66031c14d8397240d0156570901314e22cec151879d008e2f5a029c00300260c34028c3110001011e727800e807319b435540379a4e0ecc1d38d24803b01844f640198fea07844228b72801b0034001900128ee161c0078013062200048cd81ab29c61314024897512f6087c01c40139f96000a006c003200251dc0188051006e1bcc00680131f950036346882b051a003c0a7804728fa01f403f917d07f6007400c801b003e02cc058800d01ce08541e9825b028a402451190f70c1a167c585805500a60f8c0aa828a80a72804502867b00a500de001814f006d014e41b89d080a3053c001919b006f00047e540138592053c00194770d1a00c4000800f233606ac14686f303ea002c040838b005a006c03c919d03f6166491c80130a2900c6866800280530c348cb400d816602c4199400b9bce002c0aa815f19e1002e6f3876119b1001e15282a312950016165868f03f201b420f8e33018e0a12000c2d50626000434786a705920c4c00080050562402413f922c800b0c4c00082d7000a001c8be8066800f1714800868f000e05240a58109003603442d1847f001e43b428a4007801e40041578050800b0b5c18980010b8a4004347806f0016003c00691a9090a11fc233819d05260a143e2812d0c1a18cc28c80290136001468e8006800b400415782310b1e001402f890f121223ec675890c80530abc2a781e707fe0242006c31305ae000480085c500de002c00782af0d1e00dc19a829310561b941428527025a017421380770062016c8f5863306461704006802900a6017c035890e80b70abc02d802880bb01741a6810307d501bea0f816c80db19dc1a8930480534edc151802880bb1454086854680a307d400281910ea612e449f4029848e01441d18d388003000405b80b90666009c0a4801900fa00a411d80ad011602340f882d7019a056c6f38cc9104220941928828806f02b405b81f101720ccc01381490032049c01880cc80030b54036800121c245f4242400180da0b5c242800123523ed401b831300e601741bb879508fe19b433893070c8617bc031885b00e101769ad80890d1a08b2000c03700da020c189807300020b5c24293af0b7e1a9402e837708fe0e4c037818b244101be70b82b10c9d017624293af2352520486c819d047612140fa84ad00de402c02e406fa8f2134c037403780da020c189807300021d940498445012a520486c823b05ae08a48d4819d0d4a1924687808500ee00140a8805f11ee242c4818389006d025616b848481270c4c039808501061dfc2a785bf0166038407686a5047a062c048cccb075621ca044c10727a901b60418089071a01fc075917d00d90226044838c811f40b432291d12011)) (q (ReplayFast.packedGroup 5 0x12003c0110012000c866800d0b9e404c03181f5000e45f43b8857d00ba09a40c840078012000c006901300c63f2c0fa8001000e19a401183990596007c03e82af0321001e00882af000e3abc1d18eb08047000c3468669212d00860048003219a173c8098fcb00021a3401c846100d2113400d919f0a2a0b3433480868037002400190cd0b9e404c7e580010ee215dc0199318800b0014a71400f80360042006c0031f96404c86680090d1a1714007800d0ea6008c0fa800105b20b2c82d919b23e6006c01084c512f5008610d8433004e09a402484c5055225d40108d10804f00a468c401b898a00f2006c003219a17140078fcb03ea404c16b801b0019008e16b800c8037000c86685c520263f2c000868d05b2416c005838b005a009c00d8dc30046005a014c3b11d910026001801306220c3401880010012148c09e90588013000c0188013061a023c0018013061a00c42e38063007e0c4434681f50082010c02280010bc600ac00786f3001200bc7dc803b07320b348ba8017007a1314014402f86221f5c01783a307560b5c0fa8cc9043e00dc04d8d22808b000c009831103ea0104021830d0062171c031803f008a0642021c00300260c3418880310002178c015800f0b8e1a3482690e100fa45f400f86f300120e6402740418006004c18881f5061a00c400085c700c600ac007803f0082010c02281910072005a022c0030062004c186808e8087000c0098311061a00c42e3802b121223dc47d84b7121501060018013061a0c4401885c700561f5ca3d804111ee12dc47d404182be000c009831103ea0c3401885c700c600ac0078001007e010414f804301fa4384032404380ea005c269803928f23372020c00300260c3401885c700c600ac0078041011e3854269947880830b5c009403f85aa004a014c029132100f6020893c8077000c009830d062200042f1868d224e40041cc4039a2fa43848cf40358bf2010a014c943123e08ac4c782a3043e00d2002c91f12860aa43ce8004802300a40088960805300a402a803d001d00a60018939055224b480989150f3a011c4ad401789a6133400a40098eea1df2002c009163200149414009800a005456c84cd096624c41c28afc800b002458c901300122c640028ad9002e24c42608afd158e1bd402f401780122c640028045007e2c5c0028ad903e6048c1888ae7089a005a004cad909ae12fc4988fbb15f900160018b1100520024002803a80532b1c56c830d009600e449881f50dea01d40148d1280970c3456c8b11002a0d94025893100ea01346a18029a0b64384014404d861a1a4c15f826323e60b72025cad9002a) (q (ReplayFast.packedGroup 3 0x404c7e58001219a002434681f5001a018c2e780050022002c165905b0af2008c003400b800600240fa800d000a005400590cd0b9e404c03182af001e1a3403d80590322005c264927e8023000c8098fcb00120b6407e90e10021005600480032026018c7e580010072118400d848105b203f4008c2af00c9003e00780050012000c866800d0b9e404c0318fcb03ea0054005801700aa2f1459989ed14d2044c01a822b178e380c16c807a801f0014006801d0042005a005c009000643342e790131f9600043b8800320263f2c866868d22fa15dc02b8007801600941c540058006404c0068009002200840038019001e) (ReplayFast.packedGroup 0 0x14c0018013061a06ac0018a5b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32960 : (runProg 6 (evenMask 217) (s32960,get4 s32960 0) p32960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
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
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h44 h52 h64 h84 h90 h94 h100 h108 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s32960 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5006 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z5734,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2783 62),Z7068,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z194,(R Z4472 u100 100),Z194,Z194⟩,⟨(R u7 Z1143 7),Z5465,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5839,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3020 57),Z7299,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4741 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,(R Z5556 u93 93),Z1385,Z1385⟩,⟨(R u62 Z2356 62),Z6759,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,(R Z7589 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z597 u108 108),Z4869,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1761 u100 100),(R Z5647 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6901,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4064 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z899 90),(R Z5027 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2021 71),Z5759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2853 127),Z7147,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4501 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1191,Z5485,Z1191,Z1191⟩,⟨Z2234,Z6029,Z2234,Z2234⟩,⟨Z3071,Z7400,Z3071,Z3071⟩⟩,⟨⟨Z481,Z4807,Z481,Z481⟩,⟨(R Z1472 u30 30),(R Z5578 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u127 Z2430 127),(R Z6796 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3503,(R Z7649 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z653,Z4896,Z653,Z653⟩,⟨Z1819,(R Z5667 u100 100),Z1819,Z1819⟩,⟨Z2646,Z6925,Z2646,Z2646⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4316 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z971 20),(R Z5048 u78 78),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2059,Z5786,Z2059,Z2059⟩,⟨(R (R Z2904 u52 52) u64 64),Z7194,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2251 44),(R (R Z6563 u28 28) u52 52),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7451 u28 28) u52 52),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z535,(R Z4830 u96 96),Z535,Z535⟩,⟨(R u1 Z1663 1),(R Z5601 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2472 44),(R Z6839 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3589,(R Z7725 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4968 u78 78) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,(R Z5685 u100 100),Z1897,Z1897⟩,⟨Z2665,Z6960,Z2665,Z2665⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5443 u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2112 121),Z5812,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2942 57),Z7260,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4644,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1352,(R (R Z5529 u93 93) u100 100),Z1352,Z1352⟩,⟨Z2310,(R Z6738 u28 28),Z2310,Z2310⟩,⟨Z3355,(R Z7510 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u44 Z561 44),(R Z4847 u100 100),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1723,(R Z5622 u96 96),Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z6884,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3635,Z7777,Z3635,Z3635⟩⟩,⟨⟨Z771,(R (R Z4988 u78 78) u96 96),Z771,Z771⟩,⟨Z1928,Z5709,Z1928,Z1928⟩,⟨Z2740,Z7021,Z2740,Z2740⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3992,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z5012 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),Z5740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z7072 u28 28),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4476 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5469,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2194 44),Z5845,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3033 57),(R Z7333 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4745 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R Z5561 u93 93),Z1393,Z1393⟩,⟨(R u62 Z2364 62),Z6772,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3441,(R (R Z7595 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z609,Z4874,Z609,Z609⟩,⟨Z1773,(R Z5654 u100 100),Z1773,Z1773⟩,⟨Z2629,Z6906,Z2629,Z2629⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4072 u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z924 20),(R Z5032 u78 78),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2033,Z5766,Z2033,Z2033⟩,⟨(R u127 Z2860 127),(R Z7156 u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4516,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1200 20),Z5490,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2238 u108 108),(R Z6193 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7416,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z493,Z4811,Z493,Z493⟩,⟨Z1558,(R Z5584 u93 93),Z1558,Z1558⟩,⟨(R u127 Z2439 127),(R Z6804 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3512,Z7673,Z3512,Z3512⟩⟩,⟨⟨Z663,(R (R Z4954 u78 78) u100 100),Z663,Z663⟩,⟨Z1825,(R Z5672 u100 100),Z1825,Z1825⟩,⟨Z2651,Z6933,Z2651,Z2651⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4334,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5054 u78 78),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2072,Z5792,Z2072,Z2072⟩,⟨Z2923,Z7202,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z333 71),Z4594,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5515 u93 93) u96 96),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u44 Z2255 44),Z6716,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3319,Z7463,Z3319,Z3319⟩⟩,⟨⟨Z543,(R Z4834 u96 96),Z543,Z543⟩,⟨(R u65 Z1692 65),(R Z5608 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6843 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3595,(R Z7743 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4975 u78 78) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1903,(R Z5690 u100 100),Z1903,Z1903⟩,⟨Z2703,Z6976,Z2703,Z2703⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1082 22),(R Z5447 u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u121 Z2121 121),Z5819,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),(R Z7270 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4688,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R Z5538 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,Z6743,Z2319,Z2319⟩,⟨Z3375,(R Z7520 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z575,Z4852,Z575,Z575⟩,⟨Z1731,(R Z5627 u96 96),Z1731,Z1731⟩,⟨(R u121 Z2551 121),Z6888,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,(R Z7806 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z780,(R (R Z4993 u78 78) u100 100),Z780,Z780⟩,⟨Z1945,Z5714,Z1945,Z1945⟩,⟨Z2758,Z7042,Z2758,Z2758⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4010,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5016 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),Z5747,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2828,Z7077,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4484 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),Z5474,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2206,Z5857,Z2206,Z2206⟩,⟨(R u121 Z3047 121),(R Z7353 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,(R Z4749 u78 78),Z440,Z440⟩,⟨(R u90 Z1436 90),(R Z5566 u93 93),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2401,Z6782,Z2401,Z2401⟩,⟨Z3451,(R Z7616 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z621,Z4884,Z621,Z621⟩,⟨Z1790,(R Z5658 u100 100),Z1790,Z1790⟩,⟨(R Z2634 u52 52),Z6912,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,(R Z5037 u78 78),Z956,Z956⟩,⟨Z2046,Z5771,Z2046,Z2046⟩,⟨(R u127 Z2868 127),Z7175,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4548,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5495,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u44 Z2243 44),Z6405,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7437,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z517,(R Z4819 u93 93),Z517,Z517⟩,⟨(R u127 Z1598 127),(R (R Z5590 u96 96) u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2444 127),(R Z6816 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3527,(R Z7692 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z705,(R Z4958 u78 78),Z705,Z705⟩,⟨(R u44 Z1833 44),(R Z5676 u100 100),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2657,Z6937,Z2657,Z2657⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4354,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1032 22),(R Z5424 u93 93),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2079 u100 100),Z5798,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7227,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4606,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5521 u93 93) u100 100),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u44 Z2259 44),(R Z6721 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3328,Z7469,Z3328,Z3328⟩⟩,⟨⟨Z547,(R Z4839 u100 100),Z547,Z547⟩,⟨(R u65 Z1700 65),(R Z5612 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6849,Z2507,Z2507⟩,⟨Z3613,(R (R Z7752 u28 28) u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4980 u78 78) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1914,(R Z5695 u100 100),Z1914,Z1914⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6990 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3829⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4432 u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z5451 u100 100),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u121 Z2128 121),Z5825,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z7278,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4712,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5544 u93 93),Z1373,Z1373⟩,⟨Z2336,Z6749,Z2336,Z2336⟩,⟨Z3386,Z7539,Z3386,Z3386⟩⟩,⟨⟨Z583,Z4860,Z583,Z583⟩,⟨Z1744,(R Z5634 u96 96),Z1744,Z1744⟩,⟨(R Z2582 u52 52),Z6892,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3663,(R Z7817 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4997 u78 78) u100 100),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1963,Z5723,Z1963,Z1963⟩,⟨(R (R Z2767 u118 118) u125 125),Z7054,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4024,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R Z5021 u78 78),Z859,Z859⟩,⟨(R u71 Z2013 71),Z5754,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2848,Z7121,Z2848,Z2848⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4489 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1172 71),Z5478,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2228,Z5864,Z2228,Z2228⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7381 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u90 Z469 90),Z4803,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1461,(R Z5570 u93 93),Z1461,Z1461⟩,⟨(R Z2426 u63 63),Z6788,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3471,(R Z7641 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R Z647 u78 78),Z4889,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1814 u100 100),(R Z5663 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,Z6920,Z2642,Z2642⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4108 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u84 84),(R Z5043 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2054,Z5777,Z2054,Z2054⟩,⟨Z2888,Z7188,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z325 71),Z4562,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5501,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2247 44),(R Z6527 u52 52),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3254 127),(R Z7446 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z523,(R (R Z4826 u96 96) u100 100),Z523,Z523⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5594 u96 96) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2459 44),Z6831,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3572,Z7705,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z4963 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,(R Z5681 u100 100),Z1879,Z1879⟩,⟨Z2661,Z6943,Z2661,Z2661⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4374 u93 93) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1062,(R Z5434 u96 96),Z1062,Z1062⟩,⟨(R u57 Z2086 57),Z5805,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2938 57),Z7247,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1328 90),(R (R Z5525 u93 93) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2264 44),Z6733,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u44 Z553 44),(R Z4843 u100 100),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1706,(R Z5617 u96 96),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z6864,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R (R Z7761 u28 28) u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4984 u78 78) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1922,(R Z5700 u100 100),Z1922,Z1922⟩,⟨Z2726,Z7009,Z2726,Z2726⟩,Z3835⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4456 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1135 7),Z5457,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,Z5830,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7294,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u78 78) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R Z5549 u93 93),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6754 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3413,(R Z7578 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z593,Z4864,Z593,Z593⟩,⟨Z1757,(R Z5640 u96 96),Z1757,Z1757⟩,⟨Z2590,Z6896,Z2590,Z2590⟩,⟨Z3677,Z7826,Z3677,Z3677⟩⟩,⟨⟨(R Z809 u96 96),(R Z5002 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5729,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2774 62),Z7059,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3918 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R Z5008 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1986 7),Z5735,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2786 62),Z7069,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4473 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5840,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3021 57),Z7300,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4742 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z5557 u93 93),Z1389,Z1389⟩,⟨(R u62 Z2358 62),(R Z6762 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,(R Z7590 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z598 u108 108),Z4870,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1762 u100 100),(R Z5648 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6902,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4065 u78 78) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z910 90),(R Z5029 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2022 71),Z5761,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,(R Z7150 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z304 7),(R Z4504 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u22 (R u20 Z1193 20) 22),Z5486,(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨Z2235,Z6031,Z2235,Z2235⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7408,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z482 90),Z4808,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1553,(R Z5579 u93 93),Z1553,Z1553⟩,⟨(R u127 Z2433 127),Z6798,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3505,(R (R Z7650 u28 28) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z654,Z4898,Z654,Z654⟩,⟨(R u44 Z1820 44),(R Z5668 u100 100),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2647,Z6927,Z2647,Z2647⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4320 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R Z5049 u78 78),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2064,Z5789,Z2064,Z2064⟩,⟨Z2910,Z7195,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z330 71),Z4584,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5510 u93 93) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2252 44),Z6713,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7454,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z538,(R Z4831 u96 96),Z538,Z538⟩,⟨(R u1 Z1666 1),(R Z5604 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2478 u64 64),(R Z6840 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3591,(R Z7735 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4969 u78 78) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1898,(R Z5687 u100 100),Z1898,Z1898⟩,⟨Z2693,Z6964,Z2693,Z2693⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u22 Z1077 22),(R Z5444 u100 100),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u121 Z2115 121),Z5814,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2945 57),Z7265,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4654,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5530 u93 93) u100 100),Z1358,Z1358⟩,⟨Z2313,Z6740,Z2313,Z2313⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z564 44),Z4849,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1724,(R Z5623 u96 96),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6885,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z7798,Z3642,Z3642⟩⟩,⟨⟨Z774,(R (R Z4989 u78 78) u96 96),Z774,Z774⟩,⟨Z1931,Z5710,Z1931,Z1931⟩,⟨Z2741,Z7028,Z2741,Z2741⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3996 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z5013 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),Z5741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u22 Z2792 22) 62),Z7073,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4478 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z5470,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2196 44),Z5848,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3034 57),Z7336,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4746 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1423 90),(R Z5562 u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u62 Z2365 62),Z6774,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3443,(R Z7596 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z615,Z4876,Z615,Z615⟩,⟨Z1787,(R Z5655 u100 100),Z1787,Z1787⟩,⟨Z2630,Z6909,Z2630,Z2630⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4076 u78 78) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z926 20),(R Z5033 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2041,Z5768,Z2041,Z2041⟩,⟨(R u127 Z2862 127),Z7157,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4524,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,Z5491,Z1202,Z1202⟩,⟨(R Z2239 u108 108),Z6265,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7424 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z503,(R (R Z4813 u93 93) u96 96),Z503,Z503⟩,⟨Z1574,(R (R Z5587 u96 96) u100 100),Z1574,Z1574⟩,⟨Z2440,(R Z6808 u28 28),Z2440,Z2440⟩,⟨Z3515,(R Z7689 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z675 u30 30),(R Z4955 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u44 Z1827 44),(R Z5673 u100 100),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2652,Z6934,Z2652,Z2652⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4340,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5419 u93 93) u100 100),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2076,Z5793,Z2076,Z2076⟩,⟨(R (R Z2925 u118 118) u128 128),Z7203,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z334,Z4595,Z334,Z334⟩,⟨(R u90 Z1316 90),(R (R Z5517 u93 93) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2256 44),Z6717,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3321,Z7465,Z3321,Z3321⟩⟩,⟨⟨Z544,(R Z4835 u96 96),Z544,Z544⟩,⟨(R u65 Z1694 65),(R Z5609 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6845 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3596,(R (R Z7746 u28 28) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4976 u78 78) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1905,(R Z5691 u100 100),Z1905,Z1905⟩,⟨(R Z2713 u100 100),(R Z6980 u52 52),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4422 u96 96) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1086 22),(R Z5448 u100 100),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u121 Z2123 121),Z5820,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),Z7271,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4698,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1369,(R Z5540 u93 93),Z1369,Z1369⟩,⟨Z2320,Z6745,Z2320,Z2320⟩,⟨Z3382,(R Z7524 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z577,Z4856,Z577,Z577⟩,⟨Z1734,(R Z5629 u96 96),Z1734,Z1734⟩,⟨Z2556,Z6889,Z2556,Z2556⟩,⟨Z3649,(R Z7810 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z783,(R (R Z4994 u78 78) u100 100),Z783,Z783⟩,⟨Z1949,Z5715,Z1949,Z1949⟩,⟨Z2761,(R Z7043 u28 28),Z2761,Z2761⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4014,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5017 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),Z5748,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2829,(R Z7080 u52 52),Z2829,Z2829⟩⟩,⟨⟨Z247,(R Z4486 u100 100),Z247,Z247⟩,⟨(R u71 Z1167 71),Z5475,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z5858,Z2207,Z2207⟩,⟨(R u121 Z3048 121),(R Z7357 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z453,(R Z4800 u96 96),Z453,Z453⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5567 u93 93),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2402,(R Z6783 u28 28),Z2402,Z2402⟩,⟨Z3456,(R Z7633 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z625,Z4885,Z625,Z625⟩,⟨Z1791,(R Z5659 u100 100),Z1791,Z1791⟩,⟨(R Z2635 u52 52),Z6916,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4088 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z5038 u78 78),Z958,Z958⟩,⟨Z2047,Z5772,Z2047,Z2047⟩,⟨(R u127 Z2869 127),Z7181,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4554,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5496,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2244 44),(R Z6493 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7441,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z518,(R Z4820 u93 93),Z518,Z518⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5591 u96 96) u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u127 Z2446 127),Z6818,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3528,(R (R Z7695 u28 28) u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),(R Z4959 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1836 44),(R Z5677 u100 100),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2658,Z6938,Z2658,Z2658⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4356,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5427 u93 93),Z1038,Z1038⟩,⟨(R Z2081 u100 100),Z5799,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2933 57),Z7237,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4610,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1322 90),(R (R Z5522 u93 93) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2260 44),Z6724,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3333,Z7473,Z3333,Z3333⟩⟩,⟨⟨Z548,(R Z4840 u100 100),Z548,Z548⟩,⟨(R u65 Z1701 65),(R Z5613 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6856,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7753 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4981 u78 78) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1919,(R Z5696 u100 100),Z1919,Z1919⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6992 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3830⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4434 u96 96),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R u22 Z1102 22) u30 30),(R Z5452 u100 100),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2131,Z5826,Z2131,Z2131⟩,⟨(R u121 Z2962 121),Z7284,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,Z4716,Z386,Z386⟩,⟨Z1375,(R Z5546 u93 93),Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),Z6750,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3388,Z7547,Z3388,Z3388⟩⟩,⟨⟨Z584,Z4861,Z584,Z584⟩,⟨Z1746,(R Z5635 u96 96),Z1746,Z1746⟩,⟨Z2585,Z6893,Z2585,Z2585⟩,⟨Z3665,Z7818,Z3665,Z3665⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4998 u78 78) u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5726,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7055,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R Z5022 u78 78),Z864,Z864⟩,⟨(R u71 Z2016 71),Z5755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),(R Z7132 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4491 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1174 71),Z5479,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,Z5866,Z2230,Z2230⟩,⟨(R u121 Z3058 121),(R Z7386 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z470,Z4804,Z470,Z470⟩,⟨Z1464,(R Z5573 u93 93),Z1464,Z1464⟩,⟨(R Z2427 u63 63),(R Z6791 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3472,(R Z7643 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4891,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1815 u100 100),(R Z5664 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2643,(R Z6922 u28 28),Z2643,Z2643⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4112 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R Z5044 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2055,Z5781,Z2055,Z2055⟩,⟨(R (R Z2899 u52 52) u64 64),Z7191,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4563,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1253 57),Z5503,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2248 44),(R Z6549 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3255 127),(R Z7447 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z525,(R Z4827 u96 96),Z525,Z525⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5595 u96 96) u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u44 Z2461 44),Z6832,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3574,Z7713,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R Z4964 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R Z5682 u100 100),Z1893,Z1893⟩,⟨Z2662,Z6945,Z2662,Z2662⟩,Z3803⟩⟩,⟨⟨⟨Z88,(R (R Z4376 u93 93) u100 100),Z88,Z88⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5439 u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2089 57),Z5808,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R Z7248 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4634,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5526 u93 93) u100 100),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u44 Z2267 44),Z6734,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z555 44),(R Z4844 u100 100),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1712,(R Z5618 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2538 121),Z6866,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,(R Z7762 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z754,(R (R Z4985 u78 78) u96 96),Z754,Z754⟩,⟨Z1923,(R Z5702 u100 100),Z1923,Z1923⟩,⟨Z2729,(R Z7014 u52 52),Z2729,Z2729⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4464 u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),Z5461,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z5832,Z2171,Z2171⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7295,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4738 u78 78) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5551 u93 93),Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z6755,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,Z7581,Z3415,Z3415⟩⟩,⟨⟨(R Z594 u108 108),Z4865,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1758,(R Z5641 u96 96),Z1758,Z1758⟩,⟨Z2596,Z6898,Z2596,Z2596⟩,⟨Z3689,Z7836,Z3689,Z3689⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5003 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5730,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2777 62),Z7060,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R Z5009 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u22 Z2787 22) 62),Z7070,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4474 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5467,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5841,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7302,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4743 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z5559 u93 93),Z1390,Z1390⟩,⟨(R u62 Z2360 62),Z6764,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3428,(R Z7591 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z599,Z4872,Z599,Z599⟩,⟨(R Z1764 u100 100),(R Z5650 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6903,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4068 u78 78) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5030 u78 78),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2023 71),Z5763,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2856 127),Z7153,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4506 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u22 (R u20 Z1195 20) 22),Z5488,(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R Z2236 u108 108),Z6041,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3106,Z7412,Z3106,Z3106⟩⟩,⟨⟨(R u90 Z486 90),Z4809,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1554,(R Z5581 u93 93),Z1554,Z1554⟩,⟨(R u127 Z2435 127),Z6799,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3508,(R Z7665 u52 52),Z3508,Z3508⟩⟩,⟨⟨Z656,Z4899,Z656,Z656⟩,⟨Z1822,(R Z5669 u100 100),Z1822,Z1822⟩,⟨Z2648,(R Z6930 u52 52),Z2648,Z2648⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4322 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z976 20),(R Z5051 u78 78),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2070,Z5790,Z2070,Z2070⟩,⟨Z2911,Z7197,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z331 71),Z4590,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z5513 u93 93) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2253 44),Z6714,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7456,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z540,(R Z4832 u96 96),Z540,Z540⟩,⟨(R u1 Z1672 1),(R Z5605 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,(R Z6841 u28 28),Z2489,Z2489⟩,⟨Z3593,(R Z7736 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4971 u78 78) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1899,(R Z5688 u100 100),Z1899,Z1899⟩,⟨Z2694,Z6965,Z2694,Z2694⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4408 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u22 Z1079 22),(R Z5445 u100 100),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u121 Z2117 121),Z5817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),Z7266,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4666,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1359,(R Z5534 u93 93),Z1359,Z1359⟩,⟨Z2316,Z6741,Z2316,Z2316⟩,⟨Z3372,Z7515,Z3372,Z3372⟩⟩,⟨⟨Z573,Z4850,Z573,Z573⟩,⟨Z1726,(R Z5625 u96 96),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6886,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7801 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z777,(R (R Z4991 u78 78) u100 100),Z777,Z777⟩,⟨Z1934,Z5711,Z1934,Z1934⟩,⟨Z2744,Z7037,Z2744,Z2744⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4002 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z5014 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z5744,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7074,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4480 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z5471,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2198 44),Z5850,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7346,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4747 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),(R Z5563 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2367 62),Z6779,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,(R Z7610 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z618,Z4881,Z618,Z618⟩,⟨Z1788,(R Z5656 u100 100),Z1788,Z1788⟩,⟨Z2632,Z6910,Z2632,Z2632⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4080 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5034 u78 78),Z943,Z943⟩,⟨Z2042,Z5769,Z2042,Z2042⟩,⟨(R u127 Z2865 127),Z7158,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4532,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5492,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R Z2240 u108 108),(R Z6309 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7434 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z514,(R (R Z4814 u93 93) u100 100),Z514,Z514⟩,⟨(R Z1579 u63 63),(R (R Z5588 u96 96) u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2441 127),Z6811,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3519,(R Z7690 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z676 u30 30),(R Z4956 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u44 Z1829 44),(R Z5674 u100 100),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2655,Z6935,Z2655,Z2655⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4344,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5421 u93 93),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R Z2077 u100 100),Z5794,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7204,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4596,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1317 90),(R (R Z5518 u93 93) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2257 44),Z6719,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3326,(R Z7466 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z545,(R Z4836 u96 96),Z545,Z545⟩,⟨(R u65 Z1695 65),(R Z5610 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6846 u28 28) u52 52),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3610,(R Z7749 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4977 u78 78) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1909,(R Z5693 u100 100),Z1909,Z1909⟩,⟨(R Z2714 u84 84),(R Z6982 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3827⟩⟩,⟨⟨⟨Z141,(R (R Z4424 u96 96) u100 100),Z141,Z141⟩,⟨(R u22 Z1088 22),(R Z5449 u100 100),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u121 Z2125 121),Z5821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),Z7273,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4700,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1370,(R Z5542 u93 93),Z1370,Z1370⟩,⟨Z2332,(R Z6746 u52 52),Z2332,Z2332⟩,⟨Z3384,(R Z7526 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z578,Z4857,Z578,Z578⟩,⟨Z1735,(R Z5630 u96 96),Z1735,Z1735⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,⟨Z3651,Z7811,Z3651,Z3651⟩⟩,⟨⟨Z791,(R (R Z4995 u78 78) u100 100),Z791,Z791⟩,⟨Z1951,Z5717,Z1951,Z1951⟩,⟨Z2764,Z7046,Z2764,Z2764⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4016,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5018 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),Z5750,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2832,Z7096,Z2832,Z2832⟩⟩,⟨⟨(R u22 Z267 22),(R Z4487 u100 100),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u71 Z1169 71),Z5476,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,Z5860,Z2209,Z2209⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7375 u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4801 u100 100),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1458,(R Z5568 u93 93),Z1458,Z1458⟩,⟨Z2408,Z6784,Z2408,Z2408⟩,⟨Z3469,Z7634,Z3469,Z3469⟩⟩,⟨⟨Z638,Z4886,Z638,Z638⟩,⟨Z1805,(R Z5660 u100 100),Z1805,Z1805⟩,⟨(R Z2637 u52 52),Z6918,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R Z4092 u78 78),Z35,Z35⟩,⟨Z961,(R Z5039 u78 78),Z961,Z961⟩,⟨Z2052,Z5775,Z2052,Z2052⟩,⟨Z2874,Z7183,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z322 71),Z4556,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5497,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u44 Z2245 44),(R Z6495 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 Z3191 62),(R Z7442 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z519,(R Z4821 u93 93),Z519,Z519⟩,⟨Z1614,(R (R Z5592 u96 96) u100 100),Z1614,Z1614⟩,⟨Z2449,(R Z6819 u28 28),Z2449,Z2449⟩,⟨Z3531,(R Z7696 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R Z4960 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,(R Z5678 u100 100),Z1871,Z1871⟩,⟨Z2659,Z6939,Z2659,Z2659⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4364,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,(R Z5429 u93 93),Z1041,Z1041⟩,⟨(R Z2082 u100 100),Z5800,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2935 57),Z7240,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4614,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5523 u93 93) u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u44 Z2261 44),Z6731,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3335,Z7480,Z3335,Z3335⟩⟩,⟨⟨(R u44 Z550 44),(R Z4841 u100 100),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u65 Z1703 65),(R Z5614 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7754 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4982 u78 78) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1920,(R Z5698 u100 100),Z1920,Z1920⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6996 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3832⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4440 u96 96),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1129,Z5455,Z1129,Z1129⟩,⟨Z2136,Z5828,Z2136,Z2136⟩,⟨(R u121 Z2963 121),Z7286,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z4724,Z387,Z387⟩,⟨Z1376,(R Z5547 u93 93),Z1376,Z1376⟩,⟨(R (R Z2344 u110 110) u125 125),Z6751,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z586,Z4862,Z586,Z586⟩,⟨Z1755,(R Z5636 u96 96),Z1755,Z1755⟩,⟨(R Z2586 u52 52),Z6894,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3670,Z7824,Z3670,Z3670⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4999 u78 78) u100 100),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1973 u118 118),Z5727,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7056,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z871 22),(R Z5023 u78 78),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u71 Z2018 71),Z5757,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z7145,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4492 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1175 71),Z5481,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2232,Z5869,Z2232,Z2232⟩,⟨(R u121 Z3059 121),(R Z7390 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4805,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1469 u30 30),(R Z5574 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2428,Z6794,Z2428,Z2428⟩,⟨Z3498,(R Z7646 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4892,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1816 u100 100),(R Z5665 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2644,Z6923,Z2644,Z2644⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),(R Z5045 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2056,Z5783,Z2056,Z2056⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7192 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4564,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1254 57),Z5504,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2249 44),(R Z6551 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3257 127),(R Z7448 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z526,(R Z4828 u96 96),Z526,Z526⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5596 u96 96) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z6834,Z2463,Z2463⟩,⟨Z3575,(R Z7716 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,(R Z5683 u100 100),Z1894,Z1894⟩,⟨Z2663,Z6954,Z2663,Z2663⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4386 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u86 86),(R Z5440 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2095 57),Z5809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4636,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5527 u93 93) u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2295,Z6735,Z2295,Z2295⟩,⟨Z3352,(R Z7499 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z557,(R Z4845 u100 100),Z557,Z557⟩,⟨Z1718,(R Z5619 u96 96),Z1718,Z1718⟩,⟨(R u121 Z2541 121),(R Z6867 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7769,Z3620,Z3620⟩⟩,⟨⟨Z758,(R (R Z4986 u78 78) u96 96),Z758,Z758⟩,⟨Z1924,(R Z5703 u100 100),Z1924,Z1924⟩,⟨Z2735,Z7017,Z2735,Z2735⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4469 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),Z5462,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5833,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4739 u78 78) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R Z5552 u93 93),Z1381,Z1381⟩,⟨(R u62 Z2351 62),Z6756,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z7582,Z3422,Z3422⟩⟩,⟨⟨(R Z595 u108 108),Z4866,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1759 u100 100),(R Z5644 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2602,(R Z6899 u52 52),Z2602,Z2602⟩,⟨Z3690,Z7847,Z3690,Z3690⟩⟩,⟨⟨Z811,(R Z5004 u78 78),Z811,Z811⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R u62 Z2780 62),Z7061,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5010 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z5739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),Z7071,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4475 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5468,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z5844,Z2189,Z2189⟩,⟨(R u57 Z3032 57),Z7332,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4744 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5560 u93 93),Z1391,Z1391⟩,⟨(R u62 Z2362 62),(R Z6769 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3430,(R Z7592 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z603,Z4873,Z603,Z603⟩,⟨Z1765,(R Z5653 u100 100),Z1765,Z1765⟩,⟨Z2613,Z6905,Z2613,Z2613⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4069 u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),(R Z5031 u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2030,Z5765,Z2030,Z2030⟩,⟨(R u127 Z2859 127),Z7155,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4508 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u22 Z1197 22),Z5489,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2237 u108 108),Z6043,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7413 u28 28),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4810,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1555,(R Z5582 u93 93),Z1555,Z1555⟩,⟨(R u127 Z2437 127),Z6801,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3509,Z7672,Z3509,Z3509⟩⟩,⟨⟨Z657,Z4901,Z657,Z657⟩,⟨(R u44 Z1823 44),(R Z5670 u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2649,Z6932,Z2649,Z2649⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4332,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z982 20),(R Z5052 u78 78),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2071,Z5791,Z2071,Z2071⟩,⟨Z2914,(R Z7200 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z332 71),Z4592,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5514 u93 93) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2254 44),Z6715,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7461,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z541,(R Z4833 u96 96),Z541,Z541⟩,⟨(R u65 Z1689 65),(R Z5606 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6842 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3594,(R Z7741 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4972 u78 78) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1902,(R Z5689 u100 100),Z1902,Z1902⟩,⟨Z2697,(R Z6972 u28 28),Z2697,Z2697⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4414 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u22 Z1080 22),(R Z5446 u100 100),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u121 Z2119 121),Z5818,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z7267,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4668,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5535 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,Z6742,Z2318,Z2318⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩,⟨⟨Z574,Z4851,Z574,Z574⟩,⟨Z1729,(R Z5626 u96 96),Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z6887,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z7802,Z3645,Z3645⟩⟩,⟨⟨Z779,(R (R Z4992 u78 78) u100 100),Z779,Z779⟩,⟨Z1937,Z5713,Z1937,Z1937⟩,⟨Z2757,Z7038,Z2757,Z2757⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4004 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5015 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z5745,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z7075,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4482 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z5473,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,Z5855,Z2200,Z2200⟩,⟨(R u121 Z3046 121),(R Z7351 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4748 u78 78),Z436,Z436⟩,⟨Z1430,(R Z5564 u93 93),Z1430,Z1430⟩,⟨(R u62 Z2368 62),Z6780,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,Z7613,Z3447,Z3447⟩⟩,⟨⟨Z620,Z4883,Z620,Z620⟩,⟨Z1789,(R Z5657 u100 100),Z1789,Z1789⟩,⟨Z2633,Z6911,Z2633,Z2633⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4084 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R Z5036 u78 78),Z954,Z954⟩,⟨Z2044,Z5770,Z2044,Z2044⟩,⟨(R u127 Z2866 127),Z7173,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4540,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5494,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2241,(R Z6311 u28 28),Z2241,Z2241⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7436,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,(R Z4816 u93 93),Z515,Z515⟩,⟨(R u127 Z1597 127),(R (R Z5589 u96 96) u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2443 127),Z6813,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3522,(R Z7691 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z678 u30 30),(R Z4957 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1831,(R Z5675 u100 100),Z1831,Z1831⟩,⟨Z2656,(R Z6936 u28 28),Z2656,Z2656⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4348,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R Z5423 u93 93),Z1023,Z1023⟩,⟨(R Z2078 u100 100),Z5796,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7220,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4602,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5519 u93 93) u96 96),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u44 Z2258 44),Z6720,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3327,Z7467,Z3327,Z3327⟩⟩,⟨⟨Z546,(R Z4838 u100 100),Z546,Z546⟩,⟨(R u65 Z1698 65),(R Z5611 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z6847 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3611,(R Z7751 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4979 u78 78) u96 96) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1911,(R Z5694 u100 100),Z1911,Z1911⟩,⟨(R (R Z2715 u84 84) u100 100),Z6985,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3828⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4428 u96 96),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R (R u22 Z1098 22) u30 30),(R Z5450 u100 100),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u121 Z2126 121),Z5824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),Z7277,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4710,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,(R Z5543 u93 93),Z1372,Z1372⟩,⟨Z2334,Z6747,Z2334,Z2334⟩,⟨Z3385,(R (R Z7529 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨Z580,Z4859,Z580,Z580⟩,⟨Z1743,(R Z5632 u96 96),Z1743,Z1743⟩,⟨(R Z2581 u52 52),(R Z6891 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3661,(R Z7815 u52 52),Z3661,Z3661⟩⟩,⟨⟨Z802,(R (R Z4996 u78 78) u100 100),Z802,Z802⟩,⟨Z1954,Z5718,Z1954,Z1954⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7051 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4022,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5019 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),Z5753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2838,Z7100,Z2838,Z2838⟩⟩,⟨⟨Z269,(R Z4488 u100 100),Z269,Z269⟩,⟨(R u71 Z1171 71),Z5477,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,Z5863,Z2226,Z2226⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7378,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z462,Z4802,Z462,Z462⟩,⟨Z1459,(R Z5569 u93 93),Z1459,Z1459⟩,⟨Z2423,Z6786,Z2423,Z2423⟩,⟨Z3470,Z7636,Z3470,Z3470⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4887,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1813 u100 100),(R Z5661 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2640,Z6919,Z2640,Z2640⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4096 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5040 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2053,Z5776,Z2053,Z2053⟩,⟨Z2878,(R Z7186 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z324 71),Z4561,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z5500,Z1235,Z1235⟩,⟨(R u44 Z2246 44),Z6513,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7444 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z522,(R Z4824 u93 93),Z522,Z522⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5593 u96 96) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6829 u28 28),Z2454,Z2454⟩,⟨Z3534,Z7698,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),(R Z4962 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1873,(R Z5680 u100 100),Z1873,Z1873⟩,⟨Z2660,Z6941,Z2660,Z2660⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4372 u93 93) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R (R Z5431 u96 96) u100 100),Z1049,Z1049⟩,⟨Z2083,Z5804,Z2083,Z2083⟩,⟨(R u57 Z2936 57),Z7241,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4616,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5524 u93 93) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 Z2262 44),Z6732,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3339,Z7482,Z3339,Z3339⟩⟩,⟨⟨Z551,(R Z4842 u100 100),Z551,Z551⟩,⟨(R u65 Z1704 65),(R Z5615 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z6861 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7760 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4983 u78 78) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1921,(R Z5699 u100 100),Z1921,Z1921⟩,⟨Z2719,(R (R Z6999 u28 28) u52 52),Z2719,Z2719⟩,Z3833⟩⟩,⟨⟨⟨Z163,(R Z4444 u96 96),Z163,Z163⟩,⟨(R u7 Z1132 7),Z5456,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2147 44),Z5829,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7293,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4736 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1377,(R Z5548 u93 93),Z1377,Z1377⟩,⟨(R (R Z2345 u110 110) u125 125),Z6753,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3412,(R Z7576 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z589,Z4863,Z589,Z589⟩,⟨Z1756,(R Z5639 u96 96),Z1756,Z1756⟩,⟨Z2589,Z6895,Z2589,Z2589⟩,⟨Z3675,(R Z7825 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5000 u78 78) u100 100),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5728,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),(R Z7058 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4061 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z5026 u78 78),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u71 Z2019 71),Z5758,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,Z7146,Z2852,Z2852⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4500 u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1182,Z5484,Z1182,Z1182⟩,⟨Z2233,Z5985,Z2233,Z2233⟩,⟨(R u121 Z3060 121),Z7398,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z480 90),Z4806,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1470 u30 30),(R Z5575 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2429,Z6795,Z2429,Z2429⟩,⟨Z3501,(R Z7647 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z651 u93 93),Z4895,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1817,(R Z5666 u100 100),Z1817,Z1817⟩,⟨Z2645,Z6924,Z2645,Z2645⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4116 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5047 u78 78),Z969,Z969⟩,⟨Z2058,Z5784,Z2058,Z2058⟩,⟨(R Z2902 u64 64),Z7193,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4580,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5506,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u44 Z2250 44),(R (R Z6561 u28 28) u52 52),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7450 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z529,(R Z4829 u96 96),Z529,Z529⟩,⟨Z1659,(R Z5600 u96 96),Z1659,Z1659⟩,⟨Z2469,(R Z6837 u52 52),Z2469,Z2469⟩,⟨Z3579,Z7717,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1895,(R Z5684 u100 100),Z1895,Z1895⟩,⟨Z2664,(R Z6957 u52 52),Z2664,Z2664⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4390 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5441 u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2100 57),Z5811,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2941 57),(R Z7252 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4642,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R (R Z5528 u93 93) u100 100),Z1341,Z1341⟩,⟨Z2304,Z6737,Z2304,Z2304⟩,⟨Z3353,Z7507,Z3353,Z3353⟩⟩,⟨⟨(R u44 Z559 44),(R Z4846 u100 100),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1720,(R Z5621 u96 96),Z1720,Z1720⟩,⟨(R u121 Z2542 121),(R Z6876 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7774 u52 52),Z3632,Z3632⟩⟩,⟨⟨Z770,(R (R Z4987 u78 78) u96 96),Z770,Z770⟩,⟨Z1925,(R Z5705 u100 100),Z1925,Z1925⟩,⟨Z2738,(R Z7020 u52 52),Z2738,Z2738⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4471 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),Z5464,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5835,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3018,Z7298,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4740 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5555 u93 93),Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z6757,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,(R Z7586 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R Z596 u108 108),Z4868,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1760 u100 100),(R Z5645 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6900,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3691⟩,⟨⟨(R u1 Z814 1),(R Z5005 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),Z5733,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u22 Z2781 22) 62),Z7063,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32960 ok32960)
