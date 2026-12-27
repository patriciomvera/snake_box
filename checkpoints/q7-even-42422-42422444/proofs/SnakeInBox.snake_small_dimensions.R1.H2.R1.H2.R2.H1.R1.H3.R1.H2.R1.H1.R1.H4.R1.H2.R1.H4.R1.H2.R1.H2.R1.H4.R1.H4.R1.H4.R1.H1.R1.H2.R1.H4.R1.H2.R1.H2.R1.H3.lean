import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s43995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8781587019075087368230) (lf 90117)) (node (lf 12148056197) (lf 7895981168451274506268) (lf 12148056197) (lf 12148056197)) (node (lf 15638077577) (lf 8486466144289054965814) (lf 15638077577) (lf 15638077577)) (node (lf 61029808136231) (lf 1130494776001740822) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 94568470126724) (lf 3408215) (lf 94568470126724) (lf 94568470126724)) (node (lf 95119232770189) (lf 8412697168098940895260) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 8634112156672061128762) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15906726093) (lf 1130522265135022122) (lf 15906726093) (lf 15906726093))) (node (node (lf 10256777027746147745798) (lf 819749693805658119) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638307581975) (lf 8043744281021662281772) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 9371972926716181774420) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023603) (lf 8781397851398063046664) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 8043618169236979400728) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 8412679166894570913844) (lf 6644342851) (lf 6644342851)) (node (lf 12913288357932668993614) (lf 9371999954911015813216) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 9445881521099734106302) (lf 6051252714582900473878) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3260721) (lf 7969885249331675054128) (lf 1597603)) (node (lf 15503515811) (lf 8633886960198017777692) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385855918090) (lf 9150593966940080570422) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8781695141208057757862) (lf 1130500273828397082) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957257) (lf 3408231) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 9371972895929856196636) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 8412679180088710447180) (lf 14430134467) (lf 14430134467)) (node (lf 69826438324303) (lf 1130525565012131902) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214797335) (lf 8043483061248158040088) (lf 2214797335) (lf 2214797335)) (node (lf 8120606745) (lf 8486529189186280128556) (lf 8120606745) (lf 8120606745)) (node (lf 136903762043033) (lf 9150566962934502342742) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147447) (lf 5903624713299868942348) (lf 8121147447) (lf 8121147447))) (node (node (lf 1826977) (lf 8043735262827291246616) (lf 1826977) (lf 1826977)) (node (lf 11953940565911115702276) (lf 9150593965840568942644) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6510338081) (lf 1130485978969063432) (lf 6510338081) (lf 6510338081)) (node (lf 3219847) (lf 8781442895090918227990) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 8781650085962545086532) (lf 11074117765)) (node (lf 127554490237064) (lf 8043618171436002656284) (lf 127554490237064) (lf 127554490237064)) (node (lf 42336231399437) (lf 9372062982216054931510) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 1130512368859136032) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 8486313016404165951532) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8855464088253328293964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913489) (lf 1130531063778312272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88520954912905) (lf 8486276976612030644248) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998013082) (lf 8633895980591412068404) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6107521051) (lf 8412724223781565628506) (lf 6107521051) (lf 6107521051)) (node (lf 16577650871) (lf 7674521151578461880332) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319065) (lf 8265123213309972791320) (lf 1319065) (lf 1319065)) (node (lf 125908377182341) (lf 9372062981116543303732) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 1130484879725854732) (lf 7181475939) (lf 7181475939)) (node (lf 3195149) (lf 8781623039076013375510) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10268778629) (lf 3260743) (lf 8781650092559614853200) (lf 10268778629)) (node (lf 102266125508770) (lf 9371864809538799108124) (lf 102266125508770) (lf 102266125508770)) (node (lf 5436465227) (lf 8265105217603160948794) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 1130496976098770982) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 99516071190661) (lf 3506553) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187621) (lf 9371783753541599313964) (lf 3557187621) (lf 3557187621)) (node (lf 135804250415255) (lf 8412697198885266473044) (lf 135804250415255) (lf 135804250415255)) (node (lf 8892402629997261095088) (lf 6272568599774962565128) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404369013426366930954) (lf 9150395792063801491480) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2089151) (lf 8486421107193269551156) (lf 2089151) (lf 2089151)) (node (lf 794709) (lf 9150639022727563657306) (lf 794709) (lf 794709)) (node (lf 2056379) (lf 8781695091172493295628) (lf 2056379) (lf 2056379))) (node (node (lf 15235080355) (lf 9150611964845915668504) (lf 15235080355) (lf 15235080355)) (node (lf 15637995717) (lf 8633995060882726027318) (lf 15637995717) (lf 15637995717)) (node (lf 1603338648727339044) (lf 1130488178797658132) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3293463) (lf 8560289137286418513952) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 8560289140584953397286) (lf 155659)) (node (lf 125906229502117) (lf 8855211860285916020764) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476048404616) (lf 9371909859828724056118) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 131407277777095) (lf 1130511268676403222) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918828892453707908) (lf 3391835) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 792728653582860428) (lf 9150566931048665137180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16175079633) (lf 8855491099955487916090) (lf 16175079633) (lf 16175079633)) (node (lf 16175177901) (lf 1130507971886301232) (lf 16175177901) (lf 16175177901))) (node (node (lf 118207768879251) (lf 1008905279020367883) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 8265123224305089069100) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 9371981933915436531796) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859795) (lf 7453367386077380771848) (lf 1859795) (lf 1859795))) (node (node (lf 1946329101) (lf 9371783742546483036184) (lf 1946329101) (lf 1946329101)) (node (lf 14161584323) (lf 9371909858729212428340) (lf 14161584323) (lf 14161584323)) (node (lf 15101321435) (lf 9150621013826612281444) (lf 15101321435) (lf 15101321435)) (node (lf 17249067249) (lf 8191075027137100775446) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 8560262124484747264048) (lf 1409359877)) (node (lf 11879637157) (lf 7527091322972686172188) (lf 11879637157) (lf 11879637157)) (node (lf 129207314784459) (lf 8855464076158700388406) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 1130514567479771162) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3228009) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 8855491083462813499420) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 8486484170782192386124) (lf 1744981) (lf 1744981)) (node (lf 110621361574202983892762670) (lf 1130534361507938372) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 5972893719) (lf 8633778871607937433624) (lf 5972893719) (lf 5972893719)) (node (lf 171531867422744) (lf 8855491092258906521644) (lf 171531867422744) (lf 171531867422744)) (node (lf 16711885013) (lf 8634085150467459645526) (lf 16711885013) (lf 16711885013)) (node (lf 7986798679) (lf 6493920523659648335884) (lf 7986798679) (lf 7986798679))) (node (node (lf 1564823) (lf 8634031073187070640152) (lf 1564823) (lf 1564823)) (node (lf 117111747289283) (lf 8855464075059188760628) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510288977) (lf 1130494775062216712) (lf 6510288977) (lf 6510288977)) (node (lf 3293443) (lf 8781505945485701529622) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3244351) (lf 8560262136579375169606) (lf 13221798021)) (node (lf 32438747504683) (lf 8855274910680699322396) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 8486421110491804434490) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 1130525562998865952) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959840787) (lf 7822239236948668891180) (lf 3959840787) (lf 3959840787)) (node (lf 48934106587207) (lf 9150621000632472748108) (lf 48934106587207) (lf 48934106587207)) (node (lf 1657386792662138960) (lf 1130534363252768862) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7969714099905612644488) (lf 9371720692151699734552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705591) (lf 7822257255745224917044) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066955) (lf 9150593986731289870426) (lf 122610245066955) (lf 122610245066955)) (node (lf 8121147481) (lf 7969732107153134878732) (lf 8121147481) (lf 8121147481))) (node (node (lf 15100813469) (lf 8855419023669752184856) (lf 15100813469) (lf 15100813469)) (node (lf 12027664488512300269574) (lf 8043618185729653817398) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789635) (lf 1130493675819008012) (lf 15369789635) (lf 15369789635)) (node (lf 3326221) (lf 8781559990880253329434) (lf 3326221) (lf 3326221)))) (node (node (node (lf 221195) (lf 3195211) (lf 8781695136252470034526) (lf 221195)) (node (lf 128655344099490) (lf 8412670146501176623132) (lf 128655344099490) (lf 128655344099490)) (node (lf 5302214727) (lf 8634058113476532584506) (lf 5302214727) (lf 5302214727)) (node (lf 1630361895557480490) (lf 1130512369261789222) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117108525670533) (lf 3359103) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 8486421102795223040044) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 9150566961834990714964) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974947) (lf 8781325793804024987656) (lf 974947) (lf 974947))) (node (node (lf 14698127515) (lf 7822239225953552613400) (lf 14698127515) (lf 14698127515)) (node (lf 12819243169) (lf 9371864822732938641460) (lf 12819243169) (lf 12819243169)) (node (lf 696349) (lf 9372063002007264231514) (lf 696349) (lf 696349)) (node (lf 2105581) (lf 7674566191972782178324) (lf 2105581) (lf 2105581))) (node (node (lf 1351717) (lf 9150620972045170425880) (lf 1351717) (lf 1351717)) (node (lf 14027382921) (lf 7896161326730020814902) (lf 14027382921) (lf 14027382921)) (node (lf 130307766132901) (lf 1130496974890811412) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162395) (lf 7969786163542802956324) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 8560081977201117233194) (lf 548883)) (node (lf 1368103) (lf 6862999529118679597084) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8634058111277509328950) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 1130522263792844822) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 3514795) (lf 647215) (lf 647215)) (node (lf 1062946280693858444) (lf 8634085118581622439964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 8412670172889455689804) (lf 6107603027) (lf 6107603027)) (node (lf 8855504637150434525356) (lf 1130525564072607792) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145171) (lf 1008918473160097803) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 8855419034664868462636) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384981) (lf 9150666041026793046100) (lf 14564384981) (lf 14564384981)) (node (lf 2040053) (lf 8781587002582412951560) (lf 2040053) (lf 2040053))) (node (node (lf 88521223348365) (lf 8265060162915189489688) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 8634058110177997701172) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612375) (lf 9372063007504822370404) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249018081) (lf 8560027923010472411158) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 8781695110963702595632) (lf 4630618117)) (node (lf 15637815463) (lf 8412535038512355262492) (lf 15637815463) (lf 15637815463)) (node (lf 128657491853515) (lf 8855473083357955145782) (lf 128657491853515) (lf 128657491853515)) (node (lf 66528037642341) (lf 1130531060154433562) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 9372026939125384740892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973385237) (lf 9371927886321861476428) (lf 5973385237) (lf 5973385237)) (node (lf 140203773485287) (lf 1130531063107223622) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214797321) (lf 6641602569237720039448) (lf 2214797321) (lf 2214797321)) (node (lf 1414164371814629418) (lf 6863008549512073887796) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101272217) (lf 8486529212276024311894) (lf 15101272217) (lf 15101272217)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 8043744270026546003992) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 8855473082258443518004) (lf 15369609413) (lf 15369609413)) (node (lf 123709622460577) (lf 1130512367248523272) (lf 123709622460577) (lf 123709622460577)) (node (lf 3514795) (lf 8560172038198548529174) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3547567) (lf 8781623067663315697738) (lf 319495)) (node (lf 90067113590792198824411146) (lf 7896125283639350624284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 8043735281518988918842) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016101) (lf 1130496975964553252) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 8633895976193365557292) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 8265105231896812109908) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192074449) (lf 7453115184498247565320) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972865490711117960) (lf 7822230218754297856024) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1432213954964701230) (lf 8855274923874838855732) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1126021967331868826) (lf 8855464095949909688410) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445854497302812360920) (lf 7969786150348663422988) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2885984291) (lf 8486511163792654336024) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8855274924974350483510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 1130507969470382092) (lf 15504007331) (lf 15504007331)) (node (lf 3260687) (lf 8781650062872800903194) (lf 3260687) (lf 3260687)))) (node (node (node (lf 42334217805837) (lf 3178833) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8412724206189379584058) (lf 7449731143) (lf 7449731143)) (node (lf 129207851638955) (lf 1130531060959739942) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134152566636692) (lf 8043735273822407524396) (lf 134152566636692) (lf 134152566636692)) (node (lf 9076798002144061472918) (lf 8634085149367948017748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023669) (lf 8191075019440519381000) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 8412535036313332006936) (lf 14698111123) (lf 14698111123)) (node (lf 12752126112) (lf 8412670159695316156468) (lf 12752126112) (lf 12752126112)) (node (lf 69825498701915) (lf 9150612004428334268512) (lf 69825498701915) (lf 69825498701915)) (node (lf 69826438225983) (lf 7969876226739257507860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11611185315) (lf 9371999915328597213208) (lf 11611185315) (lf 11611185315)) (node (lf 14564335813) (lf 8486457137089800208438) (lf 14564335813) (lf 14564335813)) (node (lf 9003074085041039229092) (lf 1130512368053829652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 8560262117887677497380) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 8560289142783976652842) (lf 1335429)) (node (lf 10847144912192639614982) (lf 8043591149838238384156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 8412724203990356328502) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143297191) (lf 1130491477735243802) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 3457381) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 8486529180390187106332) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929839) (lf 1130512370872401982) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 18143619768341) (lf 6862891440528599253016) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 8634085127377715462188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 8412697199984778100822) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 8560289124092278980616) (lf 2023543) (lf 2023543))) (node (node (lf 87971467526284) (lf 8855355973274968883224) (lf 87971467526284) (lf 87971467526284)) (node (lf 1613893) (lf 8412724202890844700724) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479638) (lf 9150666053121420951658) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2105569) (lf 8560036930209727168534) (lf 2105569) (lf 2105569)))) (node (node (node (lf 9463472261) (lf 3309881) (lf 8560289153779092930622) (lf 9463472261)) (node (lf 15637717129) (lf 9150404801462079504412) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921925) (lf 9150639002936354357302) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789404901) (lf 1130496975696117792) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (node (lf 1450157) (lf 7822230229749414133804) (lf 1450157) (lf 1450157)) (node (lf 119311307530389) (lf 8855446073854818779212) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654084813034) (lf 1130525565817438282) (lf 139654084813034) (lf 139654084813034))) (node (node (lf 84628054144109948558278664) (lf 7895981166252251250712) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105015911276715) (lf 8043600170231632674868) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 9150621006130030886998) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 8559955859918876213260) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297089471455658008) (lf 8634040080386325397528) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 15369543813) (lf 9150639001836842729524) (lf 15369543813) (lf 15369543813)) (node (lf 1153045214564843680) (lf 1130525561388253192) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260681) (lf 8560226081394077073430) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9739988966106397196292) (lf 3342661) (lf 8191327260602071187536) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 8486421093999130017820) (lf 102815948431523) (lf 102815948431523)) (node (lf 936861435992506508) (lf 8634031091878768312378) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712081641) (lf 1130514568150859812) (lf 16712081641) (lf 16712081641))) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 7822257251347178405932) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215052822) (lf 8855401042256591503444) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132506789224625) (lf 7969660047360073564168) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 8412526029114077249560) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564859) (lf 7896125296833490157620) (lf 1564859) (lf 1564859)) (node (lf 794715) (lf 8855473103149164445786) (lf 794715) (lf 794715)) (node (lf 1153058410180968664) (lf 8191327223218675843084) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 12013838499) (lf 9371954879332323426328) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 8043699250522946633782) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 1130517865075179532) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 8191237162221244547104) (lf 3195157) (lf 3195157)))) (node (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 8412679153700431380508) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192781) (lf 9371954898024021098554) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224435015574619766954) (lf 1130511270018580522) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7822230220957885309060) (lf 918820090991050759) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228309031) (lf 8634031084182186917932) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 8486529211176512684116) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 7453232278088559411208) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 9150404799263056248856) (lf 1286173) (lf 1286173)) (node (lf 17181311136) (lf 9150539922645040398388) (lf 17181311136) (lf 17181311136)) (node (lf 69825364451407) (lf 9150621011627589025888) (lf 69825364451407) (lf 69825364451407)) (node (lf 1720444884026638398) (lf 8191327227616722354196) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 125906229436579) (lf 6641602571436743295004) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564237449) (lf 9371900852629469298742) (lf 14564237449) (lf 14564237449)) (node (lf 1892455) (lf 1130534358286712852) (lf 1892455) (lf 1892455)) (node (lf 3293473) (lf 7969849215037097885734) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 8191327237512327004198) (lf 155653)) (node (lf 15369412773) (lf 8043555121041219354652) (lf 15369412773) (lf 15369412773)) (node (lf 15638143113) (lf 8634040096878999814198) (lf 15638143113) (lf 15638143113)) (node (lf 108203214782563847118798918) (lf 1130496975025029142) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112160656171140) (lf 3424599) (lf 112160656171140) (lf 112160656171140)) (node (lf 97318390243469) (lf 8486484144393913319452) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206733) (lf 8855473085556978401338) (lf 15101206733) (lf 15101206733)) (node (lf 15906726061) (lf 1130525563669954602) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256777044238889312262) (lf 819749693805658123) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 93696104730988573316399126) (lf 8265105209906579554348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 8634112170965712289876) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056419) (lf 7674611221371986198536) (lf 2056419) (lf 2056419))) (node (node (lf 1946378261) (lf 8264979098121896673304) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 8634040095779488186420) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357382577635406) (lf 9150666047623862812768) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 9445881521099733975230) (lf 6125039690877872898070) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 106663500726404) (lf 3309873) (lf 7969930285327948841008) (lf 106663500726404)) (node (lf 15503646887) (lf 8855247889082935050268) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 9371954895824997842998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076843046387410583718) (lf 1130507970409906202) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3424615) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 8855473069064303984668) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 1130531062570352702) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48930482233367) (lf 8264843990133075312664) (lf 48930482233367) (lf 48930482233367)) (node (lf 171527438237720) (lf 8634103141776224976940) (lf 171527438237720) (lf 171527438237720)) (node (lf 15101272277) (lf 9371927891819419615318) (lf 15101272277) (lf 15101272277)) (node (lf 8523800679) (lf 6051198665889813790732) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269911) (lf 8265096191712208519192) (lf 1269911) (lf 1269911)) (node (lf 13758931139) (lf 9371954894725486215220) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 1130488177992351752) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227907) (lf 7969849206241004863510) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 8781695121958818873412) (lf 13221601413)) (node (lf 127555161342088) (lf 8264979100320919928860) (lf 127555161342088) (lf 127555161342088)) (node (lf 5167996941) (lf 7822338323837052616762) (lf 5167996941) (lf 5167996941)) (node (lf 16175145191) (lf 1130514567882424352) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8855247897879028072492) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 9150611993433217990732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129856913457) (lf 1130534362313244752) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307817394325) (lf 8633850929201975492632) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126002723126591642) (lf 8855256909476329340980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 52232909905947) (lf 8486511200076538052698) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372063017957162926262) (lf 7969669056758351577100) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1843361) (lf 8412697165899917639704) (lf 1843361) (lf 1843361)) (node (lf 8412670172895966150788) (lf 7527109351664846848054) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 1130485979237498892) (lf 7181492323) (lf 7181492323)) (node (lf 3244301) (lf 8560289131788860375062) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122437) (lf 3293511) (lf 8560289168072744091736) (lf 1122437)) (node (lf 128654404575394) (lf 7896161312436369653788) (lf 128654404575394) (lf 128654404575394)) (node (lf 5436465223) (lf 9371909862027747311674) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545429098570) (lf 1130500274633703462) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117108257235077) (lf 3187075) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187605) (lf 7822338316140471222316) (lf 3557187605) (lf 3557187605)) (node (lf 122609976631495) (lf 8486484175180238897236) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445818464107209818288) (lf 7969669054559328321544) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404369013426299748362) (lf 9371756720948718764056) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200551866551) (lf 8633995059783214399540) (lf 140200551866551) (lf 140200551866551)) (node (lf 794701) (lf 9371999951612480929882) (lf 794701) (lf 794701)) (node (lf 2105595) (lf 5903633724897170210836) (lf 2105595) (lf 2105595))) (node (node (lf 12013887651) (lf 9371972893730832941080) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 8855355989767643299894) (lf 13356277897) (lf 13356277897)) (node (lf 1603336999258325028) (lf 1130491477332590612) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326231) (lf 8781695102167609573408) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 8781650069469870669862) (lf 286731)) (node (lf 125905692565637) (lf 9150359765465805717532) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874094915720) (lf 8265123229802647207990) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407277777063) (lf 1130512368188047382) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (node (lf 1062946280693907620) (lf 9371927859933582409756) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131956429430988) (lf 9371999934020294885434) (lf 131956429430988) (lf 131956429430988)) (node (lf 15906676941) (lf 1130512369932877872) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282175639) (lf 1116991671687872519) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322647) (lf 8412697176895033917484) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438565912) (lf 8855491114249139077204) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1859763) (lf 7674728314962298044424) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 7822338305145354944536) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 8265123228703135580212) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862871) (lf 9371981942711529554020) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249067233) (lf 8560009908611962896406) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 8781623053369664536624) (lf 2483101701)) (node (lf 11208532105) (lf 7822239228152575868956) (lf 11208532105) (lf 11208532105)) (node (lf 129207314768067) (lf 9150611981338590085174) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454243941) (lf 1130517866014703642) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1543675923) (lf 3309929) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 9150638988642703196188) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933445) (lf 8634058123372137234508) (lf 5704933445) (lf 5704933445)) (node (lf 132507192090855) (lf 1130514570432561222) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 2214797333) (lf 8855139800492854706200) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 9150638997438796218412) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 8855446079352376918102) (lf 14564368537) (lf 14564368537)) (node (lf 7986798647) (lf 7010429357724455305228) (lf 7986798647) (lf 7986798647))) (node (node (lf 1826967) (lf 8855392002071987912728) (lf 1826967) (lf 1826967)) (node (lf 125907840311491) (lf 9150611980239078457396) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 1130496974085505032) (lf 53332287299617) (lf 53332287299617)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3277119) (lf 8560289158177139441734) (lf 7231862348606289805445)) (node (lf 58827026571307) (lf 9150422815860589019164) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323595) (lf 8633995063081749282874) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908967) (lf 1130531060557086752) (lf 1908967) (lf 1908967))) (node (node (lf 46732801187861) (lf 3539313) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 8043600165833586163756) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 9371981929517390020684) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657386792662138928) (lf 1130534363923857512) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 972865490711134356) (lf 6715425574329711493144) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216705583) (lf 8264979113515059462196) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610245001371) (lf 9371954915616207143002) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121032793) (lf 8560027917512914272268) (lf 8121032793) (lf 8121032793))) (node (node (lf 15100813465) (lf 9150566928849641881624) (lf 15100813465) (lf 15100813465)) (node (lf 12027736546106338197510) (lf 8264979114614571089974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 1130494775330652172) (lf 15369789603) (lf 15369789603)) (node (lf 3162383) (lf 8560262112390119358490) (lf 3162383) (lf 3162383)))) (node (node (node (lf 352267) (lf 3244363) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 8855419042361449857082) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245291) (lf 1130514568285077542) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751396) (lf 8855355984270085161004) (lf 134152566751396) (lf 134152566751396)) (node (lf 8191327264458147414166) (lf 9371927890719907987540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 7896026202248525037592) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248542897) (lf 7896161325630509187124) (lf 17248542897) (lf 17248542897)) (node (lf 630813) (lf 8486529217773582450784) (lf 630813) (lf 630813)) (node (lf 2007277) (lf 7969714097152671875092) (lf 2007277) (lf 2007277))) (node (node (lf 55528894341157) (lf 9371981900930087698456) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143175) (lf 8043735279319965663286) (lf 15638143175) (lf 15638143175)) (node (lf 128108474179749) (lf 1130500273425743892) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195163) (lf 8560081973902582349860) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 8191327239711350259754) (lf 548899)) (node (lf 56628540203047) (lf 7527082315773431414812) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 8855419040162426601526) (lf 50033081294923) (lf 50033081294923)) (node (lf 127008828350631) (lf 1130525562327777302) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9961593105863934033926) (lf 3375461) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3288719403) (lf 8855446047466539712540) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 8486457149184428113996) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 1130531061630828592) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 6346382606463792283672) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161174) (lf 9150566939844758159404) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 9372026969911710318676) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007269) (lf 8191327221019652587528) (lf 2007269) (lf 2007269))) (node (node (lf 87971467575444) (lf 8412634115505134338072) (lf 87971467575444) (lf 87971467575444)) (node (lf 14161633475) (lf 8855419039062914973748) (lf 14161633475) (lf 14161633475)) (node (lf 14967070935) (lf 9150639029324633423974) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 8781388851895389683734) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 8781587032269226901566) (lf 2483200005)) (node (lf 15637733513) (lf 8486322014807327686684) (lf 15637733513) (lf 15637733513)) (node (lf 1053962173263995074) (lf 9150620988537844842550) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1621357445551800420) (lf 1130534358689366042) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10403094675) (lf 3441003) (lf 10403094675) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 9372062967922403770396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 8412724216084984234060) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788374758) (lf 1130534361642156102) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 48930482233353) (lf 6715389545532692463640) (lf 48930482233353) (lf 48930482233353)) (node (lf 1414164371814629402) (lf 7527091336166825705524) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136904298930329) (lf 9150611998930776129622) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130775) (lf 7674512144379207122956) (lf 16712130775) (lf 16712130775))) (node (node (lf 53328528777241) (lf 8265105198911463276568) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758931077) (lf 9150620987438333214772) (lf 13758931077) (lf 13758931077)) (node (lf 1153045214564909264) (lf 1130514566271811592) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178761) (lf 7969885235038023893014) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3178821) (lf 8560289160376162697290) (lf 581639)) (node (lf 90068884478223274941366282) (lf 8043699236229295472668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 8265096210403906191418) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016101) (lf 1130500274499485732) (lf 16712016101) (lf 16712016101))) (node (node (lf 117108257235091) (lf 3506547) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550856883) (lf 8855256905078282829868) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 8412679184486756958292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192074417) (lf 7674476113383164837896) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 7896017195049270280216) (lf 1269787) (lf 1269787)) (node (lf 1432213954964668462) (lf 9150422829054728552500) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1126021967331803290) (lf 9150612001129799385178) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153058410315284712) (lf 8560081960708442816524) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2886000675) (lf 8634085116382599184408) (lf 2886000675) (lf 2886000675)) (node (lf 14430036163) (lf 9150422830154240180278) (lf 14430036163) (lf 14430036163)) (node (lf 15772442819) (lf 1130511268005314572) (lf 15772442819) (lf 15772442819)) (node (lf 3293455) (lf 8781415878990712094752) (lf 3293455) (lf 3293455)))) (node (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 9371900838335818137628) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 8486511182484352008250) (lf 7449862223) (lf 7449862223)) (node (lf 9224444023324234498250) (lf 1130534359494672422) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7822230220957885309074) (lf 3506559) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8855446078252865290324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 8560009900915381501960) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 8486322012608304431128) (lf 14698373275) (lf 14698373275)) (node (lf 17181425840) (lf 8486457135990288580660) (lf 17181425840) (lf 17181425840)) (node (lf 69825498701911) (lf 9371972933313251541088) (lf 69825498701911) (lf 69825498701911)) (node (lf 1720444884563640414) (lf 7674755343157132083220) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12148056227) (lf 9150666008041444212760) (lf 12148056227) (lf 12148056227)) (node (lf 15638077637) (lf 8634031089679745056822) (lf 15638077637) (lf 15638077637)) (node (lf 9003056068993060733092) (lf 1130514567077117972) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211553) (lf 8781623046772594769956) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 8781650071668893925418) (lf 1597573)) (node (lf 10847144912193109417990) (lf 8264952078723155656732) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 8486511180285328752694) (lf 58829979607107) (lf 58829979607107)) (node (lf 135805189808295) (lf 1130493676758532122) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 3506533) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8634103132980131954716) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 9371900864724097204300) (lf 14295916739) (lf 14295916739)) (node (lf 69826572574823) (lf 1130514569895690302) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13745439023113) (lf 7526974227183351070744) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421721) (lf 8855446056262632734764) (lf 3691421721) (lf 3691421721)) (node (lf 123709622509721) (lf 8486484176279750525014) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523817079) (lf 8781695088973470040072) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319067) (lf 9150503878454858579992) (lf 1319067) (lf 1319067)) (node (lf 55531042086981) (lf 8486511179185817124916) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 9372063010803357253738) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 8781397859094644441110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8781650082664010203198) (lf 10000343173)) (node (lf 15637815433) (lf 7527109337371195686940) (lf 15637815433) (lf 15637815433)) (node (lf 5436448843) (lf 9371999931821271629878) (lf 5436448843) (lf 5436448843)) (node (lf 136904835916005) (lf 1130500274231050272) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 7896017206044386557996) (lf 16174686381) (lf 16174686381)) (node (lf 119311307415701) (lf 9150593979034708475980) (lf 119311307415701) (lf 119311307415701)) (node (lf 139654084813030) (lf 1130531063375659082) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 88520954929301) (lf 8043555118842196099096) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911211163) (lf 8264961099116549947444) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087635) (lf 9371981935014948159574) (lf 6376087635) (lf 6376087635)) (node (lf 17114783927) (lf 8781316788803793485836) (lf 17114783927) (lf 17114783927))) (node (node (lf 1297089471455625232) (lf 8855401009271242670104) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125908377247941) (lf 9371999930721760002100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214162190496) (lf 1130531058946473992) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3293449) (lf 8781587010278994346006) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188959098322862084) (lf 3162439) (lf 8560262142076933308496) (lf 1188959098322862084)) (node (lf 129204227498147) (lf 8633995046589074866204) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062963875027697804) (lf 8855392020763685584954) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1974505) (lf 1130525563267301412) (lf 1974505) (lf 1974505))) (node (node (lf 86321931657349) (lf 3424633) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824083) (lf 8043618180232095678508) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 9150548947436481200212) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419117745) (lf 5903633718300100444168) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738707987) (lf 8486313005409049673752) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325179) (lf 8043699249423435006004) (lf 17114325179) (lf 17114325179)) (node (lf 745557) (lf 9150621008329054142554) (lf 745557) (lf 745557)) (node (lf 2089211) (lf 8560262104693537964044) (lf 2089211) (lf 2089211))) (node (node (lf 15235063971) (lf 8486529178191163850776) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121538) (lf 8265060179407863906358) (lf 126458200121538) (lf 126458200121538)) (node (lf 55531981545509) (lf 1130525561656688652) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162391) (lf 8191327234213792120864) (lf 3162391) (lf 3162391)))) (node (node (node (lf 112710479093893) (lf 3473749) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510409228) (lf 9150548916650155622428) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192721) (lf 8486529196882861523002) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224444022773874507946) (lf 1130512369530224682) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1237015) (lf 918820090991050763) (lf 1237015) (lf 1237015)) (node (lf 4228309015) (lf 8855392013067104190508) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 8634103163766457532500) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056439) (lf 7969741112153366380552) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236565) (lf 9371765728147973521432) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 9371900851529957670964) (lf 1597507) (lf 1597507)) (node (lf 69825364418639) (lf 9371981940512506298464) (lf 69825364418639) (lf 69825364418639)) (node (lf 140204310388927) (lf 8560262109091584475156) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12148121765) (lf 6715389547731715719196) (lf 12148121765) (lf 12148121765)) (node (lf 15637979273) (lf 8043744286519220420662) (lf 15637979273) (lf 15637979273)) (node (lf 61029942616135) (lf 1130488178931875862) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195173) (lf 8191210143922015158310) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 8560262118987189125158) (lf 286725)) (node (lf 15369281669) (lf 8264916049926136627228) (lf 15369281669) (lf 15369281669)) (node (lf 1044953874766020804) (lf 8855401025763917086774) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 108203214782563847118798886) (lf 1130500273559961622) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112161729912964) (lf 3490135) (lf 112161729912964) (lf 112161729912964)) (node (lf 130304007577741) (lf 8634058096983858167836) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948557) (lf 9150620990736868098106) (lf 16174948557) (lf 16174948557)) (node (lf 16175177957) (lf 1130531061228175402) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777044238822162438) (lf 981879282806915079) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841239) (lf 8634040091381441675308) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332377) (lf 8855473099850629562452) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056403) (lf 7969759126551875895304) (lf 2056403) (lf 2056403))) (node (node (lf 1946378253) (lf 8633913979596758794264) (lf 1946378253) (lf 1946378253)) (node (lf 13356277955) (lf 8855401024664405458996) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195735) (lf 9372026976508780085344) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881521099197104318) (lf 7305631311597431685142) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1089541) (lf 3326257) (lf 8191291214212866113584) (lf 1089541)) (node (lf 127005875298467) (lf 9150395794262824747036) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 8486529194683838267446) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266164902) (lf 1130511268944838682) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436088337) (lf 3457383) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 9150620974244193681436) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 8265123241897275113548) (lf 14698569923) (lf 14698569923)) (node (lf 110620845065368920025317422) (lf 1130534361105285182) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910025) (lf 8412417942723020161048) (lf 1677910025) (lf 1677910025)) (node (lf 171531867439156) (lf 8634112148975479734316) (lf 171531867439156) (lf 171531867439156)) (node (lf 136904298930389) (lf 8412724221582542372950) (lf 136904298930389) (lf 136904298930389)) (node (lf 8523800663) (lf 6124985642184786214924) (lf 8523800663) (lf 8523800663))) (node (node (lf 1564827) (lf 8412670144302153367576) (lf 1564827) (lf 1564827)) (node (lf 14295802051) (lf 8486529193584326639668) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 1130491476527284232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3252619) (lf 8191210135125922136086) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3162431) (lf 7969930297422576746566) (lf 11074183301)) (node (lf 127555161325704) (lf 8412553052910864777244) (lf 127555161325704) (lf 127555161325704)) (node (lf 5436448837) (lf 8043699252721969889338) (lf 5436448837) (lf 5436448837)) (node (lf 16175145191) (lf 1130517866417356832) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 9150395803058917769260) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070629994644) (lf 9371972922318135263308) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 62129856716849) (lf 1130525566756962392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119307817394313) (lf 8855211858086892765208) (lf 119307817394313) (lf 119307817394313)) (node (lf 1564735) (lf 9150404814656219037748) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 8634085152666482901082) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 8559964867118130970636) (lf 2039929) (lf 2039929))) (node (node (lf 10805813401) (lf 8486484142194890063896) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 7822257256844736544822) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 1130488178260787212) (lf 15504023779) (lf 15504023779)) (node (lf 3260685) (lf 8781650060673777647638) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253513) (lf 3342663) (lf 8781650096957661364312) (lf 1253513)) (node (lf 128655344107691) (lf 8043735265026314502172) (lf 128655344107691) (lf 128655344107691)) (node (lf 6376005711) (lf 8265123232001670463546) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098538) (lf 1130507971215212582) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117110136316053) (lf 3219847) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557072917) (lf 8043699245025388494892) (lf 3557072917) (lf 3557072917)) (node (lf 118211661586583) (lf 8634058127770183745620) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818464106941382832) (lf 8191029983444245594120) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10537361555) (lf 6863008534118911098904) (lf 10537361555) (lf 10537361555)) (node (lf 17114325179) (lf 8855355988668131672116) (lf 17114325179) (lf 17114325179)) (node (lf 794653) (lf 9150666044325327929434) (lf 794653) (lf 794653)) (node (lf 2056429) (lf 7969669061156398088212) (lf 2056429) (lf 2056429))) (node (node (lf 15235113123) (lf 8634112137980363456536) (lf 15235113123) (lf 15235113123)) (node (lf 14564335815) (lf 9150503894947532996662) (lf 14564335815) (lf 14564335815)) (node (lf 1603338648727093284) (lf 1130493676355878932) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375385) (lf 7969759141945038684196) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548875) (lf 3244331) (lf 8781695105466144456742) (lf 548875)) (node (lf 125906229436549) (lf 9371720694350722990108) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044953874766020744) (lf 8412697182392592056374) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 128108608413863) (lf 1130514567211335702) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 1062946280693907596) (lf 8412724189696705167388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 8043735291414593568844) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 1130514568956166192) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429659287) (lf 1116991671687872523) (lf 14429659287) (lf 14429659287)) (node (lf 135801968320663) (lf 8486484153190006341676) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449987498008) (lf 9150639019429028773972) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1728691) (lf 8781541966586139164680) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 7896125281440327368728) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 8412697181293080428596) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 9371999957110039068772) (lf 15101321431) (lf 15101321431)) (node (lf 2105599) (lf 6493992586751244533782) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 8560289146082511536176) (lf 4630585349)) (node (lf 15637733541) (lf 8043600157037493141532) (lf 15637733541) (lf 15637733541)) (node (lf 119860459299010) (lf 9371972910223507357750) (lf 119860459299010) (lf 119860459299010)) (node (lf 66527500755045) (lf 1130522264061280282) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812111379) (lf 3342697) (lf 1812111379) (lf 1812111379)) (node (lf 1369121227842879504) (lf 9371999917527620468764) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5704933397) (lf 8855419052257054507084) (lf 5704933397) (lf 5704933397)) (node (lf 140203907735787) (lf 1130517868967493702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677893641) (lf 9150287705672744402968) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 9371999926323713490988) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026649) (lf 9150593984532266614870) (lf 136903762026649) (lf 136903762026649)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 1827007) (lf 9150539907251877609496) (lf 1827007) (lf 1827007)) (node (lf 125908377182403) (lf 9371972909123995729972) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738332016672) (lf 1130500272620437512) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3350935) (lf 7674728322658879438870) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3309887) (lf 8781695123058330501190) (lf 73735)) (node (lf 58827831877675) (lf 9371783744745506291740) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 8855355991966666555450) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145189) (lf 1130534359092019232) (lf 16175145189) (lf 16175145189))) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 8264961094718503436332) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 9150666036628746534988) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657386792661942320) (lf 5460866824533992112136) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 972861642219094152) (lf 6862999526919656341528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216672815) (lf 8486340042399976734772) (lf 69823216672815) (lf 69823216672815)) (node (lf 120410684874907) (lf 8486529214475047567450) (lf 120410684874907) (lf 120410684874907)) (node (lf 1693419988264484952) (lf 7969759128750899150860) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1335331) (lf 9371927857734559154200) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 8486340043499488362550) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772475619) (lf 1130496974353940492) (lf 15772475619) (lf 15772475619)) (node (lf 3211535) (lf 8781623041275036631066) (lf 3211535) (lf 3211535)))) (node (node (node (lf 614411) (lf 3260747) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 8634031075386093895708) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9150566947541339553850) (lf 7449731147) (lf 7449731147)) (node (lf 131407411962027) (lf 1130517866820010022) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 117110136283269) (lf 3408255) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751380) (lf 9150503889449974857772) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 8412724220483030745172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 6051252706886319079432) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 8043600154838469885976) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248542881) (lf 8043735278220454035508) (lf 17248542881) (lf 17248542881)) (node (lf 1826911) (lf 8634103170363527299168) (lf 1826911) (lf 1826911)) (node (lf 140754267570412) (lf 8191075026037589147668) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 55528357404677) (lf 8855491081263790243864) (lf 55528357404677) (lf 55528357404677)) (node (lf 14564253833) (lf 8265096208204882935862) (lf 14564253833) (lf 14564253833)) (node (lf 130307497435301) (lf 1130507970007253012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244315) (lf 7969849213937586257956) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 8560262121186212380714) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 7822230220953321111580) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50032947060803) (lf 9150566945342316298294) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941383) (lf 1130531059885998102) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1140957193) (lf 3391845) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 9150593952646429409308) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 8634031101774372962380) (lf 5839151171) (lf 5839151171)) (node (lf 62129856929895) (lf 1130534360165761072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963870386017198226) (lf 6641530511643681980440) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1107986125593821334) (lf 9371927868729675431980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 9372062998708729348180) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007253) (lf 8560262102494514708488) (lf 2007253) (lf 2007253))) (node (node (lf 87971467575436) (lf 8486421091800106762264) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235375299) (lf 9150566944242804670516) (lf 15235375299) (lf 15235375299)) (node (lf 17114587355) (lf 9150666050922397696102) (lf 17114587355) (lf 17114587355)) (node (lf 17248952545) (lf 7969741119849947774998) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3227961) (lf 8560262132181328658494) (lf 4630683653)) (node (lf 11879620745) (lf 8633895967397272535068) (lf 11879620745) (lf 11879620745)) (node (lf 128657491845314) (lf 9371981917422762115126) (lf 128657491845314) (lf 128657491845314)) (node (lf 1621361843598311524) (lf 1130493677161185312) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12013707411) (lf 3457387) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660497424) (lf 6715425585324827770924) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 5704818709) (lf 8486511192379956658252) (lf 5704818709) (lf 5704818709)) (node (lf 1144046262788374758) (lf 1130517869235929162) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5972959257) (lf 7527046284777389129752) (lf 5972959257) (lf 5972959257)) (node (lf 1414164371814563866) (lf 7822239241346715402292) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711884953) (lf 9371972927815693402198) (lf 16711884953) (lf 16711884953)) (node (lf 16712130743) (lf 7969660049559096819724) (lf 16712130743) (lf 16712130743))) (node (node (lf 1297054836503805968) (lf 8412679151501408124952) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 15369674949) (lf 9371981916323250487348) (lf 15369674949) (lf 15369674949)) (node (lf 1013431976446263456) (lf 1130517864806744072) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 8560181045397803286550) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3195205) (lf 8781650089261079969866) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 8265060165114212745244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 8412670162993851039802) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908965) (lf 1130507971080994852) (lf 1908965) (lf 1908965))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 9150404810258172526636) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 8486466160781729382484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507191877809) (lf 5534689829625983565832) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 32437539397651) (lf 8043591147639215128600) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732696719070832541742) (lf 9371783757939645825076) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1126020317460381850) (lf 9371972930014716657754) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153058410315284696) (lf 8781532961585907662860) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11208532131) (lf 8855446045267516456984) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 9371783759039157452854) (lf 15503777987) (lf 15503777987)) (node (lf 15772442787) (lf 1130512367516958732) (lf 15772442787) (lf 15772442787)) (node (lf 3326223) (lf 7674728328156437577760) (lf 3326223) (lf 3326223)))) (node (node (node (lf 81000833945388945089052676) (lf 3244369) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 8043744272225569259548) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 8855446063959214129210) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234498218) (lf 1130500274902138922) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7822230218758660702340) (lf 3539327) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691405351) (lf 8412670155297269645356) (lf 3691405351) (lf 3691405351)) (node (lf 1777753) (lf 9150593983432754987092) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 6272640657369000624136) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 8633895965198249279512) (lf 120409073868947) (lf 120409073868947)) (node (lf 17181425824) (lf 8634031088580233429044) (lf 17181425824) (lf 17181425824)) (node (lf 69825498701903) (lf 8634112177562782056544) (lf 69825498701903) (lf 69825498701903)) (node (lf 1720444884563640382) (lf 7969930269934786052116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15369281699) (lf 9372026936926361485336) (lf 15369281699) (lf 15369281699)) (node (lf 14027366537) (lf 8855392018564662329398) (lf 14027366537) (lf 14027366537)) (node (lf 9003074083391570215076) (lf 1130517865612050452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 8781695104366632828964) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 8781695107665167712298) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8412526031313100505116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 8634085132875273601078) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394310) (lf 1130494776270176282) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731785) (lf 3539301) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8855464061865049227292) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 8043744298613848326220) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574799) (lf 1130517868430622782) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1677910037) (lf 7822122132363240767512) (lf 1677910037) (lf 1677910037)) (node (lf 8120623157) (lf 9150593961442522431532) (lf 8120623157) (lf 8120623157)) (node (lf 16711885015) (lf 8634058128869695373398) (lf 16711885015) (lf 16711885015)) (node (lf 8121147495) (lf 5534689831825006821388) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319063) (lf 9371864807339775852568) (lf 1319063) (lf 1319063)) (node (lf 11953868503918561476612) (lf 8634085131775761973300) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6510338137) (lf 9372063014101892137072) (lf 6510338137) (lf 6510338137)) (node (lf 3187075) (lf 7969786155846221561878) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 8191291225207982391364) (lf 11074084997)) (node (lf 96768164659336) (lf 7822257242551085383708) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 9150666024534118629430) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257893) (lf 1130507970812559392) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161207443) (lf 3309935) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 8043591158634331406380) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070630109380) (lf 9371954907919625748556) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139654017663206) (lf 1130534361910591562) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 119307280507029) (lf 8264916047727113371672) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126004372998078634) (lf 8412535051706494795828) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087627) (lf 9150666042126304673878) (lf 6376087627) (lf 6376087627)) (node (lf 16577781975) (lf 7231799293808627335180) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805813401) (lf 9150548914451132366872) (lf 10805813401) (lf 10805813401)) (node (lf 117111747289221) (lf 9150666023434607001652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 1130534357481406472) (lf 1859683) (lf 1859683)) (node (lf 3326217) (lf 8191327228716233981974) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188963496369373188) (lf 3211591) (lf 8781623070961850581072) (lf 1188963496369373188)) (node (lf 129205167038635) (lf 8855355975473992138780) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062962225558880396) (lf 9150539925943575281722) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040041) (lf 1130531060825522212) (lf 2040041) (lf 2040041))) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 6863008549520194945170) (lf 8264979109117012951084) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 9371909876321398472788) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445818464107210014928) (lf 6051207670890045292552) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10404224881745549475850) (lf 8633886957998994522136) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1564855) (lf 8265060178308352278580) (lf 1564855) (lf 1564855)) (node (lf 745549) (lf 9371981937213971415130) (lf 745549) (lf 745549)) (node (lf 2056427) (lf 8560289126291302236172) (lf 2056427) (lf 2056427))) (node (node (lf 11476983971) (lf 8634103130781108699160) (lf 11476983971) (lf 11476983971)) (node (lf 14027382981) (lf 8412634131997808754742) (lf 14027382981) (lf 14027382981)) (node (lf 57731139018789) (lf 1130534357749841932) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 8560262115688654241824) (lf 3227927) (lf 3227927)))) (node (node (node (lf 112711552835717) (lf 3490133) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 9371909845535072895004) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 8634103149472806371386) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177963) (lf 1130514568553513002) (lf 16175177963) (lf 16175177963))) (node (node (lf 47832447000599) (lf 1008892084880637959) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691307031) (lf 9150539918246993887276) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769431) (lf 8855464092651374805076) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 8191102041038283653128) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 7822257240352062128152) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 8043744285419708792884) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756520526) (lf 8855491120846208843872) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 140203773386943) (lf 8781623037976501747732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11611185285) (lf 7527046286976412385308) (lf 11611185285) (lf 11611185285)) (node (lf 15638143185) (lf 8265105215404137693238) (lf 15638143185) (lf 15638143185)) (node (lf 61029942616103) (lf 1130491477466808342) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162407) (lf 8560145025396877279270) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 8781623047872106397734) (lf 548869)) (node (lf 99517413499013) (lf 8412490002516081475612) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882010476680) (lf 9150548930943806783542) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 108203214755541699262988326) (lf 1130507970141470742) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112161730035853) (lf 3342681) (lf 112161730035853) (lf 112161730035853)) (node (lf 130303739076749) (lf 8855419025868775440412) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 9371981919621785370682) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177933) (lf 1130534359763107882) (lf 16175177933) (lf 16175177933))) (node (node (lf 100615582834835) (lf 1008905279020367879) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 9150548925446248644652) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 9150621005030519259220) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056371) (lf 7969849198544423469064) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 9150422813661565763608) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 9150548929844295155764) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 9372063005305799114848) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249067257) (lf 7969714098252183502870) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 872488965) (lf 3375413) (lf 8191327243009885143088) (lf 872488965)) (node (lf 126456052375714) (lf 9371756723147742019612) (lf 126456052375714) (lf 126456052375714)) (node (lf 129206375243971) (lf 8634103147273783115830) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870067985174806694) (lf 1130512368456482842) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 3178857) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 9371981903129110954012) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8412697194487219961932) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332299202606) (lf 1130525565414785092) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 48929945346057) (lf 8486204919017992585240) (lf 48929945346057) (lf 48929945346057)) (node (lf 171531867439128) (lf 9150620983040286703660) (lf 171531867439128) (lf 171531867439128)) (node (lf 123709622493337) (lf 8486511197877514797142) (lf 123709622493337) (lf 123709622493337)) (node (lf 8523800631) (lf 6272559594774731063308) (lf 8523800631) (lf 8523800631))) (node (node (lf 1826971) (lf 8486457120597125791768) (lf 1826971) (lf 1826971)) (node (lf 15369543875) (lf 8634103146174271488052) (lf 15369543875) (lf 15369543875)) (node (lf 53332689952801) (lf 1130493675550572552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3285391) (lf 8560145016600784257046) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3211583) (lf 8191327255104513048646) (lf 13221666949)) (node (lf 1400875) (lf 8633913981795782049820) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8265060181606887161914) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 1130522264463933472) (lf 16712016103) (lf 16712016103))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 9371756731943835041836) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 8855473095452583051340) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 1130534362850115672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 720660063086346376) (lf 9150359763266782461976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576148527) (lf 9371765743541136310324) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287405265141786) (lf 8855446081551400173658) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8121147497) (lf 8191075021639542636556) (lf 8121147497) (lf 8121147497))) (node (node (lf 123705863938201) (lf 8634058094784834912280) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687883331) (lf 7896044233139708969014) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772459235) (lf 1130491476795719692) (lf 15772459235) (lf 15772459235)) (node (lf 3293453) (lf 8781695096670051434518) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106507) (lf 3162443) (lf 8781695132953935151192) (lf 106507)) (node (lf 1053944578930204834) (lf 8265096193911231774748) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449747535) (lf 8486484160886587736122) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545428901930) (lf 1130511269750145062) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 99516339626117) (lf 3416479) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387137825643986964) (lf 8265060173910305767468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068487) (lf 8855419056655101018196) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445818463007429755056) (lf 8559964864919107715080) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550643867) (lf 7527091320773662916632) (lf 12550643867) (lf 12550643867)) (node (lf 17114325175) (lf 9150503893848021368884) (lf 17114325175) (lf 17114325175)) (node (lf 696397) (lf 9372026973210245202010) (lf 696397) (lf 696397)) (node (lf 2105589) (lf 8559964871516177481748) (lf 2105589) (lf 2105589))) (node (node (lf 8338730055520019054755) (lf 8855473066865280729112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077639) (lf 9371864823832450269238) (lf 15638077639) (lf 15638077639)) (node (lf 130307497681061) (lf 1130494775867523092) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490073) (lf 8560054952304818077732) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 7969786166841337839658) (lf 286739)) (node (lf 8412526040113556504708) (lf 6715425576528734748700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044953874766004360) (lf 8486484158687564480566) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 131407143526599) (lf 1130517865746268182) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385035) (lf 3440993) (lf 385035) (lf 385035)) (node (lf 1062944631225090188) (lf 8486511165991677591580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 8265096220299510841420) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 1130517867491098672) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782161559) (lf 1008918473160097799) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 8634058105779951190060) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 9371999948313946046548) (lf 123709622509781) (lf 123709622509781)) (node (lf 9224480056518695862450) (lf 7674755336560062316552) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86322065875085) (lf 8043699234030272217112) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 8486484157588052852788) (lf 14161600707) (lf 14161600707)) (node (lf 17114603743) (lf 9150666049822886068324) (lf 17114603743) (lf 17114603743)) (node (lf 17249018097) (lf 7969732112650693017622) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 8781650074967428808752) (lf 2483134469)) (node (lf 11879637129) (lf 8264961085922410414108) (lf 11879637129) (lf 11879637129)) (node (lf 128656552321218) (lf 8634112154473037873206) (lf 128656552321218) (lf 128656552321218)) (node (lf 66528037642343) (lf 1130525562596212762) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 3359083) (lf 1812127763) (lf 1812127763)) (node (lf 1369155862660497452) (lf 9150666010240467468316) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 5973385285) (lf 9150566957436944203852) (lf 5973385285) (lf 5973385285)) (node (lf 140203907735783) (lf 1130525565549002822) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5972893717) (lf 9371648634557661675544) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 9372062976718496792620) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950553) (lf 9371954913417183887446) (lf 16711950553) (lf 16711950553)) (node (lf 17114800375) (lf 7305577262904345001996) (lf 17114800375) (lf 17114800375))) (node (node (lf 999903581619568790) (lf 9371900836136794882072) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 14295867589) (lf 8634112153373526245428) (lf 14295867589) (lf 14295867589)) (node (lf 123710025179297) (lf 1130507969201946632) (lf 123710025179297) (lf 123710025179297)) (node (lf 3482023) (lf 8191237156723686408214) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 3350935) (lf 8191327257303536304202) (lf 188423)) (node (lf 58827831894059) (lf 7822338307344378200092) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 9371864826031473524794) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 1130494776941264932) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170915) (lf 8412535047308448284716) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 8043744303011894837332) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792259289136) (lf 7231754255613330292744) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 972865490711134344) (lf 7527082313574408159256) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1432179320012849198) (lf 8633913994989921583156) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1126021967331868874) (lf 8634103167064992415834) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141303956185305) (lf 8560054939110678544396) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2617548835) (lf 8412724187497681911832) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 8633913996089433210934) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 1130500272888872972) (lf 15504007363) (lf 15504007363)) (node (lf 3244303) (lf 8560289133987883630618) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8855392004271011168284) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 9371927876426256826426) (lf 6375989319) (lf 6375989319)) (node (lf 131407411765419) (lf 1130525563401519142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098977826827436180) (lf 7896161321232462676012) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076770979996205891734) (lf 8486511196778003169364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1666396739890462770) (lf 7969714090555602108424) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073885339) (lf 8264961083723387158552) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248428193) (lf 8265096207105371308084) (lf 17248428193) (lf 17248428193)) (node (lf 53332690034775) (lf 8855464099248444571744) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089087) (lf 7969732111551181389844) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927598900822020) (lf 9150638986443679940632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15637995657) (lf 8412670160794827784246) (lf 15637995657) (lf 15637995657)) (node (lf 9003074085041039229124) (lf 1130511268542185492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277083) (lf 8191327236412815376420) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 8781623050071129653290) (lf 1204357)) (node (lf 10847144907794593103878) (lf 7896017197248293535772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 9371927874227233570870) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805726941351) (lf 1130534358420930582) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 3424613) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 9371954881531346681884) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 8855392030659290234956) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574827) (lf 1130511271360757822) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1253401) (lf 6715317487938654404632) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 8412724198492798189612) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272279) (lf 8265123247394833252438) (lf 15101272279) (lf 15101272279)) (node (lf 2007221) (lf 8781623031379431981064) (lf 2007221) (lf 2007221))) (node (node (lf 86321998758028) (lf 8633995044390051610648) (lf 86321998758028) (lf 86321998758028)) (node (lf 8338874188302428700867) (lf 9371927873127721943092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587351) (lf 9372063008604333998182) (lf 17114587351) (lf 17114587351)) (node (lf 2105585) (lf 8191102048734865047574) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 8781623061066245931070) (lf 4630814725)) (node (lf 15637815461) (lf 8855256896282189807644) (lf 15637815461) (lf 15637815461)) (node (lf 1679437) (lf 8855491097756464660534) (lf 1679437) (lf 1679437)) (node (lf 1621361844068098150) (lf 1130494776672829472) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14161191059) (lf 3539307) (lf 14161191059) (lf 14161191059)) (node (lf 1369155862660481040) (lf 7527082324569524437036) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12544182333624451366932) (lf 8634085144969901506636) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 131957436268774) (lf 1130522267282505802) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 5972893705) (lf 7822194189957278826520) (lf 5972893705) (lf 5972893705)) (node (lf 1414162721943142426) (lf 7896026217641687826484) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9150593986187843240088) (lf 8634112172065223917654) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17114783975) (lf 8191020978444014092300) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625756950164750401552) (lf 8486466127796380549144) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14295801989) (lf 8855491096656953032756) (lf 14295801989) (lf 14295801989)) (node (lf 1153045214564909216) (lf 1130522262853320712) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227913) (lf 7674755344256643710998) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 8781695125257353756746) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 8412634117704157593628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027697860) (lf 8486457139288823463994) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712081641) (lf 1130512369127571492) (lf 16712081641) (lf 16712081641))) (node (node (lf 117108525670547) (lf 3375481) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 9371765739143089799212) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 8634040113371674230868) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057660081) (lf 5903624711100845686792) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029725442067) (lf 8264952076524132401176) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819325111) (lf 7822338320538517733428) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 8634112174264247173210) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933528) (lf 7969930265536739541004) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11476967587) (lf 9150593950447406153752) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 7822338321638029361206) (lf 15503909063) (lf 15503909063)) (node (lf 8634112179769926238370) (lf 1130514566540247052) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178773) (lf 7969876233336327274528) (lf 3178773) (lf 3178773)))) (node (node (node (lf 81000834017446539126980612) (lf 3342673) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 8265105201110486532124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192783) (lf 9150593969139103825978) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224444023324234301610) (lf 1130507971483648042) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230220957683957892) (lf 918817891967762439) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405335) (lf 8486457131592242069548) (lf 3691405335) (lf 3691405335)) (node (lf 53332287348821) (lf 9371954912317672259668) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007251) (lf 7305658325498614562824) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 8855256894083166552088) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 140750240481440) (lf 8855392017465150701620) (lf 140750240481440) (lf 140750240481440)) (node (lf 69825364451415) (lf 8855473106447699329120) (lf 69825364451415) (lf 69825364451415)) (node (lf 1720444884563509310) (lf 8191291198819703324692) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 125905692565667) (lf 9372062965723380514840) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143173) (lf 9150539923744552026166) (lf 15638143173) (lf 15638143173)) (node (lf 9003074085041038983332) (lf 1130525562193559572) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277089) (lf 7969786164642314584102) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 8560172052492199690288) (lf 1597587)) (node (lf 12282290339) (lf 8486313007608072929308) (lf 12282290339) (lf 12282290339)) (node (lf 99740291179273090748661770) (lf 8855446061760190873654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394278) (lf 1130496975293464602) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473609) (lf 3359079) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 9150611967044938924060) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 8265105227498765598796) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324327) (lf 1130522266477199422) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 18143619768329) (lf 7895909108658213191704) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120623129) (lf 9371954890327439704108) (lf 8120623129) (lf 8120623129)) (node (lf 14564384921) (lf 8855419057754612645974) (lf 14564384921) (lf 14564384921)) (node (lf 8121147479) (lf 5682263784414951669772) (lf 8121147479) (lf 8121147479))) (node (node (lf 1564833) (lf 7896161310237346398232) (lf 1564833) (lf 1564833)) (node (lf 11953940561512599404548) (lf 8855446060660679245876) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338129) (lf 1130480481410842632) (lf 6510338129) (lf 6510338129)) (node (lf 3195139) (lf 8560081966206000955414) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 8191327254005001420868) (lf 10000375941)) (node (lf 127555161342116) (lf 7896044218846057807900) (lf 127555161342116) (lf 127555161342116)) (node (lf 5167996997) (lf 9372026953419035902006) (lf 5167996997) (lf 5167996997)) (node (lf 15638257893) (lf 1130511269347491872) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (node (lf 1974449) (lf 8264952087519248678956) (lf 1974449) (lf 1974449)) (node (lf 1098997070630109332) (lf 8486529206778466173004) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1974385) (lf 1130525566220091472) (lf 1974385) (lf 1974385))) (node (node (lf 119307817394327) (lf 8412490000317058220056) (lf 119307817394327) (lf 119307817394327)) (node (lf 1126004372998078618) (lf 8486322028001467220020) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376087579) (lf 9372026971011221946454) (lf 6376087579) (lf 6376087579)) (node (lf 16577781943) (lf 7453160222693544607756) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319069) (lf 9371909843336049639448) (lf 1319069) (lf 1319069)) (node (lf 125907840311429) (lf 9372026952319524274228) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1103463281961631756) (lf 6913040483) (lf 6913040483)) (node (lf 3178765) (lf 8560262110191096102934) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188963496839159814) (lf 3227975) (lf 8560289163674697580624) (lf 1188963496839159814)) (node (lf 129205167022243) (lf 9150503880653881835548) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027648652) (lf 8043744288718243676218) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1925227) (lf 1130534359360454692) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 8633913990591875072044) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 8265123246295321624660) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107210014896) (lf 6124994647185017716744) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404368996933625331722) (lf 8855247886883911794712) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 17114325175) (lf 8412634130898297126964) (lf 17114325175) (lf 17114325175)) (node (lf 745501) (lf 8855491117547673960538) (lf 745501) (lf 745501)) (node (lf 2056411) (lf 8781650055176219508748) (lf 2056411) (lf 2056411))) (node (node (lf 12013854883) (lf 8855464059666025971736) (lf 12013854883) (lf 12013854883)) (node (lf 14564253893) (lf 8486421108292781178934) (lf 14564253893) (lf 14564253893)) (node (lf 1603338648727339076) (lf 1130485979774369812) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3277079) (lf 8781623044573571514400) (lf 3277079) (lf 3277079)))) (node (node (node (lf 112711552966797) (lf 3359063) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 8265123215508996046876) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540220432) (lf 8855464078357723643962) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906726117) (lf 1130517867088445482) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256632912558071889926) (lf 1008892084880637963) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7986405399) (lf 9371900847131911159852) (lf 7986405399) (lf 7986405399)) (node (lf 53332287348761) (lf 9150611997831264501844) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 8560036922513145774088) (lf 2023635) (lf 2023635))) (node (node (lf 2214830107) (lf 7896044216647034552344) (lf 2214830107) (lf 2214830107)) (node (lf 5033730115) (lf 8265105214304626065460) (lf 5033730115) (lf 5033730115)) (node (lf 12913288357932669026382) (lf 9150639026026098540640) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 9445881521099734106334) (lf 8781695095570539806740) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15369347237) (lf 7822194192156302082076) (lf 15369347237) (lf 15369347237)) (node (lf 14564335753) (lf 8412679167994082541622) (lf 14564335753) (lf 14564335753)) (node (lf 57731273252903) (lf 1130493676490096662) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 7969930279830390702118) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p43995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff4402879d0f561ecc4319126a2af1f3c04947a581261f2c3e7879d0f4a1ecc42f9127a24e016a8aac8d510bd454e402888d10c5454602880531cd1453e10b914d839a09a28a5c1d3042d441e3af875d220d45261c184d107a1451e30083caa28b192c30f51438ebe1d7423684711d1a427c74551418cc20e0c2a28422a27f427c757513d815e069470f513b9c4e427c7145139815e44aa89bc04f013e049404987cb0f9e1e743d287b30fba44d602b800301fd0ace15980928f8301cc15687c1103b239440e51338ec21d745e88ad3049a30da895d12b012544c646a87dca25f1f74896c8d50f9d44ae3e8909901fd44a62688d1c85671f4c15988238f56208a893c007079544963308e0ca24701a40358e1ea2430644595511f864603fc419911d91c61f6a88dc17902f6020401f8de495c3013c5705119809e00ac04e9117823e2b6e02b809315b61eca88ac19f20e944460cf837896171d843ae911285ff1d943b0875d05fe2c2c87691110516444e0ee8268a2230ae417f510f83a201ac229844d1d523af401b837f002944362fc83d0a1db0bfc87682b91d2943b673982ff04d60694719806921da4434051819f1c9943b658890eca21b0a5402890f696172c2c17f82811d0e01ac1418e95052606b47648b110352385c027819f1c9a028c04987cb0f3a206c13582ac8a87150c3fe50fba1ee2c4487d510b90360ab2861c8e30ff941d63b1837896170bfc15c87650ec21d74146829110db075c13442ff833e0bfa3f7c8e310b51e86231805301261f2c3e7879d0f4a21c442f847d0ade0f2217fc2ff22123a1c0358e4d035a06a40d28ec91c2e38cc588812120e602bc3d08097013a02946ee8dbd1d8600e40428437089a114c75e8ea90a8a0dfc0af841d0fde22ec43647a1815e013c03587610ebe1d743ad87a1012609241258c8b02ba31a43f485710f3a1fc40db47a1815e013c3d04ae1815e024c3d0c7cb0f9a1f3c3ce87a10f4a1fc43f587dd036e057c2b7810095af1e943db805e94031f7c482c8bb1005231e07f80570f4f1f6c2a1c8e30f650bfe17f875f120a4424743875d0e0a1bec0d681a9034a067c7648e171c6602bc3d38ebd213e3acc27984d116010bfe50082fe865f23ac46642ff918e2c2c3ad875d165a17043b08ae122123a1c0d681a9034a0d747648e171c662b5c2a28543065e0bfc3319075218622ca884c7610eba0992883c44d086144163f081d3042a440e3d58804a20307242dc4a018ec61d7c3ae87050df606b40d481a5033e3b247198e4d0aee15c42a290731d7a427c21884f314022c0c0ca844d0b7143fe47688b191ce22c287ec80501261eac3e950fb83423b2287cc1d3042943de156809321df206c56dc8e30f951e9e7198e4d20e62c4403487610ebe1d742a28b0f15b6093c501815f032a064c3f587ef007e02143d087a7086e1f34436841d01260dfc0528ea908a63b0a839c17902f605f46fc8ddd165700fc0404b118ebe1d74237846b15d33acc84f8ebc918f231c3b186fb0de61d4c32888c78caa2ba23d7c7af118d2bb638d877515d741cc3a64ae9a1de1d943b187030de617bc5768ae915d60fc436e4ae99d961bcc3b287030bde1bec3178ae907be1872575c75f0eba2ca458883b1074e43dc5754ae98ebe1d745928b0d07620e9c87b8ae895db1c0c37987650bde1d7c589875d16560ec41d38aeca1df43bc3af90f121f2194457e855b162543e63b287630ebe1d7438186fb0de617bc3a883b1074e2cac5898aed95da43de21984171d7943c638286f321e143d623a8456a1e7080c66650f1876a12f2877cec70e96195476550ed835a3b22324c6490c3d2c2e3af8b0b035a0694764853f1c6543ae3c486af0f01078638a83af0979077e0ef81e10e1d43a639787110cba42aa873c7110a52191c3a850e580ca090a871c10f0629438638d87769053239c41450df81ba437638b82cb05d9436e39a90caa1931c443c790c8a1b3076c01150d78e4e1dda86ac0dd0e220b3417650d381be064a868c715092e145406f84be95eb158457a50cf8e2a0b3407282eca19b1ccc28e90cb8f261d56388875491a3234437747e78eb61cbc3c047b18f621f9a320c7110c821cc43a950c98c821d42863c7110cae1d42862c1c90b75430e46e88d090ff23ac43f50c18ec20cfc1a082d904c520ae46e882aa17f007400f85d6a17b079413150bb8e5a13fc85cc0fd09a942de38186f50ed942d634583bb08ad42ce340842908ad42c63b986c9215f23a447588c0a15b1c4c25e50ab8f0e1d4a854c343214f075c13150a586b60cfa851c2e9016a03ba850c38d0859427e1c68434999b1c5c1754cbf997e331e663862b0c623322663cccd0c5a331a65fccc3198218bc65f509d8ffa238c40d43438ec20d0a422c8e31089426e3ad878d0ed9426645d87dea12f0b3417541db83b2076c38750958e5e1ccc2cc47598f261d62849c7310ead424605880f0a11f14bc3ac508d8e221d62845c7110e5e1d52278c8e310e113ae27886ff09d542266d985451b71421e3cc876ca10b0f7427541f9841a07e401150838e0a420637b876ca0ff0774130507d91b222564738894a0f71c1437b90798d1e1db283bc61920d541d62e086eea0e7235c838c8eb11d141be8378cf309f234aa837c4fd0a063362836c49b093a008a835c1dd044d) (q (ReplayFast.packedGroup 6 0x32c49447a9901e005444687a89b1b384c3b88e16965b2cb46fe81331b412cb609381231b492ca67088e47023e36da592c76302820dd209dc76302760dd2591c6d50d712c161eb84f29113239c44448db91ba236a56fc7d3012523ce71181a31c0d21e61a283748ff3221444888f28d6b239c43c45798ec60dd228dc4351d3504fe1348e76806700cc09f919e859301443ae876121f208548a68e1e827f00cc0d2918b1c4100ce019813f034a00cc164813f06d21d7c3ae8e1905720afc0d481ad161e44245948dfb1c5e387c09085770ae215e44a18b05163208bc28d814e8af31d6c3ae8e1d05361ffc2fc869b0d6a43b2164c75b0eba0ae4596413f857204fa124c223062104fe08c8e23027e1bcc38387030df61d6c3b2875d165a0d2456882bf16520c441148231044638c42f88b250c562c8a09fc75d0ec20ae456f403385920694164813f006609240d485788faf235440090f884931bcc38387030eca1d743b082290462386c17585f104922d3a2bccdfb0e0e1bec3ae87611c3a0c5417e8bce859304fc01981191c461d743b0826b0de61c1c1328e1f05921f5c70d82eb04e22d3c6f08dc485931d74135876104ca387c38386fb179e447c1148310849307ac63e413fa22a467a066c1c906ed00ce06681a5019a0b2438386fb0eb61d740198c3b222a0da48c986f30e0e1c0c3ad87650eba41d411482311c360bac6c6403384d603348848e1f0492448c164813f0066210c42888f50af209b41388e211b8a0da470c81a91bf6013c09087f9111a201487c8e1d045e368c04e802b2232015c3d988e3035a1f6c717857b02051fe61b48e191bf6048402787e10ff24624081803f010205e40dc8c278e4a15cc3bb457984d603348848e1f0492448c1648e1b035237ec3af875d035a067c7178e19024215e41ae8c108af3013c2bb857902061f7c45d87d11006024c87c809d1c3a08ac6d140cd859204fc71181a31c0e013c13591091cee09246138e6521f2201444687e10ebe1d7438386fb0632304406681a703363a8471e85770242040a613c1a30e0e1bec3b1831306e61bcc38387030eca1d7411482311caa0bac2f88b4103d6309a164c335059144ce74d846d1d490cd60d28118859304fc1358e232212387c89181a9049237ec17e8e230eb6067c70c81ad1c5e06a46fd87630eba38741bc82bf045208bc35c8e1b1b460bfc2399118806700cc09fc345027e0464135875d0ec2099470f413f868a09241648335027d050e016805a827f447c13586f30e0e1bec3b1875d2266467c11a8229046e368c1888e1d0ea638c402690f918720dd440283210e9622344ba8e2d0fc204fc0a191891bf5467e3b18372a2671d8c1b986f30e0e1bec3b1875d045208dc18887531c622d0461c82bf040644cc3188c26a23f09ac37987070e061bec3b187650eba386c13682711c423714175911f0622088c11887531c6217c46f08ba7175e18b45dc4de184d61d8c6f0511f8ec61d745a08de186ea0b948908de09b1b2eec2f881eb1b191f66188822906e50cd61648349066a1f5e1a2876306e608a417c8e1c866b1bcc38387030eb61d943ae8e1b199a2eec0f58d8d0be2194c18e8d9a85930d1408c418d92ea0c845a041198ec6066c1ba40cd8e0e1bec3ad875d062630ea019c333066a0b2416382c5049209ac3ec8033034a368c08c80cd1b8a09c41378e1b046a388208cc1a91bf6013c88f40cd819a06a46fd40cd823a378489081211c3100ce1358e231b5e068c703919f1ba2457c8d0818d1bda38f408c81a31c0e46846f6804f01fe1f6c3ef88e311761f5c40180cd21f200cc732822b1ca9467e138826f1caa08d474447d9a33e388c3ec819b1c791f660d18e07013a047c8d1804d04d6015c3d987b511c623943fe87d921f239940668dd104e209bc72a82291d1103363af8761234237b4066817902ee005c04051a18ebe1d848d051a38ebe1d8401380291ba237b48d0c0b3031e05da8cfc1a5009a467c1b48e19013a04c41918839106e223445d87bb1006015c87c802b1c3a08a470d519f84d63884137826d1b8a386c02086f30e0e1d8c3ae8379224202046f082ed038a04b44ae519d858e0d24199519b88a60212474c8eb11d243828ccce1f0cc238a2844d0891b45465e5898577160d465638386fb232706a418a51918e061bec3ad875d0d7a1ae43228622a31f192c311518d800a016a8c5c2a7222945e6237846b22f1061e8c581871b8205ec6e24187830e05f46f0518b9bc638640c08dc6a31303fc05780ab1bc120264718808a30f1d7c3ae8e7d213e39ea8c2c75f0eba10c48858437004e01d28c1c8d5100146063fa917f91aa1eda8bec069034a38728bdc11f036945e6735909f1cd145de0278093225e041241dc8eb10753ac62fe86011d6134de2688d36a2eb0bf4617510b8ebe1d7484f84311baa1134756479d84a620243ce910aa2e7133468e4c378eba1d6c61d8c370d3630ba8b8ce6b0c023aaa8b7c75f0eba38747148601213e389a8b6d07111250cbe377832f112545ae32d86dea2d3010404047ff80d601440e9914b04a61ffc472880aa25b44b4400516783920de28b2c0512295458e0be809300ea45863e588e30f7d457e01c8080a2bb1a5c553515b8ec21d743ad8c870d2e32028acc46d08e23aaa893c8650f5b024c3d687d48f57) (ReplayFast.packedGroup 6 0x38428d9c75f100a200444688d50fc2212408283530ae615dc0e18c0aa1f70c041508125118d42763af875d08da11c48da490585021f14594830101f61c1c37d834506320b24150804d054e027c84e890522d243ec7645169868a1d8c0d08376a1f701a4150875f0eb61d743b090fb1d060cb45e48bd522d22f3a87dc75f0eba1d841348265004209ac21a90f708da3ae2482c04d05420c0404f909d059201a419a8905131243ec3b88473236543ee3ae876121f646ac1358264a13b1d6c3ae86bd0d7217e435f909d04350b2615083350eb61d745e382c9100a1ff4400888d11c623543e987bb103621241a987711c661ae435f91e3239638828f1c75d0eb61ae419a804d0daa38ac05084650126000402d49898ebe1d844c48bc896530cd45948e23050238f43e280fb0e0e1bec18c91e723c645f28f8c2950eb61d7435e86b90bf21afc10b909da13a0ad2594c28123ce45f43e2875b0eba067c8f8829505360a8c71d8e391c9a2ca488451f1866a386417e8904a3df09a471c51e7834206b471e51e385fa478a467c8e7119e1bba8f1c13f015e01a4026875f0eb61d748f18215100a22343e987e12342041409384d11d3e3a6484f8e9b08d615140498c17014215cc74e85b11815478e3ad875d0ec20a5414d82a31d1239dc752826516530aec35c4905809a02bc4828e4308d601a407d8055229a201444687d30fc2024c8d0810501422ca42688e4507ca3902482c75f0eba1d8484f84351c8200842688269020a38e43ef829b120a43e28becea1033e39228b4c75f0eba45a410d8805111a1f4c04984190d423ae4764909f232145a63ad875d0bf21a7c35e8ec89bcf09ac1284bc79c5e068470c49898ada03ec37d875b0ec21c145ea85710aee2f2c5e3851709d91f161408e37034239bc8bc819f1cca0cd470e8069009a1d6c3ae87610f8a39cc35c86bf13123984132826b057a398c04f82970565262619a8e1d01f60a0471b819f1cca0cb438386fb06321d840e082fb024a25923e2c2811c6e068473780fb033e399438386fb06320cd470e875f0eb61d743b087050ee21f14730832d17aa31bc0e08545131239ac07e909f09e6318a3e2c2811c6e068473780fb033e39943b887070df60c6419a8e1d0ebe1d6c3ae876104d2008421a8e6b0a8a0bec60b4281866a027408f8281035a1f1470e917d1cde41d48b48e73057245e43ae876104ca398414f8ae102f205ec0be8de71656372a8b4c75b0eba0afc35c5075836241d23edc26b16551f1617e811f013a0cd48f887db23de388470d8deb0f8a387a3edd1f1023e02740268069015e46848b487db0fbe05f447188bb0f661f4440191f523c6479a8fac04d23e5478e08f809d23c637246f58dcd0f8b0a6c4634281823e027419a804d23ea0a048f887c51c463a2405791a122d21f6c0bc817d11c637443d980591c2200ac72a47c5a3ea0a0408f809d0542231a140d1f5036203ec19a81af023e02740268e1d1cca02bc8d087c522d21f746e5817902f623546f3884916560a047309203853a4806196834ea3eb0bf48fa428184d601348d282811cc6393c14b802b055a015c8ffd17f103d1f1619a8e1d00d2047c04e804d0eba1d840be81b523fa1fdc19688bb1cc21f14132826b004e01ca8fec0af00d21fcc0ae479b866a388c0578069036203ec0d7811f013a01343af875b0ec61d7402c87b311c61e6c3ed801502020dec26384350b323a6c2dd837f07063a5c1ef8e98827f1d743b081cd03a604fa8fdc45301051fce3af875b0fda1fac46a88e50fba1fcc08091f9836e47de263859b0b3147d617d8e64a3e700ac02b51eb804e47aa8f7c11f013a0cd4026875b0eba073c463913505462234719880523dd47c608f809d052a231a8f7c21923db17e435e51eb82fa01ca8f4ce871bd6397a8f3c75b0eba21b40e9829b012608748a185f923cb1af474a51e3823e0274026875b0eba231c02b829505360a8c002802b10da08648d285f90d7a3a1a8f0c04d00b1477e8e48eaaa3bb0a741498e88a3b71d6c3ae846908da3abc76491d98c321af28ebcec923ab198475c51d38fe606d28e8c04d239f00b402c51798ebe1d748bc51cd854a3a1a8e5c09f056947262428430a38f01343af875d1cb2427c21a8e5706f6471626883c8a21b1d7c3ae8e9b213e10d474c802106f613448868226a387134463151c185f639da8dfc2fb1d4946f62d38480a3771d6c3ae860b0d7945363ae876121f208548a68e38918f013489a888d100a08540078005118d46e68a68e82a26b01343dd87e1226946de2398b10a25b44b410d4e4b9c961b4c72651b59c86427c72051b381260d4c3e891b19176212a8d7ce391bd638d28d6d1a51b85394e3af875d08d611bc706909f1c1521b63ae87611ca621b473a51aba35638ca6f5c1d71bd546ae1968e86a35310d4746485791aa215a8d3c7d5079e21964278864a34b1d743b0827f04c9468e36986b8a2c3458404944f18126120427887caa30339d41968e889bd71d743b0827d04cd2cb68c081b496532cb45944de5865a0572014c027005237946e08e111bd5468605780fea32701ac128518991da20f6473883ca2d3013404e81b501fe447e89887f4a1db1f7c45d8861079d391e46a885f0795384614191689bc307140c947ad8f5a21da407c80f018a0324536480f9352))) (q (ReplayFast.packedGroup 6 0x238c36a881b056a3a32304c09d00d2398c3ad875d02fe1af42fc86b9009a1b440e790fd08ca18243e286d51d811b4604e80690502398c3ae875b02fe1ae435f87c7033a0b2402688f30c121b4404990ef056918263ad875d0d7a1d84235846f0c1247c40e681d304d2461a304ce930c123a2a368c33502fe38c403487c7033a1a4c3ae875b0d72392c731804d0f5a1b42718ce210f8a38c2725ce4b1c751b463ae875b02fe1ae435f87c7033a0b244798e930da246f474748f38eba1d6c35c86bd0ebe1c0c37d87630ec21f1436a86231cba16e4760909f1bd6169c75d8e850a8a0cb463242819cc61d6c3ae817f0d7a17e43e3819d03520b24140804d11e638f409f8ea100d2027487e91478ebe1d74235846f1d36427c74c4e638eba1d6c0bf86b90f8e06a43b08e6305420a5414d8e771ca63a22731c75d0eb605fc35c87c703521d84732829d052e39847318e53857609920bfc7c7035205fc3d0c7a105460a9473247a19ce60a84752417f9ca61f1c0ce81a905920cd4026875d0ec205fc7398e331c9a3a947648b1100d2024c3e588e30f661e84743826903ae397c09891f48f430cd47198069009a2c4404987cd11ca202c3f5875f0eba0cb40e9825104d641cc0ae81610022000c2a28ebd213e10c4759843722c6377488387a11d8505fe72987c703520b2419a875f0eba05fc7378ea11c5e4534741832d228e11b4238913fa27e3ae28a3d14d1d06074c19a8e2f00d201343af875d01261f343e788e511aa202c42f82570cc23ae484f84351d5e0dec8a3514d866a38bc034804d0ebe1d743b082690042075c21a8e5b1d7200ac2368e6682ff1f1c0ce81a90ec605fc1bb49058a8a3a320bfc4731ca60cd4026875f0eba05fc019914d2246387c8cc80930cc2427c21a87cf22de2414713514d866a01348d28dc500ce009c733c0930f96238c3d9805a82ff11cc72987c7033a06a4026875d0ec201a404987cb0f9e1f4447188d511761ecc42f8801111605fc733914f1c6e38f47218e39235e1dc42a2826923ea160c00e914d022e131c1798114a29f11cc729804d00d2024c3e788d510be05fc73387d11176222c3e588e30f661efc3e381a90eba1d848a792050ee246cc2a28e7d04ca469413591eb1bad4816034875d0ec239dc13291a504d647ac6e851b39ca61f1c0ce857f0b4a169c8d98e7b23c73a041f28e7ea3670cd43af875b234a37ac0ca8a8b036605f48fa8dc8a29f11cc729804d00d2024c3e788d510be05fc73387d11176222c3e381a90e061bec1e28627229e399473591ad8ee215142d0857ea29f11cc026806901261f3c46a88010eba1d84300914f230b1d7c3ad8e771cfa1dc42a28d5c9ccf01343af875d0ec2104421a802106f609a47309147230d05fe2398e53009a01a404987d11176212c3e788d510be1f3447288690fd61f2c47187bf0f8e06740d4875f0eba05fc84f8431086a10dc1bd91ad070e11d488391b31cce478c6ea817d2309399e0348e671b9600b40be8074a3c701348a351b3809a46ca8d6c75f0eba1f1c0d4819d08e6013403480930f9a23943f588690fa222ec425817f086a0dec84f87cf11aa217c8d691b39c6e451c72051ad8f8e06743ae875f035211cc026806901261f3447287eb10d21f4445d884b02fe10c421b87cb11c621c48d18e9d0b4e11f20bfc06908e62ca48d18e9b0a8a19840bf51a38ee20cb41a84b298ebe1d743b08b291c7945a63308c689ca71f1c0ce81a905920cd43af875d0ec2027404f80950142386471e8e491c9a38ec6e38e45234a441c71c8b299c860cb4330854518d11f1e1648281066a01343ae87611bf6380470980690f8e394c5948e0304d200848b48e170546468c87e809f012a46b470251a38df61c142fc86010bfa382c70a83db07d613b28b4c281066a37ec1648e130eba1d845948e031c02099472987c700d201343ad86bd0d7217e472390fd052a0aec70250fda1fa085a594c2810592384c7298e010f8e0cd46fd8069009a1d6c3ae829b1652385c35e86b90bf2085c402888d0fa6024c723c09f0142381436a8e0e96530a04700829b0592384c72983351bf601a4026875f0eb61d745948e0d0a8a19846b187711c0e067c6fe809d01261f3447287eb10d205fe211801102fe057a594c7c7009a1d7c3ae909f086a382c1bd86010796218c4468805042d24161bd8e468f8b1d6c3ae91a285930a040d58e010f8e0cd46fd8069035a381c15081a11bfa0274026875f0eb61d743e282170bf2241435e8e051c2e1804705909f1c1a11b404987cb0f9a238c47287bf10160b24701832d0cc2095a482c76310db0a9c1bb47c78eba1d840e681d304d2380a3e2c1ad03421d8c1bb81ab050206846fe809d066a37ec0348e01035a381c150804d100a22343e9809310022354424880d0f8e1d7c38186fb0eb61d741648e0303a60cb41a882570d42385c35e86b90da61b543118e0f213e118470642c9866a06ac6fd8069034237f404e875d0ec209948d2826b23d6370a140c04d0e0e1bec07d82810f8a2ca41a282a106020c64164890521f6025443681a122d245346e38801234a235471c898990924802436c30105420d1407d8335009a06bc4368e911bb604948d291a1220a3a0a436c0af06020a84026875d0ec2262419691b3042a07340e7826910da39446e691cb837e) (q (ReplayFast.packedGroup 6 0x10c40828e7d069a0d1c2a28c6e9d1b01340bf8b0b066a448c3ad875d0d7a17e428d885b05021ae436a86bf1d2a06847418e8d1d7d3a56744804d02fe2c2c19a91230eb61d7435e85f90a36216c14086b90daa1afc71c8e451d1b0a7424080930b361f544328e949d1301340bf8b0b066a448c3ad875d0d7a17e428d885b0d721afc3af8e8d1d1212042cd8e9510be218446a88bb0f9e1f7c049829d1c3e3a0c0d585991c06131c08f80af02013a56026875f0eb60f3c1e584c7070616647604e898a360a043ae875b0d721b5435e85f9066a05fc58591231d113a36026817f16160cd4891875b0eba1af42fc851b10b60a0435c86d50d7e46f4744ce7f053a1e9242dc75f0eba21d443b88d5109e217c3ea83cb01260dec1c1829d086a39f2278c5a709e1146e140875d0eb61ae436a86bd0bf205fc1e283351616448c37d87630ec21c1428d80331c46387c715819f035206b470c85b909e637ec71785a709a21e941278c608a371d743ad86bd0bf2013428d879b10b638f40ce8e07015e13441e7886111761f7c702c1250201216e026819f035237f409280af09a2017c3d381008f37479c8be451b85021d743ad86b90daa1afc35e85f9009a1d7c28d856d035a1ff474e811f015e1e6c1e5885b10c2238c45d88710fbe12048fb81008f37001c009879a8a371d6c3ae86bd0bf2013428d813100be1ecc471885b07960e0c760451b85021d743ad86b90daa1afc35e85f9009a146c0d48e89015e381228dc75f0eba3a742d3848110ea235442f83cb06f60e0c28d4e8985021d743ad86b90daa1afc0268e0f0b4e04c4240805f22fe21d2702c04d023e3a32140c2811c0a44547444e8d89a243b40804e0582fe0a043af875b0ec61d943ae8e0522863a5435c91bb1d261b9c745846923923a32702c17f16160a0473a83351c420cb43af875d0ec23814745909f1d1a3a4c74a90758cc215046344e938eb61d748ec441b853a0cb4008801302c6106c12b4e05866a05fc5859123050239d414e804d01261f3c46a885f0ebe1d747028e9320ea0f2c1bd8383235141d63ad875d0bf217ec8f24e058fa222ec42587cf11aa1f7419a82811c4205fc5858e75065a01348dd8e9520ea38ec8868e910356381489dc11f224f02bc17d80fea21b2c2c73a829d23450d463b88350a0eb0f1437d875b0ec21c140ce81a11c0a13cc7488b1189a21dc46314281866a05fc58591230eb61d8c3b2875d16221af435c91bb0bf2186435f86e708ea0a0414b9075033a068488687a5066a05fc5859123052e013404987cd11ca1fac7138eaf1cf6382c19680af02c60acc2a2826f22163aaa886c7630eca1b9c3af875d221a3abc23591dea21b1d8c3b286e70ebe1d74237846923923ae283ac281052e1d8c3ae875b16221ae43b2817f23761b9c35e86190bf241d419a8b0b22461d7c72087a508d2472472147a5809a1e92140cb1102fe1d6c3ae86bd0c3217e483a83351616448c02691e7050238e471e8e411c920a4c0d4846f1bfa024c26891a6850341d48f38b1102fe1d6c3ae86bd0c3217e419a8b0b224601340ce819f1c0e0a0474c8ea109a211bc89383ce962341d419a817f1616448c026911505022c448f38e3d1c463a9473b8ea1033a398c7038093015e1f3471888e50cc215143f5886902be43be2b58420962305fc5859115050241d43b18b111cc643bc1bb4e6388da398a877c1a1033a41d40bf911516160a0458883352246013404987d11176212c8778771178e3a0c709832d05f60d3a877c33502fe2c2c89191150502013404987d11176212c0ce835121de380c1968dfaa1df0cd40bf8b0b22464454140804d01261f4445d884b05f60d4a588c33502fe2c2c891804d1c9a46ac0ce81a11c2e3b2458880930fa222ec42591bf069d427613682ac9d8301343af875d1d72427c21a8eaf06f60f2a731c75f0eba42742398e629d1f1dc4057854502be15942bf4e6388e2068489f4e4ba13e3ae2718d14701261f3c46a885f0ebe1d7474d910d213e0bcc74c84d122ed094e0bf8b0b1cee0cd4891804d0ebe1d7401581d1002a094c1bd86610a3523ce8ac8eb308d23af23fecea10356381a3e3c7cb01251f168838e9a8593013402f4281a3ba0a5c73b417f8ec61f1c0d4819d06ee1f1c0ce82811c6e027419a8e1d00d2398c02682c91cde45e404987cb11c621c43ae875b02fe1ae435f86d5237a39b2140ce630eb61d740bf86bd0bf21f1c0ce82c9066a01343b082811c5e3924034809d11e61f1474891f1039a074c3fe47c58eba1d6c35c86bd0ebe1c0c37d87c50daa188c75f909f08c23ae2479c0930f9e2354400875d0ec243f48a591b88ffb09a474142819cc61d6c3ae817f0d7a17e43e3819d066a01343af87610502386404e86090f5a09a401081cd086a43f40368e288f5b448c70f81d321f918263af875d08d611bc89d42819cc61d6c3ae817f0d7a17e435c87c7033a01343af80690502182436890fd08d611bc8da46d1813e028471d86d51c8918263ae8761039a074c8f7428180d20a04731875b0eba05fc35e85f90d7201343af87030df61d8404e86090c52188c1e2909f0da20734007800503a609a48c3846b0a8a024c3e587cd0f9e1f4447188e511aa22ec3d987eb1002222c02b816302be086c1a481b30afd1b4635f90fd042e119423587fd1d6a) (ReplayFast.packedGroup 6 0x216c02683471cf2024c3e588e30f661d8c17585b90356445c8868dfd1bc6046c02c510d82f644346ef5117804a1d8c17585b90356166c0bf8b0b066a448c1a38e7910b6013404987cd11ca202c0ac82810f7e37d40bc87cb11c621c4754911b221a39146e38083086e11f2886c33502fe2c2c891885b009a0d1c73c911685d705fc585833522460d1c73c885b009a024c3e688e51016056414087cf11aa1efc6fa815702f21f743af875b05d606ac2cc84c7221a44ec6fe8de30236040289dc17b1d4e377a886c33502fe2c2c891911b1d4e371c71c910d1c69446e7018dc31bfe44365958de783a2379a753c04d023e04026fac17d1c7238d40e8827104a10bae140834710b60cd40bf8b0b2246013473c8093004a05643df815702f21f34472880b0f3e0d14379875f0eca1d7438281af1d4e05ec0be8df501623aa488690ed05d612f41d484350046116c0e68b2b002a09ac1c182511cf90bae05886f30e0e0bac07b4df58eb61d846fa8df91bee169c3b88c78a21b1bcc38380b1027a3aa417580eea1db1d7c3ae84310106375c2a28dda9d5305fc58583471cf2216c19a9123008e00fc0548dd29d4f05fc58583471cf20d1442d833522461d7c3ae8e4d1c7239240548b291c7e3a561c384348f7f08a40bf4025866a05fc585912310b601341a38e7901261f4445d888b0f96238c3f887bf228e00947438e7d1d1a38e474a90ed0f96238c3d9828102fe2c2c02681791c223944015805a804b0d1c3df9147066a05fc585912310b6013473c80930f9a2394405832d1d4e094413580249d4f0d1c19a817f1616448c42d804d1cf2024c3e588e30f664632012c025068e1efc8a3832d1d130cd40bf8b0b2246216c02683471cf2024c3e688e50fd61f2c47187b3050208a402d8003004e00ac0ae8e3522363722054c04d1d1100961a387bf228e0cb419a817f1616448c42d804d1cf2024c3e788d510be1f34472886910161fac0ce81a1004a02a47538e131d923ae41bf80af0cc2057412a841f02f209ac21b8071010e376a054c04d22961dc47548ebd1c2e0dfc8e24025834206741a387bf228e0cb419a817f1616448c42d804d1cf2024c3e688e50fd61e7c0548025008e01240218a4d22961dc475e8e171cbe0e0c05781d1002929367098df71bb602bc0c0815c815306840ce83470f7e451c196833502fe2c2c891885b009a39e404987cd11ca21a440587eb0152073412b91d7065a29348a58383229902a60d0819d068e1efc8a3832d221a0cd40bf8b0b2246216c0268e7901261f3447287eb004602a40b1913b229615148a6c7711d7944ee1a387bf228e0cb419a817f1616448c42d804d1cf2024c3e688e50fd6443401180a902ba05e48fd87cf11aa1f74434880b229a3ae46ed8383229d44361a387bf228e0cd40bf8b0b2246216c0268e7901261f3c46a87dd0f9a2394434880b0fd60f14381870500360dec1cb910d065a29348a6913b033a068470980af02ba157c0b1513b865a1d7c3ae8761227606ac83a8eb8a2770cb43af875d0ec244ec83a8e0ca2770cb419a817f1616448c02680930f9e23543ee87cd11ca21a440587eb015e05740bc91fb2276371c721914f8cc20954038841ea277013489d514d809a3b240d081ab1c9a44ec70b4a4d865a0f143af86fb0ec21c142b68a4d033a13cc8a587711c2e3af4268854518bd452e382856d0df60f14279875f0eb61d846378c630a8a1344706514782fe2c2c19a9143806646647194a4d868a29340bc91fb228605f45948e4ca287375c6ee8545224f19842114a4d865a1d6c3b0816102ba15140078ebd04a21dc41358a4d23360652886c703078a1efc382839700360cd40bf8b0b2246216c02683471cf2024c3e888bb11161f2c47187f11d0e387c73e8e8d1c723a54229808302f243b676091ad1d053b060bf8b0b1d813a560bf8b0b1c720cd470f8dcd032a05f474a8e831d8306ac8bd8e029d2b1d7c3ad87710a8a2a2a746c19d0342380c74184d10ee215142c14e79853a47323dfc85b068e0cd40bf8b0b224601343af875d086210d42249107086e1efc7438e79054a3a260a180928f7f0dec00d801f10b60d1c19a817f1616448c026829d01261efc0a18ea91c4a374c3b8832d004e3a248b1819d1c7d3a262b683c50df61d6c3b0870509e6470c70441438f96238c3d9804d02851efe19a817f1616448c42d804d053a024c3e588e30f661efc0d081431d4d1efe19a817f1616448c42d804d053a024c3e588e310a61ecc3df81951d1238fc6e3802d073a01d402c84a9030e045c0784e89853a216c19a817f1616448c0268e89035638bc7538e8d1bb53a2614e885b066a05fc5859123009a3a247048dc31bf63a3601691629d130cd40bf8b0b2246216c026829d01261f3c46a87dd0f96238c3d9811f224e473c712485b868e0f140bf8b0b066a0134238846f08c623cc7198e8705fe3b2476191071d4a06840d58ddd065a393470b817d0a37047c8fe4347878a0a040bf80550ebe1d6c3ae86b923761b541a3846908c63ad421a838708110d1e28d82810eba1d6c35c86d50d7e1af42fc833502fe2c2c891804d0ebe216c7448e8d068e0f3c1e584d106f60e0c21a8e0d033a390a1a3d1230ebe1d6c3ae876110be218446a88bb0f9e1f7c049829d1c72387c73f819d08fe380c21b80af09a2)))) (q (q (ReplayFast.packedGroup 6 0x37a2574c54502ae05643ad87630ec239047058eab1d4e05f4885856f0aee11d42dc8c788b070a040bf8025149a013474982eb1c82382c43a811f15ad0d460bf8281004a29345858029066a448c026875f0eba06a40aa832d053a024c2c187cb0f9a238c47288710fd6202c175815d001e095c1a88eaf1d92427c8ea4351866a05fc5859123009a024c3e888bb109600941a84a4d8ebe1d7452691b71d5e476c7254a4d8eb61d7435c8e930daa3abc2328eac8b0705e40bf8b0b004a00a40d48155053a0cb419a9123009a1d7c3ae80930f961f343e888e311ca22ec438880b10960bac2c18eaf1d92216e724909f02f605f475c8df71bb61984595826b04a9160e0aa829d065a0d462a28351068f1d7c3ae8ae885d70094140817f0eb61d7435c8e930d7e1b547578e41237a3ab20aac75f0eba3a64750909f0a8a3a6a014d1870a8a3a0a012c33502fe2c2c891804d068e216c0128e331c3e0bac14f8092804b00941a3817f16161d7c3ae8761149a05540148c690b0606b473b8ea51b1a1f7e3308e9a8b071d7c52681550eba1d840148c690eb631bc6e48347078a0cd438186fb035e0bfc34f869718ce31ac056c6430c3900a652681551b9200940268029015a06b48f3851b1c0d02b65268dc910b60d1c19a817f1616448c02681af05fe02b4049829f0fbe050e0578e02815b00a452680ad015e050a014ca4d1b92216c1a38157005206b43ef8582949b37240128347078a05fc585875f0df61d7438281b1033e06843cd8e771d4a363470384f309a23a6c33085451a3905560aa8dc9004a216c1a3833502fe2c2c891804d1bf237fc0498df5078a1d7c37d875b0eba1c1427981af149a0bfa6ffcdc9066a05fc5859123009a1f2c3e688e311ca1ecc3f5815f000602bc6fe813100b137e60aa8dc9004a216c1a3833502fe2c2c891804d02b602b404987df1beb06b46f1ce77053e3a923efc17f16160cd4026875f0eba06bc17f829f1c72380c74184d10a8a3a9c73e87df086a22ec1bd8861079102b6012875f0eb61f2c3e788e311aa1fc43ee80ad0ada06b48f38dd38ffa047c8fc8ea6815b1f3c46a87dd0f96238c3f88dc9004a02b48bd81439b921d7c3ae8e130a8a383421a8143070e38226e4c02510b60d1c19a817f1616448c02680fb03521ff473b8ea5053e024c3e688e510d236348a08e9a9b1b0cd40bf8b0b2246216c0268025068e3a9473b829f01261d7c3ae843502860e1c74b4155804a0d1c1e2833502fe2c2c891804d0ebe1bec3ae870502b205546c681b1033a067c0d0879b1c0e13cc73b8ea509a20a7c68e86611c61363601481ad068e00a417f81a9078a05fc585875f0df61d6c3ae870509e6160c526c29f1c063a0c2688d1d0d46348a2c1c02903520a040bf8179004a216c19a8b0b2246013404987cb0f9e238c46a87b30fba02b40be82531d4e13446ed8e112232396a129c04d1b8604c470891f31bfd02b6026879b1bfa1344702402982f2009442d834705020cd40bf8b0b2246013473b8ea51c7a0a7c0bd817d012637b46e887cd1c222cac4728e5504d61e7c4058252804b216c1a38281066a05fc5859123009a39e404987cd0f9e1f4447288d511761fac405885f11160bac014819d0342160c0128a4d02ba372400780ad015e09446ef826b045244846ff82711b8529360d0819d02fe2c2c19a804d0ebe1d748d5832d1d1a380c7418e7d09a210d41bd83c88b07448c3af875b0ec2160c6378163015e36322c1d1ab065a380c741877109a2160a012c179066a05fc585912310b601341a38e7901260bac01481a1033a00943e788d510be1f34472880b0fd60a040ac8dc91ba6378c1148a4d1bde09ac1288de903a237fa6f7c75f0eca1d7404080870036010c21a8456949b1c1437d83c509e61d6c3b08a4d1bba2c446e14de38e0a1bec1e284f30eb61d840378181149a37e45888dde9ba705fc19a8b0b22460a0442d83471cf2013404982eb005206740d08dc9015200943e788d510be1f34472880b0ebe1d943ae82291bc63aa488d90ed1bd209ac5958dd31d2a116a6f4c33502fe2c2c891825104aa074472f8e5b0cc2471a6f1c027066a05fc585912310b601341a38e791ccd372638286fb078a13cc3ad87611d0e380c5888e8285d70d1c19a875f0eba451c21a8143070e3892014c025066a05fc585912310b601341a38e7901261f4445d888b0f96238c3f8802905d63a1c73f8e391b923b0474187710b4e15fa175c029066a05fc585912310b601341a38e7901261f34472880b0fd60cb4175815c9b9300a4012833502fe2c2c891885b009a0d1c73c80930f96238c43887f10ebe1d7473f8e391d823a0c2a285a71cfa11f408dc437086100a619a817f1616448c42d804d068e39e404987cd11ca202c3f581790052046c0c387bf065a02a40b1800f015a09446f7826b0fb7010c04047bf9c7205ec6f4411b80520cd40bf8b0b2246216c02683471cf2024c3e688e510161fac08d832d02c60bae007825104d63a2208dc179004a0cd40bf8b0b2246216c02683471cf2024c3e588e310e21ecc1408e7f1c7205f46e68e11007e020c7288437005611f40d98058805305e419a817f1616448c42d804d068e39e404987cd11ca202c14082a702b21efc6fa811b000a00ac0148e511b921f6c128411b804a0cd40bf8b0b2246) (q (ReplayFast.packedGroup 6 0x94409d8351015e058c1968e9b0cc243ba09dce1702763a92128ce77230e380c7418e8f1d0d056e7058e7b1d3204ee057832d02c5001e08d8025066a05fc5859123009a1d7c3ad875d0ec204ec0d681ab101a056c0038413213e09440b087eb11ca1f3404987f322660cb46378c690a361a84726416182be0584057832d1c0d09460bf8025035a203419a8b0b224601346c687b70125001e0ad813b035606b408d8025066a05fc5859123009a1d7c3ad875d0ec2094c0038251213e1fcc89980af065a31bc63481630d421fb472688d5023e1f748df91a084a33acc72088f308ce05f4885400784a6056c0bf8025027606b440681ab02360a0419a8b0b224601343af875d01261f2c3e688e311ca1ecc3f5880b10d20944175909f06a202bc0b1832d1c7a3a6c08f8007224d0d467038e0d0836449a175ce99065a2ba2129c15b02fe009409d81ad101a06ac5858d8d15c1056e0bf8025027606b440681ab16163a4c73d84131d320cb456b413b8236009419a817f1616448c0ad813b101a06a417f829f1c72380c89e811f04a6057c3f588e523a5094e0bf8b0b0276056c012880d05fe0a7c71c81a91c06047c1409187149a046c19a9123009a1d7c3ad81790f7e05f46e68e11007e2cac7288083005610dc02b87b311c6219c21086990d460af46b3413b82b605fc1408025149a046c19a8b0b224601343af875d01261f3447287eb10d204ec0d482ff04a6057c00880af1c16380c84f91271c19094e3ae875f06a2427c14082eb066a05fc5859123009a024c3e688e510d21f2c47187b30236094c6fe8e43024a016489342538eba1d7c84f8179066a05fc5859123009a024c3e688e510d21f2c47187b302360a040be8253023e01648938dd71c22446472c4059809a001e003805886a305e40128281066a05fc58591231c82382c0be885a85d705e419a817f1616448c71c8e0302fa373470891191ca104ee3e888bb11161f34472886910161fac891875f0eba06bc09d816102be0044175832d1d323a9484f91271d350bae3e888bb111639dc73d8e391d063a1c3b8857f0b4e16948f1417b87ca3a0209dc75f0eba05e409d825105d63a6471e909f02f605f474d8ded1ba2198401f8421086e020a175c75f0eb61d743b0832d15d231bc634909f0ee24752128ce4d1d4a41cc196826b02c6003c128413b8ebe1d6c73b8e390f7e3a0c74387710afe06cc09d89cc82b705fc1408025149a0cd45859123009a0bac2c188770352213c40681578faa024a08dc02505020cd40bf8b0b224601343af875d02ae06740cf81a102aa20340148a4d065a024c3e687d111ca22ec3f5884b0236056c84f83470abe02bc0ae43479c26151470642559d9215141a3415b961600a41968eb31d5e382c3b882fb06a9046e19a817f1616448c0128157033e203402682810342293404987cb11c621c43af875b0eba1ae474986bf0daa3abc756854508fe046c7554157804a05fc3af875d06a206b40d58157101a056c42f8413213e3a4c899832d0fe6146c12a47f39c2e11b4706451b809a146a209c1ab035a009419a817f1616448c0268e411c16104c057811f0fe5217e5858e7b1d263632406c80d053a0a7c74c8e931d4920365858e771cf63a4c73c415b82ae0d440d581ad004a0cd40bf8b0b224601343af875d01261f3447287eb1016104c84f8e930f6e056c0ae800f015e095c8928e1682b70d440ab87b70f9e23543ee87cb11c61fc40d6856d0ebe1d6c0ad832d1ba638f23dbc7cb11c61fc40bf8b0b1d8238e2209ce0b1cf63a640578de482af0d440d5815910be024456b815704ab398c726415782fe2c2c0128d8d012205640bc8281066a448c026817b02fa055c233846d221638346f98dd7023e38445958e5904d600ac0e88251101a23543db805882af05f4048815702b21d743b0834720e637742308419082609ac1418ec31896095472f910f101a1e8e46a87a29b1b461c2368e8695af0094140833502fe2c2c891804d1d2639047058e7b023e2ba456b880c90bf0d440d581ad02fe2c2c42f8d8d1cf2378a6c6c351035a06ac42f815902f20094140833502fe2c2c891804d0ebe1d7404987cb0f9a1f3c47188e511aa1fc43f5880b10d21f745708ae9213e363472691e71c86106c330841f04aa10dc038826b010e371a6c6c15702b205e40d58281066a05fc58591230ebe1d6c0bd817d1b1a047c75384c70b32166c0dd4d8d9bbe370c708911a95d305e4720817b02fa37c46ea8e111656379c72b4ae1866a05fc5859123009a024c3e788d50fba38e4701811f2382468242fc179004a0a0419a817f1616448c7498e411c1639ec74c817d053a216e6ea8e112232395a1a8c02505020cd40bf8b0b224601340148a4d06a206bc2c182ff053e024c3e588e30fe2216c42f8e1322f6392242fc85b02fe2c2c0128029066a0d440d7858305fe0a7c1408a4d22461d7c3ae854515c2427c721885f1c192b86012833502fe2c2c8918e411c16217e08f8ae090b70cd40bf8b0b22460a040128a4d009a00a41a881af0b060bfc14f80930f9a2394405875f0eba05e40ac885f10b63aba42fc15902f20cd40bf8b0b22460a040128a4d009a00a41a881af0b060bfc14f80930f9e23543ee885f0f9a2394405875f0eba1514574909f1c8638340bd817d1be6375c7088b2b04d6) (ReplayFast.packedGroup 6 0xc0470947ed8e0e1bec18c80070ebe1d846d48da11b5e42243f64b2387d23a8471e875f0ec61d742dc8e9d0b4e3512574c4890b75056e196875b0eba1d84574866119161dc40ad4ae98df61c0c31387631d663b242a28ae9080216e45918ec2866b198419a8c8896530be47394b238ebe1d8419687d518ca169c7264b118cc2056a574c75f0ec20cb43ea8c671ce617fc76547d78fae2122570c0a521f92b5e75a80a51c852ab674e80a51c7929360038da5014a36d24c2c6c11861241674387030df639ec313885b2309212e425829d05363992425c84b1ced21a60268ada90cf1b1423f485f9c2e1984701485b9d0e1804730484b85423982406c7ef0f651fce732813b0ebe1c0c37d875d0c4e3a643008d568fdb0cb41808bc88fbf1b1415a47dd8ebe1d6c3ae8d671abe1a7c6ac47d58ebe1d6c3b0832d0ee231ba3e5c75f0eba1d847578e831d92427c19691691d71093e2b6824f09e11f1688f81ba8f7f1d7c3ad876118de31942b98c5e849f11d43b181b10b4e16e43af875b0eba1d846328d4b1a8a093c1a58e768f6f0ae413247a9a25a024a368c29b21f11a8e3ad875d16451a6642e85b191ca21a22c1c75f0eba1194230913e8aff013404987cb11c61ecc02d800521f9146e32d86dc884339848d28dca883737448d28e76882b024c89781008827145c2dd43518ebe1d7421a43358d7e1d6c3ae876119161a6c3b0915b19050bae3b2806f087a116c3ad875d0ec2312c627869f18910a0618082538cc22f3a128ce87234a37720bfc7030df61d6c3ae817e82c301a40b0417f8d721af4369862282f70c044634161815e0c048bb415f8bf632020adce6f1d921c0c37d875d0ec23abc31381438c02320209dc2ff1d49046e3ad875d15622ab434a8aa6804b3af438186fb0eb61d843139171190d001e3ad875d066a001c04f8095014200947108dc51c56441c5919146804b001c0508095013e05fc3af875d0ec200940cf81a10236442c09d814302be056c7508eb91d920cb48b4415b82be04ec00380950142046c8858025033e1d7c3ad875d0ec205846348c6f02b61dc43ef415b8eb604ec3b0875f02c231bc0bf8007013e028408d8143004a067470b8ec302b6317c26685731d8e16c4632415b82fe00940ce8007013e028408d81431d863acc0d0815a82c3057c0bf8007013e028408d81430276025488580250342067c0ce875f0df61d74382832d1c0e3a9474d866102c213b48b98e9e82c300940cf80070142046c0af832d1d3a0f9474c415f82fe001c04f80a10236050c09d80250342067c0ce8b0b0ebe1d6c73b8e7b1c063a0c7438e7f0ee2057c69184cd02f5057e0bf80070142046c58580250342067473f8e7b02b71bec38283e509d9050e3ad875d0d723a4c74586d51d5904ee00380950142046c88580250342067c0ce809f02fe2c2c37d875b0ec21c140aa802902be0cb409d825502863ae43b8815b09da3adc2668c6282b7046c00380950142442c0a18eb507ca3aaa0a1c11b004a06840bf8007013e0254050813b04aa2c2c014819f02aa0cb40ce815f0eba1d842a286611d5e050c7628127038226120a1c007014206841f28ebe82771d6c3ae86b91d26056c756411b804a06840cf819d000e028404a817f16161d7c37d875b0eba1d8438283c509e604ec08d814302c20cb46348c5f18de0a04330877104a2094c70942819d92134470b41618e0a1bec1e284f30ebe1d747508e071d4a3a746e884d1220e1f7c68e41438e0a1bec1e284f30ebe1d6c73b8e031d063a1c26887711a45046e09d8705004a068437d819d078a13cc0cf80070142025404f817f1616050c0af8161065a094c128854502363a42129c2530502376c8838ebe85031d6c3b08b1084a737748838ec284a33af475c87712295046e0bf8b0b000e025405080250342050c0cf8161065a06740af80af0276022c19a9123070615147648ddb0cc2046c8e58e5a82c33a8474e8dd10a8a1f120afc3471b86441c70741439d06373473f8545220e39f209dc705004a068437d819d078a13cc0cf80070142027c0bf8b0b0ebe1d6c3ae87610d72391c09d814302c21b548c0815f1d2105863af87611d3a3afc196815f89a2317a0a1c007013e1d743ad86b9004a068404a814302b71b546e78e91220e24120a1c025000e1d740bf91bb03420f14050809500aa1d7c75f8dd90a8a3ad4218844f081104ee73a86d51cfd009600380a1012a02740bf8b0b00aa1d7c3ae8e391b8e39148838e43004a393433081431c8204ec1a281a90f3637f42a28125138e0f940a7413b800e027404a8dc7014239148838e4302fe2c2c71c80251c9a19843af875d0ec238f409d832d06fe31a471f841508a6312a0a1c007013a02546e380a11c8a441c721817f161638e40128e4d0cc21d7c37d875d0e0a0f141c1813b068a06a40d6879b1bfa13cc2a291288277001c04e80951b8e028472291071c8605fc5858e39004a3934330809f1c76022c19a91231c7a2ca41968e49035637f4057811b045238d208dc04d005607443d48256804b001c04e875b0eba1b4435c400782fe0cd43af875d004a001c713909f1d26451a003c02505020cd40bf8b0b2246013408d8007033a067c0d0880d149a024c3e687d111ca22ec3f5880b10d2222c0ad8e930276057c0b0814282771d743af815b213e))) (q (ReplayFast.packedGroup 6 0x1a8434b869f1d722f445e6821d0342187c40286d9111a2b5c56f4029804a1e8400a87070df6318c18c80290342050c6f591a5032a046c1f48069000e1d7c3ae8da91b4236f46d28da71b3e0144180846d005e05f404b8a3522c6105c516411b8ec21d740a18269003a0064132826b005206848d281951bd6091c38386fb18c60c64012801500d21bcc38187630eca1c14591845b07de1b7430f85f107da0f8c3a884bd02ba30dc08d815f060239b41758420823706541a4811b030e2c94078415d8ec61d9436e8ec31bba3b2c21e8cbe828700a438386fb18c60c6401287a1002a0a041f482810e061bec3b187650eba1d841f786dd0c3e057419683350eca39cc70b8301028505767438e6104a217f474240298e0e1bec6318319004a00541e2875d0ec200a41238deb234a0994135815d07d2001c3af875b1b5236846de90891b720c04624415d878a01a438186fb16460fbc30f87ec8053057419687cb005105767438e611c060c0462540298ebe1d743b08bcf1792198412a4025802a01a43ad875d0d461af435c85f90d7e00947358051054200a4706830100e6074c10e880111aa2622039c75d0ec2394c73e40299d6a0f140ce81ab1c862b5c75c858309e100963ae875b0d721d8472987070df6318c18c875b0eba1af42fc86a3002a01a40038765109600a40d0807304a20cb40128e011b5239b471b804f015e00e423080a501261f3447287eb02ba05e4129cc4f010500960d082f903a601443ad875d0d7a17e4351875f0eca1d840128bcf1792087422b8419100a22343e9809307c62932128c1a100d239fc71c8e611c061184052805106021ea20adc5310b7501ce3b2876108b606540ad832d004a057c1808e6d1c6e01cc6e5415f8ec237f470780731b85056e73f8e391cc23734701843d02fa0c0451440298e0e1bec63183190d4600541e281af00ee00a20a1cc4f004901de3ae875b0d721a8c0df82bd1bdd00a63b28b2908b600a419682fb004900a63af8e7f1cc23734014843d06022f62039c17d087a28ea012c75f0eba1d845e78bc9082e2f0a00ac06922a205fc47987a1004a3a6c732813b1d3204fc1c1860100e6381c05780770cc239dc20d8deb1caa00bc00a879f11ca1f3442e80932292025c3cd407780e6381c38386fb063239940bf813b1d32180438186270eba45d2039ce6502fe04ec74c86010df61c0c313875f01f606743fe8e3d0a8a1fcc3308e77083646940be81951505009637d817f0e06189c383875b0eba1d840398e6b1d7a45c43df817f1d7a45c437d87030c4e1d7c3ad819d03563ae43b880251aba0cb40ac8e7d154e46940ca407380ee05fc3d086fb0e06189c479915100d21c1c3ae876118c60c640ad81a104a2050c1238deb234a0994134819504d607340af82531cd2380471b84211c9e0e0c057817d005e025c00a87a300e5094e1808e0b1bfa370c300809721f9057e003825302be39a46d485fb080239c20afc25302be100475842538ebe1d845e68c0f02b228ca0afc0071b62367c6d2860102fa28ca0a1c6fb0e06189c3ae87610502094c20081431cd23984738832d0cc2057a128c6fb0e06189c003875f0ec236f47398e171d6610041808ecb0bfe2f3460791ab02b246940ca8a3282b7318c0bf875d0ec2056c3db890480ef1bec0bf87030c4e1c1c3ad875d0ec201dc7358ebd22e209443dfc3191c1a0c045e68c2f186a0cb434b8e7d1ca630c2128ceb50eb61d8c0ce81ab1c8616e475c85a70ee235ea03bc17f0f421bec38186270ebe1c1c3ae876118c60c6403b81a104a201bc8d287bf04a6050c210832d20e9050e1808143065a380a129c75d0ec2216c19682528503001c6d5832d05011efe37d87030c4e001c3af87650eba1d846de8e731c2e3acc8d58301179e2f245e684170f7d094637d87030c4e23cc8a8875b0eca116c0ca82510f8639b46e58e37087a0bac0be8a29069229823e1c76508b62f9c5f087c284a31d847398e171d8637741288301087a0cb45e140778e0e1bec631831902fe1c0c31391510eca1d743b0815b120a4694132826908b62ca413581cd00ee0bec5ef4c638ec606741ba4905920a3a0a128c0691d8609448f48e4d087a026c01791628fdb1d8c3b286dd08b62ca46318c370fda0c043ee8e6d0d8239c261bc75b0f8630dc34f8c678d2a30fa631ce7306021d7c761825104aa10f45ec4b23800e36f42368da900a22c8a5f3c76508b61d6c1808e0f1b86382c21e82eb0c020d246654bdfa34a091c3ad875d0f862f842108bdf1cd91f0e3af875d0f86303a5f0c75b0eba18047568dd517bf10f45f0869f17cd1f0e617841717bd01de0348e171d8609448f48eb3015e0e0c017843d013601dc00a87a38f461f0a594c76508b61d7c3ad8761068e383c6e1843d188a32c41a48bd89647001c6d48db51b4e367c150802f087a026c588d16100ed217e0038daf078a055459147cb8fda1f2c3ea8b288fdb15141a383011cdd050e3ae87610602382c70b885f02851efe5e185ff08ae0fec7654281800e1d743b08da91b420a046de415b865a1c1c37d83190e0a13cc3f6815b0f7e15145888ec8989f0f8c22b4c4b8ebe1d6c741802918931dc460b485b8ebe1c0c37d8e7b0c4e216c2a08c0e8f7f1d7c3b08bc918be1efc0e5898101fa0be470047bf8ebe1d845e487bf1cde) (q (ReplayFast.packedGroup 6 0xa6c3ff484b8ec24292423c711211d016e026805a80bb013402e421580a208520b1c06902c50f3602983cc8797014c1e5441f80da107a1e4c05307910f4602983d0879f014c1e7421980a2086210ec0510439085e02882168437014410d4105809e0412080c04f0201040e0278102883b01b420e407580ce01d212bc06b04ad108e0368422827f1d6c09f484391ba234241cc8dd114520de46e888290632374418483591ba225a409c8e7102520be46a88a8903b235441a47c791c61f1a40cc8e31171205e428884290172144417480590a22062400c89111091ff6448887c8ff7232445a47f7919222923f9c8c911311ea647587a88fdb23ac45747eb91d6227a3f4c84f117d1f7642788ac8faf213c44347d5909e21da3e9c84f10b11f4644688bc8f9f223445547cd911a20e23e5c8bb11151f0e45d88368f7f22ec3fb47b791ca21523d6c8e50ff51bbe46986ee8f5323343774057813a013402b46d180a21b423d1c0af01ff013c07f47a18e62439a3cfc75b21d51e6e38890aa8f0b1e3c86347838e22424a3c0c04521451d6638887588be31c4c2f842ef8e2e0bba33ac75d0ce91dfe3ad87848eaf1d6c3c0433f8ec20cfa3a9c75b0efd1d463ad87828de71c443a844bf8e2a12fa2a8c75f0aa119e63ae86788aa71d7c2a945558ebe15522a7c75f0a9d17be38985ee8bef1c4c2fb45f38e2617ca2fac7130be9131638a84c489831c5426044bd8e2a12f2261c715098519de3ae86768cf71d7433d46738eba19ca176c71705d90bc638b82f08d471c443a946a18e221d5a1a0c76106810cf63b0833c8aaf1d7c2ab402f882200ba304c7312191160e38b9096800f001c6de4579800e36e2210c0071b6d106e0038db28833001c6d84355800e36b21a3c0071b510cd60038da08633001c6dd42ff8d161db202bcb2d00ad0bae2e980228503232440b4255852e094e05182ac81370be404d424f8f320dca0c3c81d101505fe3cc9078804b01a419682a103a60c04012415d8d1e115a0aac0510602468202fc09f00bd009612b880b11ca009209fc6ad0f121e1208dc88d1099026e15080510fae480204bc2fd118d024e150832d21f20d54019c80111aa2122017c015034a057400a875b02aa06a43af87030df61d7401780331822358c03b82bf04761ae46af861f030e0bfa03bc0071b420bf46d44033805e00cc00a81a9012606b41a283470a8a45f47378e8302420a6c17e9105234100be00a81ad03520da41a28077012e026c017811b2285026e00a83690eb606a403b875f0e061bec3ae809a823700e43ad87650eba1a8c0bf86b907c60af408d402f812601b43ad875d083215148be8e6f1d0600bc14d81d30d461af475f85f915c1025e00a875b0352024c0d683690eba093c70e8e191c5e387c8a18dc50536182435e8097027d093e00a8369032a05543ad81a900ee1d7c38186fb0eba093c04dc2bf04761ae404d42518ae62c02127c015035a06a41a28765082e0d1c2a2917d1cde00bc6ed82fd0d4605f422d8a2880ef001c6d08da905fa01da0c3c69b1aad057e427886e8137187c17f87dd0d2e026a0aec2b9221105568ca80148287121422b411991c61fa203bc0071b5236ac14d866100ee36f2017c02f1d05005608c80148237115c0424093809e0144700407780da0144003875d0ec21a8c6da8a4d08c2024c3e788d5100201dc10e81cd03a609a46d540778eb61d748f64015a33e01dc00a8007045e368a03bc077002a467c003822f1b5d01de8cf801500ee15e41178b0b000e36f40d0811a80ef00540038077045e36ca03bc0150af2050c117832d00ee001c3518db50ebe1d943b08d9f08b610f462281a12111050e00a8b0b000e08bc6d5413f8bf21eb208dc0071b5642243ea8db881371a546ae4073981e304c3158c0c805f198476440298fa2024a00ac015233d00964239200802b001c38386fb0eb61d743b08705002a388c7148da31c3a01b402882a1004a450c7198deb234a09942368e1b1b8a09ac01780291622026c04b8e2b178e38642b68771033a0ffc18c8dfb1c5a13b418084cd181100a60038da3088210f471283f51c55009670e82a100a238a4036875b0eba1d8435186bd1c5617e42308025234a09a46e281cd00e5009671486a31c5611843ad875d0d7a17e40bf8e1d000e368c38387030e0a009404d80a51b8a386401c8143033a0552012c2a100a21eb200ac00700d200540128daf1cca014409f80290f4204ec899811b08360fbc75183e90bfa01cc74e411b804a00a409d8e651d36001c6d780150e0e1c0c37d875d0cc2046c18c8e0707de187c75185fd22e9046e0ce81ab10bd00a63ad875d0ec21ae472980251d361a8c74e84610eb61d7435e85f91cca04fc0288069109600a40d08aad21f900a6425802500521d6c3ae86bd0bf21a8c74e8e651d36001c6d780150e0e1c0c38281af0236374401c814302ab064411a80c107aa079c011414380721a8c3b282528237118409f805100d201ce04d90fc8053009474d86a31d3a11843ae875b0d721afc00a83c500d21d8407d819d03561ff471e8aad02aa394c7328051049d009600a80070e0e1c0c37d80250f4200a46d98e6b1d7a318c18c8e0d0602046c1f7861f1d760fa42fe8073130a3ad208dce6b00a23af403487030df61d6c3ae8761065a074c5ea8bcf0ee2) (ReplayFast.packedGroup 6 0x161c74250a582a610442a94c0591d63014851c58f1d0923ae1b088eaa12f425c8518925019229a2851c0c50196269284bc959143a031c5b85093926601c448b508f92e618b44b8508d8ec21db2357c6af21171cdc3a950898e3a1d3283cc4970e821c3a83ac3db081541ce29481e0a07f17042ef4e858e760d7c7424ffb8cc643fc3b94fd98e361d327ebc195032600fc0424fad8852117275bc5c51d6d3ea63a084e89f4b1a542e186629e830e9c1dc80229e7b0dcc15386ca9d9320d44624ec78e623b0e3c986a29d8307ec14447558f2614b43aa45438a86016a75fc06504893af643f84d49d77072c1ba4eb99f520be47cd4eb78c7a17ba3cfc7370f3d3ad640882749d67195c3514eb19d623d0421c8f3c9d6310f42208fac9d5f3e9417e8ffa9d5b1e4c1ba4eab87f612f2754c0fd1f1204c47724ea38f263a8a752c2a704f53a8e32e86a29c0b14bc3aa45198a323812750c1cb02953a7e0e583789d3b120c2dd4e9ba0e21dd274cc6850ed93a5e15f86e69d2b14ac25f4e938d561b7a748c1cb1d1f01940a74e8d8fe620b2745c50f1b9d3a262e085e09d0f12642aa4e858f1a1d42741c24d066e1994740c7fb108139fe0e283748dd7210c47745218e66148486540438086021234cc6e90dd6134a211c1e303ca1c3a1e8c46907060f4434c84229cfb18041e74415815e105273dc0f9086939e615091569cef038417844e589ca0e3c1ed4e758b461602739ce730b4616ac7ec4e73a07e169c7eb4e7184fe0212737c7230ee939b613e8e6b83ae0982474c8e911ad39a61e980229ccb127c6d64e638b82178a730c43d08723cb272fc6cb1cb71ebc46f4b25964a0f22093cf35024e3c7272cc67b0d0210b272bc04501e9395630c82269ca71a0433a40ab815602bc78f4415809e1052728c0490045393e2e7873f0e1d0a7614e81d3060208740198352830f0a4c15681872325393623885fb0795392e19d82609c9319941a2824706790a1614280849c8f0d5c169833c9c8b01fc0cc4e438a6216da720c5350eb138fe0e58e189c7b0bec7ca4e3b8b7e178271cc6050fd6224a71bc1fb199938d606e82ec9c670e940114e3181ca0bb2717c78f0d4503e624f855081e703e400b80f29c5b1a5c3ba4e2b876217ba714c345184d389e1da85ee9c4b1c242f74e2389320782710c4990979387e24190c49c3b1e4c3b64e1b8cfa1db270cc5b71c2f06b41ba4e13897a1bfc3aa4e0f8bbe20d44594e0d8f1e1db2705c6850dcd382637e85f09c0f1c2c2fa4e058e661d52574c5230f2a12245748e03834216ca700c499097d37fe2418dfd83961e642dd4dfb885229326fcc3af098537de29184be9beb10a46f9c6bb0ce537c624c84c29bdf19342f74ded859a0bba6f5c2cd05d937a62e381ff0be1379e24c8de58776130a6f1c5c70d79377e3a084f29bbb1a4c6ec4ddb8e820c4a6ecc797057e1b7a6ebc497098137561da84c49ba7080c1784dd18f3216ca574c79515d1373e24b84be90231fb44084dcd8f2a223634382bf1119372e21485549b93148c25e4dc7877617d26e2c741021e0c4a6e1c7991b7b1c5c3b64dbb8ada15426dcc6970ccd36de3cc81c906e936d6214854e9b671d040878db18a3e13b26d7c741021e14542764dad82de15426d5c5cb004536a6032840e9b4f1e5c15f83789b4b07ec2c14da38f2e1db26d0c3990bbd367e07484c29b1b172c2e48022999712642a74c8b80da01ac3334c898de21db2643c1690aa1320e07582ee9903037c25f4c6f8d023112634c3b50979318e23a8c4f8a4616ca625c2bd06f131262e385f0988b1c543b64c3784ba0cf2617c2cd06792f9e162833697c3236c4594bdf85720dca5eac5c10cd12f46028886322aa440c8ab800b042d2f3e0218082979b10c421a838708bd2f261e58bc7901a016a5e1c5cd0ce52cb656f811b069d2ca601683cb164b20348f04b238072020a588c6d50d6d2c2e24f854e95c31a3c22e4ad78d8217ec3524aad85f603fa553c30101fd293624f85850a9d22f633f88bc9313133408242eb8baa0baa307c01f016a02dc1ed860f0c2a1c3a4c2c391071e1c3a2a1c543042d0556180815514020852482c02b00b923ce1658ccc91d71ce43c5858b0ea1239e1b7876c91cb1a0433c48e38b8e17ba36dc67d0d5a19da36bc6db0dae1db2013c095004e478246ec53902c523563c6875691a71a1c3b648d186d61db2466c0f101f202d466648c98a22125c0f048c78b5611f245fc37d07910c2e3d982c882fb009c0be8056860b0c2c182870e917b171c33c480390061b4245dc77d0d7522e617e87a2916b0b141984287850e1db20dbc5a5099a06dc88f8100915f134408248ad81aa07cc01148ab90460ad2454c38507b522963c683789147076c107489f8bfe22661be83ca912f1a0c145480390061f0c191489189121b9a446c4850dcd222e340876c910f007405d82ed041d22161d8868b216e17ba441c2fd10fb1b4450087a28f3b44743d141b58f7e06d2033c26f052601ac03380050f391e9e3d391e090ef0e2c1c4870e90df47843d387a290bf1e1c845485b8f1e423242cc36d0ed90c5e08f87a2861f0c3c380831690ab086c428d15307951f063a5832680bf013402f479d85261e72033c0670f81213e02890fc8f57014c3d5409380a2024a426c2970569058615081608fff))))) (q (q (q (ReplayFast.packedGroup 6 0x472695691c123924ad295bc7110f1e4232840d0810aa14ad60b78195032e071407a52b385a60d5c19f52b18e7e46ba957c6ff0aa14ab600e8262a4ff0d6493f52aba54e4aa4527856314cd4aa62b2856b191d4a9e2b385610ad22952952c7611b461bdc951c1730aa14a86538856b19314a7e64a856b14d94a7674682e6a53718b484452998082020a94bc1ff05154a561228b2305214a4e2e286390be14a467a085eea51f129c0ba8550a51b0c74514528b86ae0dca944c69f1cde4a1e1a28372a50b1cf430e52838ec20b4c7275281871a10ba93fc5510e1a0cfa8ddd1bb0ea149f627c8a76a4f71c6c3918d88a4f313e469442878ec21e5c15e828b051a0a1c37c8343034a0cf293bc393086949d622484bd0936126421a52738ab2270a938d06d097a12fc1c3926f81ae008a936cfa517c2490a935c52b09792d1e4b1831f168d49a618f8b40a4cf15cc68c5265877a367a931c31d185149864598835207d497e0cd85b6a39f1e1c8e7525d875e0784261852b01dd496e3cc91f3839247ca92cc9cb0636305292bce1d1a19495638887910ed9494e2508022a4a31d84927c7131b4547160b391c4a49b1e343a9524b89063742924c31d1821491e0f281d70be1491618e8bf4a48718bc844524187623ada91fc69b0c5e2bb291ec6310d9548ee053829721ed48e62ac8b94a3ab1e341ad91d4a28707fc2fb463b8c76450a91bc6fd1d8548d615c81ff052148ce31d8ec6a4631c8c34d8772a45f15645b7522ba456342a916c6510bdd48ae34d8d02a45307041ba52278d2e1a7c6bb52258d2e1a7c68252238ae215cc66752218d2e1a7c5d8521f89461c3a90ec5771a4d486e0588314a4331a7c57552118d3e2bb27b4c76106ca4842259c4b31ed138363888e0ca42f121c5e652158aee3aa2909c7950b7148463c48c890ea10cee3cb82bd067647128ebc79723ad483e1ac833ea38b1d846d183590df20cfa19dc33b238938763888e1ca41b1a54684520b8d2e18c457552099086481e4598668a40b075c2fa52019fb21d3438f8b88a3fb11d422f51fb81f613528fcc4830a5e16ca8fbc69715d947ce24185b8a3e317148f7c63d0be147b634d8e6ea3d70af48b451e9863a30628f3cd7f23cb0c7460e4e739a1634346878d0319ae18bc27e8e72a3c718bc6dc91df97c242228eec2b90521476e3258620a3b30c7451851d7857a0dca8eac77f0ea21cdc5e451d3863a2fca8e7c72f0ea1473618e8a369fab236c3a64f7589fa267a7b6d1890ee93da67b58f750b4e3de2739c69b0ae62baa259c4f51ed2168c2d58e7309663db27b4cf69207a16947ea4f778e422d1a7b4c4b31eee16947b447e985261fa2456c2011159221e05888869c7318ac71c513f8e4644fa02cc0a100b136ce24f8db28fbf029c3ef4e7980a239e273ac4651ce92b5e2388ad682ab0a840aa40678132019a8a8c68322a141e638a90789cfb11c473e48918f2a2242426c0a31099312e3cb8c4aa39718ac71d48478f22211a873c78d21cd14663c885188d5f1e2435750bd8cda42f23f3c7870fcd47268e08084a38f010410751c583360dda8e1c431085e12641c384c2a383006413151bf8c021eaa370c65b0dc146f60b785510e1a0d0a8ddc701067946e60f58278a36f05bc8ba51b58e02212a8d9c63b0d4546be1698310a35b0a9c1bc4e138ed2384a8d5c511097946a62918e20a34f0d6c3ab50e786be439a8d2c8c30d95235639c88d4a3471c2c31151a18b8e19fc2f8519f854e090a72cce590ce9466e08f9128a3330b3419f519586fa0f325e4c66f0d6d1eae5e487aaa327164407c518d8f161d428c3c04501ed46062ad9180a30b0e6c73151818ad2159c529517d8e521c7c3928d96a2f73b542ad8567131d3b564d0855f123904be0978ed4a2f3179476486ca842b073c1508214a2eb12642a851738e1e21dc8b8c5d100452bae38d8aeb0ee545be4bd8963063a27da8b4c7970dc545963378e7aa2c707741315161826202748f0439f806e17741cf515b8d02174c2138672a2b30754113515184ba0a2a71cc5bf1c761a6c71c514f838a1e341ba4f659db204947b2514d89f613fc2808cf4a1db1804876514b89a204028a4c5ef228f1c2426151438b8a17ba8a0c1cf042944fe34d8602a27b0a6c8b24ed39e1e110476950f982de43e289dc6990c0544ce2e285f0a25f1c2437e84eea25b16fc2ef5129854205ea312c7972119188631286fd0c41379624b8de4a24f1c6c3b95125885219ca891c68f00fe117a20ec3830839447e0f585e4a2371a1c33e842e9793004c0028bc88f371cbc3cd5119805a47841cf87b70f69445e346876ca21f1ccc761510d81fa3ef2594c37d1651442e32e87589db704a476d510982423b5276bcedb023a3b5a7b1c131025a04947b14105843a280408251078e6a3b0a882c16f0325381e34682091c0e33323d6c5c50c4507be0e7885d10c61eb488187cf03de086418e863480b31ee44308059079119c633786710c39025e09280968f571eac10b50fd84d243e6169833ea1df073c876c2a3042d21ae20e839d10ae21aa875c3870859439e39d8756a19702bc08250c9809e2b7a863c4a10fff0e5438746e5808e0f0c25d840c8dc31b843b486e48fd31804036866103a6213c10b87ff100e0aac3f486a4a16f0f0402285f4980b1c7c3908c04a157) (q (ReplayFast.packedGroup 6 0x47549c0ccab270635128eac3af23aa4e049c3855920e635829c3c6ff0ab2358497e875518224e1618d89c6a70335149c091d51afe4e1426180df13a64bf418d8c1ca70b47546bf86ff25fa1d549b853838aba32da9c0c55f15214de63a785eea3ab47541c383af086547569bc831d06424e028ddd1d50f1a46ea9c0c559256e30444e3937f9c8e0d5c06f916309861bfc8d7537d8caa17ba9bdc39508694de621883af086a0e4c26184bd063a0c8460e89d326ef391c1ab813d22c60c3a9bacb9d26e715645c84cab8ac6156465552b78aca4ada9b8cc1d0636274a52dc5650ac6296a9b7c68921194db665b856b152141e63b09078a4cf15c4933536b8ac6156465352a3893241ca143d2a3050e10c29b4c5c31b114d9e9b3855d0ab232ea9b3cd490ac632ba9b2c6ed05cd4d8e0c58374a6c34b2419e535f8e7e1744387535d9aa615646b8535b8aee15c46965359a6ae35242af8a94a6af15642b28a88a6ab2d742ae8b8a850f4d0c1434e0f8b824ab43168e0ea6a72e6c2ac8b8e815b4d3c38080aca6a32e5c2ac8ba2a69f098c1a1534d971a15645cc534ba696286c2af8b8aa69715642b28a18a6930c7499fc32112e132c699f85590ac632c29a3c31d268b30642ac8c0ca6871c549a0c6870c494cfe65e855d1a954cf6659855d1a814cee83e874ca0f30b4c83c53398aee349299bc70b06794cd62b58b668bc720ac41a82e7264a178a999c31b17c928ce18e8a32a6630c74997c321122d4a8e143849925454cb618e8bdaa657172c0fa85f0a653158c54746398d0a171431c85eea64f1cf438753258732030c2615323974215945125321a642297c2b18a94a64315ac2b28cbaa63f4c7c2b1856514ad4c7e659856b15194c7698e8cbd0ad62a5a98ec5630aca2982662cd730ac6331298dc2f9116620e43025317a62e2d7498cc56b14354c5e2b1856514254c4e5af856b14394c4624c8049245f01142614287a6220a1c3b092058d0e3832717c2bf047d14ce34f92ad21fe39ba1b2c6571c5d0aee9028262850f1e5c15d836526221a1c91782870a664c4c98acce90ab233d2989c3650d0e1e5c14385330576189437892cf063a4b565f5855917d90cee578855915e50a1e343833b050d48be988836505762db496a922ea6230d94218530f8aba3262986d30d0ab2157c533530d99be1594532530b8cc643fc89351dfa55a18b48ef4f69a55a43fc98342bb85760d947b48430a38b15a48e24f698d0e3da215dc36505761a1c2185309863e2562542c1c50331153618e8bd885770d942b482bb261215342ad879522022a12984c2bb06ca494295bc559150948162e59204a4a3156c2b08d44a3d7030c17342bba56e0aea8e2c55b0ac229fa299c54d220214ca15dd25105752f363ca908c85770d948e2854d05762f3490981c90a652f369849180857747143ca856906ca10449858431090e16cc27a91eb0d262f3403f855b15022a242e086631166236c7ec862905762242985d1c50ad20d942ad8567151632c424393098392484a983c69f0e461dca982c55b0ac2352297fc31d15994bc618e8c0aa57f0c7456552b186ae4aa611192b0a38b15a41b2855b0ac2471453f52a580ca103294fc55b0ac22e2a90bc55b0ace15846524dab8ab615846a5454d890e10c2299c4350036020490b436586ca4a94343868925e24a7c97f92a50d121a1c97883650a9a1a243438a4f1b5629c497e8a2b0ac6299c299831b12391dae2688f368a9b153497f92a506ca15ac343868919324bf45eb92a90a660c6c4c5454da5fe0d9495286870d0a1a243b593050ad64a3c98081eb257e1044723854d048e324c5ea862d116620d471d53058d121a1c981c56b15c54c062b58c90a5ff4a94344868725e20d9497dcb570ad6285295ec56b16ad1906310822f08110d96952876906ca19028ddc35b2375190695286870d124bc43208569251b159c52d46418ace1902299c7690a664aea941c7cf10c5190697d9283254a1a2434392f10ad21a14343928f0d121dac3b4841125fe4af4946864114bd4a36208876b0d121a1434392ff251a4af6342868714ae07ac2e0876914b24af4459882b106a0b9c2f082c30c5a28a47598a5ea5ff295c0f584110192246c97f930114be14d430453018822295c0f592ff251b153494652ffa57a22cc41a84b51cc54bee95286890d0e4bc42b392faa5fb0b4c72383570e6a458c18852fb8d0e1a2497cc56913f94a0e95286890d0e4bc42b39282a5ef14d488552838d0e15a4509454d8e7e1d849598e470a9a4704211928300454bd62b38b32a5e715cc3b952f1a39246f2977c56716c14bb62b38b6886cb05cc1b285510dfe1d42975c561145d4b8e161872b0f5136ae18e879714560d5c97143bf8bee17c41df8daaa5d30c745f652e786ae4b963cb92e3857e0dca970c56516dd4b7e2b28cf6a5bb05bc2a887090e1a42a419f85f5089e067c0ca52db8e7e0c5296cc49f1f514b5e2b08a948d471cd435152d5890e070c90952d3863a28ba968c6f70c494b3e723835725914b363a0810f09d94b2e24385b89d671cd475952c9a2c646ba963c2471c8d190e24286430db94b165d1869f17354b0e41a85e10c523b0a960c04101114afe18e8bd6a57b29849568a58a577072c2db52b9863a2b423ffc3930ffd4ad627c85031a494ab62e1869f0cc5) (ReplayFast.packedGroup 6 0x158c2ac898e97b3158c2ac8bd8a72710d422e51e385760d6c8f1537b840a17ca9bcc06f23f943061ad90c0a4b31c7c3908bfca3c71c340d3833ea17b0cf485e870ea3570aec37f91398f1a0d6c3a842bb85763f268db8e4982de47526afc31d064225d2655c387085d18ee18d8c208a7f1a5c8934443863a4e4a15dc3b5057614ec2cc42bb8a7e110c1da82bb196114ee24b91aa85770aec29d868b08ba156403d868b0c7635a215dc3b5057632c24a4c32112911d3e190916e85771a2c2ac82bb2729168602791388a7f0ed429f454d9396434469045418b861a7c7248e6e8a7f4ea48f184430ec24dec29f93a519561a5c2a085730e4a1dcc47887af26ce38743b486510a9a1b342d485290f421acc832454d854e3b0c37f87010dfa0de426185f3031642a22a0d367273e158c64e453f8a764dec34590b508ba11d403d85411abe1a5c2a6863b0576415460a85ef0e4e14fa2a6c53b26f61a2c85a847508ba01ec2a08d5f0d2e15cc29d868b08ba3f2403d854d0b3a168492c874f224241549bc8fdea4b31a2c69082bb21a24962916c31b1395357e03d868b1aca18ee82a922c8a83357c6b0939f0c76415468e8d570bde15cc3928540a753156422153a78a52442a8f1c44323c615642b18321273a263a9d2c56319594e8e19089c6a73b037c9c8c52b09894dfe38d869b0c5e42c2542c0df150948ce39f82230b8a18fc30f51e38a76110c9bd868b216a117423a807b0ab2478c919869726fe23048389127063a0c842b982bb12da43445fd537f8d9218a482a85eea4671a2c15d831d1825478e34582bb24911506314853d8d3642c2221c3b50886352c29d85411b0e32c43b091e31b0a3604345854d08ba18ec3a786b31af6063c34a853ca3c71a1470645418a8232c2124c73f0491150634582bb2591110e9ce8541076a110c6a492fd1816478c262852d1ea9478e06f8f5586362702221c53b26f62c246a38697246632949788d470d2e4acc723824722c646bc37f873f097a130c3598d4309ea063c8f1843f888610fc7aa51af86ae46ba919c68b216a117423a806f00f641546e385ef03d218a436488c3102609e41238e470ca64e4282ac7090b96172493784c28a830ed49ce937f26f614ec2a090550d2e15749b3939f193e15dc39284930ee623bc97e8bdb0586210c2e19233196941562ae8cb88a8342d4345845d1f9211d42a693a30d2e14f40c78de50e9e15043928d2c9f93192435945418d16130c6f2870926b617bc29fc629216114f629e90550a7e3f2229ec53d0a823f429d1cd83273e18ec69586b3244e35dc2bb8f690a823f440c7874f898a130c3a78e24a6ff0ed49bf5387891a12f29bfc53b270e0c74190855d25ba4dfc4c853a18d2e236446b88b120e236e429e9126a70f1a2c22e807b063a0c8415d896f01be130c384938720d94e766a2939d1afe1e4c2a69382a73f125c28984bca73b0ed418e8321183a4dfc4e953998d3618bc364537b8e261a14312527f876a18e229dc53b2483069c8eac1ad218114ee16f853a8c931a2c920454d8e261a2c846453ba36e14ec21887130ec21a2c1dd937b0eda17bc3a79275097a131422f818f23a914ee14386490a7649fc8db854d0ab235a49cac31d182d15362b18559272a4e642a69366a73323249cc539b864225b29ccd37b0d160eec2f786290d2e10449cc831d1a4215cc7b48eb71ab54e6660a8bfb272f15cc27e8aeaa72b304c18e8d64a4ff46dc93f538f8636275a29dd1b70ec214ec70e868b0866008400d852924e14b76605855d17b514ee8db927f0a76361c964c31d184514ee14391b7259249fc96e93910c9246dc21890d108221a2c1dd937b0bde4e541618727063a14ec9c7539598424e4e190896ea5bb46dc93f92dd27234bc46a452dda36e10c43248287236e4b2493f84110d160eec96e82c30e4e14ec9bd85ef063a4e3e31f8d788a773e942e18f69116614ec42152dd8d1610445fe85771ed2490460d527fa4fe10c2964c7611a8e157465c868b1c3a360c93f831d183d49fe1dd868b05770aec72347358e6a0b4c9b050738d2e1c943ba46498c9241cc739ce730ac24e3a8ddc3571c8e1d049644e7399e215945364649850e46ec8398e730c913b1e3238ec69ce733940b7927e9a531c349074649850e39cc8398cf11ada4e2c6bf8b1903d649446c08d7d02de399432485511a5235d438687250d36472c19f8893068a3a6a324c73102de46f42a891630d721c243244e73850e46ec96e93911ce6296a92bd15f081139ce1439073272239cc2b0868b0ec2495a739c5610e8a0c741908bf313520d5c7239163061e46bc087873f1ce54e4696e907319e24e3e2b48a90a5bb41cc9c791c9a37a472434592dca71f41cc9c6d37719cb15842ac8ce4a6ef494467851d58e121c341c990a908661a2c2fa5073850e46ec83951c18e7e4b3a839d1d5236e47049bb8a5b23aa46dc8e09377093215948398aaaa6ef12646bf907326d9470614391d5236e12648e0938b26ee0ebc52d5377898612f42b2831d064228d49bb8928a71735f458c8d6d1b0207ac318831d064230744e983571c8e458c18791af021e1cfc6948d7524d716fc8e588930fe641c43f588df246244fc2659242a3830ed48ea91b7251e1264261831d064249ac07789752382391a9c4c35706e94e1e0fa8dc6a3ab))) (q (ReplayFast.packedGroup 6 0x34a669486eb00e60aec86ac55b1a813d5618d89ce9d373a6c46046eb80e61bac7aa8b9d25fa34a49288cf10eaa4dc2839cec71ae93d563758073059a5054176816f01d64dda375d0cd1a5201cc97e86eb20e63d542ae8b5d17b6485c3aa831b13213d565c58c0b1eaa485a839c6eb0f261c4415d82cd282a0bb40c5908d06f20afc34846eb9a52490497e85c100e61d84902907321aa489c88686eb157d44360398d2925fa41cc92090d5244e156c8868bfd16fe33443aa831b136544360398d2925fa1d8490290730b82490486a92270e4a124c2bb910d03d64e143b988ed11de2254a288e89183e18ac7638c1aa70b3b1c39a510d80e634a497e924120e643543b09205244e15dc2ad859916762e7c5b786970eaa44344ab80fd1d8e1acc7e2522797162c2468b8c0b03d61c94161921519be3d563aa8f54a42b170424787a91126209c73184b505cd1bae5818acd0dd62c6a86acc23174636ac3aa831b13b141ce3b092051a5249042cc92fd0f2601cc16690d5282a443466682ed03d203ac0c5837906ea0a9c11a83451b5641cc2ad8cd117da48544d15073961241cc9138d469b5736ac67b5363803a4d8a913c6970b8223b44788895102622c43d78e6304f6198ca1786cc8dd71c9424985770dd541ce68b8d4720e6352a754c07b033134760b78425286e478a39ad22728163612039d0cd05764bf40398ea91a524d3467087550ab24d1418d89c280e74bf468e8d290ab201cc6728c110eaa4e12039c2bb1a3a514c694855925fa515c3aa945525fa1d543b08073240a2f6418d898e80e715cc2ac92fd28b62b2c60981eb0e6a23b444a8ec700e63a22a2dc7550ab2516c0f5831b1275516e2b985c10ab2516c4778735260e3b1c6ac545b85865144a2cc48d0bc5515e68e94531a5215642b08761242e0cec911920503d64f8c39a88ed112a3b1c8e58ce2a8ab2fec18d89b0a8a7347497e92411a5251143aa8559182e0c6c4e6545185861cb4421520f82de483aa26c5611a1d347692082bb0ec251346948599277e347490293aa9a3b1c443c99431211a4bf434885592852443468e544f8cae3902694c16f1a5250d2a26c1672829512e2b08b7aa88b15642b08cea8dd70b0c3754ea9a5fa1e4c92082bb059a4354a0a910d199a0bb40b7818b0b320de411a85591aaa30344e18d1924ce3aa2886c1a3022a007416d934e8dd71baca0347558eaa1bfca224eb3803a42f268ecb7d1672255429484ff22191cd6a0387348f0b1ccc28e87848f1f1e3c759477983d2333239ad44b1a3a2fec34b8735068a1de2a25c725184e1dcc1a286970e6a3042a17c06f07321044a174d1f8ae215cc68f54498ac24b52a23c561067509462b88250a88b037c29684bea88715c42b989b0a8831704332543f8cba08faa1ec1eb04f23a24a1dc805113950e621291e2a86f036c03d8196a86b05bc8ea8daca86711440ca53e38ac24f8a670c5610ab23382a18c5610ab22db2a17c47508b12c862e18b20a85b15b46d6541382de504aa15c53510bd50a61d7939c9d0f05bc74354278dce509611a8408a39326141ed50bd83260654724c03f01e938ae3b090bc8577509471582bb1c924722a12ce2b284705bca0a50c182ce4302a10cbf5283f0c7c4d5541d817a0452a0dc3d50c3943d620890f4a833080c2f9541788220e6422b5415859a504e8548582a82315cc91850bb892615bc85d540f877217ca65eccf70ace32f2a06c5671971502e34a8d7aa8130ec422b54058ac2158c5ab5403a8061584a0254078d2e1c9c3b954058ac63262a01ccf50ace32eaa00cf410be54ffe18e8be8a7fb10bc2aa51c982de47242a94e2b9c560aec90b53f186b646ac9f88b38a7f74e6472d92429bdf1a146f753f98b8a17ca9fbc6550be14fd60e28da6a7db1cfc9f652938d0a4a4a9f9c6850bed4fb61eb8622a42f485c9f653f1863e453c4aa53ef810a065a9f6d3ed0ac6156464653ed991e157466f53eb840a17da9f3c5911cc938ae345816727ce195471553e999ee14244d74f778e9a3f647bb5085833a42129f3c70b0b964d3a9f2cd49092233d29f1c55919cd4f8682d8fdd0b4e418a9efd1e306794f762ac8ce8a7b707149ecc1930346052a9ebc1a3029d30d638d87210e3a30d29eac16725650aee1da82baa7a72e5427e8b7ca4831cbc9209138a7a32ce49e7c31f12a94f3659d831f12ad4f2e27a84c501be4eec5d08b8709fe25829e4c5c30d2a199259bc7210e3e2cda15dcfc905754f1e35c861ca78b0b349e1c0eb05d94f0625e87691c494efe9df8b970ade2e229dfc5730ae22df293bd27712bd4ef61a28370a773256c18f8b3ea4ef0c7c5a142bb857649dc9dc80eb276d4eee9dd89570a022dfa9ddc50909fa254a9dcc4c30e1a0bb415d9277276f4eac9aa53b5891610229d9c19f032549de34592770caa17bc2fb870b0b9242a40c79392a4ef1a2c26284c30e1217bc1fe927708ad4ec634b8aeaa75f17bc9d6c7090b96172426180d701d2008a9d5c5630ab22d6a9d4d1e3067d2c1e4a384ff160d4d8625f86ff227206849b053a5939613fc690539fa3c6008c9b1c16b269d0aee1da82baa6c3010c0cc51e385b20b6c01151ab85a60d8c39d9360857746ac15d84c30f1a0d6c9b190c0a357478c15d91ab236b46d489c51aba356130c0c582bb272b1e341ad8374931f) (q (ReplayFast.packedGroup 6 0x110c2a04e0f961e32ec2a082511f924f5497f81eb063a383c3188c1f26864b72707d25911a6110c27a80df27b532ee1288073161e150465d90d113ae46ec31d4cbb8a8209440398b0f1f9232ec7078c20997709440398b0f1f9235242a08b1d03d6391c8d591631b0e15748d7935b19761cfc9a18d791b0618ac71d916d260d383e9b3831b1c1d438639e870f1c5f173c8b841438d0e0ebc0a14e0fa852275a587c54104a20aec8608c99161e4e2c3cb8321063a274c60e81c527112c3e9078e0f193243042a08251161e38bc974855b23764bc2717d2b9038a369c8378e2f09f2489a717c6310b822bcc6688cdf03d615dc2f0916d0a7d2c3e587831d2376308a707ce0f193215041288e2f0e36438490c92e8a1c31c6c87092198642156c58489c103d6071490c88d2a1c31c6c5798cd119be07ac2bb88d3241615743148cf3111a323a717ce0f218209446d54e0fa1823264128816f25660d0c123833f068a42a42a0831d184643847ec86290c6238bc60f4d638ba208843114b0f99ee2c3627c8d2e8a8309442a08b0d27862e72586c5410e2a358c587825126c601cc3b0929b1f922e2c95f84f5270e125c6e784bd01d20e645868b9b1192383c20b8b5ca70f4f2c1d79354a57f15047e4825125362c3c6b18d29a57e434469452bf97162dfc2bb920b173e4d0c9aa529ba786150658782510a822e749ea8e35183a0c7c4e9454184a215045b7920f253d34a64ab831f27aa2cea2a0cb0f1ac609449b18761253638d495c920f199a07a46948e89112641c43f68541257e141c9b0c55b138134a695c87170c5a4afc2838d2913a14afe38b8cef1a5334a4a2952b98eaa334428089a2a5372c3c6b1871b04a24f5471a8ccd05da07a485488d3031618c46d38c1f063e275290cc6311b4e351a8e0c399270d45ce1d484c29ac72c3c12890c1174638d44ec93d5063e308a587c25100e62c3c5d04d578ff21352587d3c3193109462ac8250961b1cf48b948d5863e257a2a6c0fb061d09462a68251241e2c34868849711aa13d428484bd075e263a46acb0f161a0944868920f0a9a4e8c12891bb161e09449078b0d0e2a125c46a90d10a9a355c38d8c0f15960c7c49d4d57962a305c3908c0e961f09448dd941304a2483c58690d112aa153418f8b38961b09448dd854d28262c349079260911b1e5c4464b0da41e50c23cfcb93063e369c0e2895484a31534a09807325723f249ee879f04a213d427e945501be0c7425f8bfb0dfe4b3a128cd2306ae391c8b191af0e7e09445878d5703d616fc316929b20fa1782128c71b1ac6234c0f5825124322c326b1c62d0c624b946ac4d23a4921c6c95f8c0f83d60c74469863118264d0c5ec479fa5723f242a6879f09ea13f4a2a8d2301be50a49b0939c8f3f01cca09854d25723f249ee879f162a358c69181eb0e3e234c18e862d182e47046ae479f80e6504c2a692b91f924f741ad91ab28ae492495f81eb063a234c3168631181e1e7c60953dda7a62e449f88b97277e482c5c9934327554ae62a6941327ba4ae4a18942f1c8e458c8d7873f19ca501c38d945f04a24ffc586545f83d6234c31694598ac2338aa17d249257e501c1ac871b03d6234c318831d25ca304a9ffc69f0c5a2baa95cc54d27ba504c0b792b321520cfc1a1942f257213f428193fea57305bc95994592572091c1a2816f2566438418e8fd90c5218c47178ad2a8b305bc959871b03d615848e9816f2566234c18e86290c6238bc5fa542f82de4acca1a86f7048e1584a028b3516d62dd49a085730b8250bc5bb5415854e08fa870c8d911ae22c48388bd521c210442b68552a80f13f42818cce9d7b13f42818aee9c573af446b454d8ab232640399413280e483c5ca854d237630522a6c4c70636153246ac35b0e7238ac46a5407993201cca098fc91626358469085c128be2e540f58573280e3054723824722c646bc39f8d5b0d3e505498354078e4a170438a82c328b2501c9b393411ac9517e0398c991f9235a4a2ec1671095516647688ef28b2233aa09d3c30ac2504aa2dc9c7063e3042a2bc71f0e422feaa2ac4fd0a1226c2a29c1f30402008aa11c73f0446173c1ea8622a827326471a93d5282650864d4831f17e5504ea098c9927ba5084a2985092845514e9ea8e35134225a42b88ccd03d242a41768e890316224c6d39071280e26aaa11c71b284550869ea8e350c62333485482ed0316369ca1053dd8ac24f72a24c31d187d38be8b18e2ea7bb43049ee9444a8471de446953dda18232640b792b321522fe418e858316f5326603982bb1932502a056d341250202b264cc0731932508c9ee8ba128924c141698c210e1a05bc2aa8567197634749c7544980e6326490793048c871a1c32150e38e82438aa11cc9900e6508c98254378d0e117a9eec561193134a625085cf264d326603990c119ea32645fb8d29256532666868d1527ba17040b78359067e0d0438686f9048e36b42b68563285e32649a08d10a85f1a5ca039415a1fe1992a05cd71278b158467f53858ab62c229bbc31d173d4ba68dd92e8a6e3019420552fd95920c7455c5261863a5122920d2612881489e2ad8d16a21b156c6054c03863a300a694c16f27b9234e3a6907d1d111d5628384f913651bae3c488d280e70aec03986eb25fa30646948ced0eaa273c9e2831b1731) (ReplayFast.packedGroup 6 0x104433446ef964e07ac5d942bb8e1a50e42aa42518b82198a056cd1d1d6a09440398799039202b43b086ef1976305c38686f90eda1a4415d886c982f32ec907886d8ab6397a377c251015a0b3490786ef0ab638d4a2d46ef859a38d4a10425180e61bbc3b080730f32305c37c876d05a60b3438681c9015a1a4415d825110da33aa60bcc171a3b1bbc0394c179cca02b4860920f1d6a33ac039886d8f3207242ad8c17063a2e4c4368b9699d74bf468e8cea9d6b01cc3cc81c92711347668e8bf5166a3ad45fc4d1d8e420c745bb8b7b0c6234747bb4ceb96da339c6758eb583d618c438d88d2982f304c60b886d8c6247dc694834510d934766948d1d11a53996666816721511b8624486e09cbf49245c84d4fa8a63332694c6971cbe3f6268ec26d274102b603980ad0ddf07246d340ad9a9e34a437c80730ec202b4209c691210d02b6039841305a60b3437c82c10e1a01cc3b081c90f321db437780ad21820aec8f291bb1d3a156c5898d21100307ac90a42bb82de50cc2aa40ad80e607241668cdb1a1a0aec68a880119d202b42bb91e890030b3416d870d02de155468e90bc8ddf1e640e48b7917722e1c5a285c1091e1cb437788010906056c88089610ada42e2694c0730e0234a26a7c0731a9e482c75a84910b0a3992905cd4f00e6104e24187990392104a75ac51900e5353e6a78eb5241605bc248520b80e61e640e4934f0686065400c8e7106f13ad6039876124aa1a4432b88469a9f43040398d4f03923ad4243921323ab059c8ea4eb5a41e3ad48f9cd0d23cb156c6b04eb5a41e46ec75a80ad23ca156c66d51e58aee47942ad91e98e4a17046888b790d2e1dcc47688ef11625144a2092c717ed47962bb8e3527aa156c68889ad17ee1a5c07e91d29d6b483c0398799039233a45898d211aca1c9434b91e5172a07ac90a82c3182a391c1ab824706ee51041538eb4a3cf0194298840ea3cb483c6748d21091e01cc3cc8e3527aa272c60a80fd23a615b48f951d38e4a355c3b951bb9a2a156c6b451ada87609ea74ec7250e4e301a6a7cd4f00e538168d686ca8c8f1cc43c8852f0c8e1bca6a7c1c90f2214bc74e4d298f223812248c4910ab64c3a248cce90ace32ba15dc1c904a30d6c3c5837482b7120c0ad40ad8922124c66d4073815a0aec12880731ae2353c69451af8642273a694c2bb015a01cc1288d711a522e6418e93d5183146ae18e8b989f93273c2808d249a9f0b3416991e9173134a60568251057601cc6b893d51c6a306464cc31f139d094605682bb04a215642b08d4f1f9233ea608c16f2565094660882d3059a1c3412880ad057650d49a3934c982302b415d8c111f92156464c8c0d237602b46088fc90576156464c8c0d1c8e458c9b593431aa209448d58d19235e355427e873f24ce353431793b09933094405682bb18223f2464c831d2699348e2e1866499334f0c608479f89fa1e7a608c0ad0576483c6704c0f981e4cfc59e4c0f863a4c223cfc5091369150627e8cd284a302b403982bb19323f249ae40ad80e6094416682d30a8202b48f38b9c815b02b4128870d0f3e13d425f80e9097a0b641d2939e8f3f303c860879f015a150412882d31a464bfc0f5831d18464b7438d934311a618c460f4c0fa1821e7c056854104a20b345d18d231a511e7e039854104a20b345d0870d015a0b4c61082db05b2348c9b3926500460ea426180df271d02b63cf80ad1932150412882d30582303c18e8bed095e12c48b84c0f84a21e7c64c854105a64bfa3cfc54104a20b345b7929f0a8209441668c99015a2dbc283895705a62cec39090c117461704386816f1b5a15540e2856d0822369c7fd8697173d02b664c854104a20b4c056879f063a2c3e8868bec8f3f02b464c90c10a82094416986f90e1a36b42b6831d17da308c2b3920b17b64d0460f40ad8a8209441668b6f253e32642a08251059a0b4c59d872121822e8c2e082d90e161be4386816f1b5a15542b6841124163fec5cf8693015a4b122a0c2510f3e303c8e98b0f0a820b4c608454185a61c340b785550a82037c6af51d38f3e094469182cd26e53a5606f8e949a47094438694349977474c5ba4c11863a15646084c0f84a20b4c3cf8c99181e15848e94c0f84a21e7c1668b018ac22dd23cfc25105a62c3c3cf8b01181e348c65d517183d64a747314d23863a23245ec4cbb981e2c0458791e504a1303e12882cd05a62c3c3cf8b01181e43442ac93d0981f2c048b8825097f70c7c4a74b018f3e094465d8251161e2c041698bfb02de1c342aa82d3063a15842b18d1d17ad2fee2b08b15863a0c844b44b0182de09443868555161e0b3458085090a06254468e9404960309441668b0f0f3e4f9c732856d0df21584a028b7b2682482c5bb479f961e0944169870d286a43043cf921917f615645808b1509fa348a5fdc55928ae0c7460784fd17f548663cf82510e1a50d458791e585a649823cfc251059a1c34a1a90c105a62c3c0398559277e4f4c5cb8b3924161e7a8b8c2cd2861383e2ac8abc99770b64386816f0aaa1504074851124e12c3e0398251059a0b4c64c870d286a48e416d82d90ab24d9c60a926500460ea426180df245915062618197089e470a128c54104a232ec5878fc91a8a01cc6bf82bb23ca46ac9c59343270532ee70791bb161e383c8688cbb04a2)))) (q (q (ReplayFast.packedGroup 6 0x46cc9538153292310942aa548f918623b43658e2d0d2619d454850f79c122a346f18a951c9e2a4c0a0823d21ee524451750f7847a378ca4c8a950642523a0a0ca950c621c6c47f88fd042205041118a8f0b7e1a6c71c86050fee20e447888c5246247b49cc86cb052e43dc0f5949991e6286a0a0ca95145e0c7c18e89231436333417882cf0e1a03941138141035a0694a4bc551236505061b88141292b192c1225491863e523e03289229c9f1e5c15f8da7033e0dca264c31d064228bca46892280c338245468de3152a1c2c37e8ccd14360c741908a2f12465244188835714860b14a47870b21c629dc37e8311068a0c5408386f50e0616f4384863109922a3c9af8e4f00460184a49c64b0481132638d91ed247e23b447788cf1072132489f54919bc6382454a870b199a286c18e8a2f0642248c2de8a8d0e3623fc47e821104462a3c316948d152638e434d81eb0c0a1fdc41c88f1118a48c48f693990d9648ee232923aa91f2a4ca46c2bf291707048f7c35d06e138266f18a950e361dbc3278a9323de382432a932b0be217dc2de870b0b8a171c2e490f3151e1acc50d862f1fea0c741728a2f1efe011c01180b1062a0c4c10883450c0a39bc9fbc7f711e1382637e93f69bc7378c54686531c123b0a6f1d48b1bc62a4aa45cec7151e16fc391862b0d36522c15382b90d96281446188c51182225441c9071239618148f681eb05f2286c4798a2ea9173b1c5478793291223c494391eca9131a6c31585bf0e461fdc302943f842250fa6f1c793057e19646f186e6a3df1a5c34d8a91151e171c8f75487840623caa42c42b0a9d0d361a690f69d6f18bc5478eb70c920ed4a41ca550ace299a6f1c75907fe0912327c2bf0f2e4a4c32786df1bc617c2a40c79328ff44441b9547da3da45b48e5547b9d8e194c883906b047d51e60e28370a1ef029c23290f6a8af17043f987fb28ae1782702c6970e360dd41a28e2d11e21ebc702547780924e1a733c44d0915219e053886688ff013473342b1814e0ac423f87d510490e7e21c839ea8eb11bc45f547388d20e0c1e441e584ca09840f28672a8e319bc35c4c498cfe19546244de98d0619546f4546f8b8e19d2a36c6ad0dbd389e33f85c70caa389aa35c6ad0ce951a6344909aa8871b24a21903ea8cf0ed43468eb6a8cb0d14187405988e2073c02c5463858a0ccaa30c52b1c013e5e17d82f91f2d517e16287a8a8b719748835457a88207a4123828aa88b1a243cb82bd0dbd14d629a90daa88710e4128543b854e0dca88cc37d2231508e1da8eb69c731c8c71c47df85321f7a9d1c07f15c14c363259422911b196c44651c58f3244028d9d1c52619371e3458dc69f5b1a047d6512b8d1a4e8a876c04f225538fe3cc8e3e964b1cc48d9485185f2085202cc60110a243b2001c11f00b24264753801100062c92a1cc06908292f365e68072a7bb1e2c9ee54358e6e4fc2a19c5230b6d50be1b08374a8432c443bf54138bde4cac7a0540785a20bb29ffc527097d4fc63c58361231a4f9e0d08374a577149c95d53dd8b0e16e236ec6bd0db94dee16b82d50b8a508c7a0937b244d23a64748fd88c4f19d483f8626a59b041c18a4ddb821e4b343868ddaa7b717241d685eea7a71c2c37e831290db1c6c43653d18c2e1c3a9e5c1c903314f0e2a781a70aa94e8639f8622821b04340a74fed9fda4e847f953a38b9607dc2f85247a48e09a272bc199032a02cc72b535b808e03d2690d35b1a42352290fc02302d64ea28f4c4a1072d45f68be91e8a3172dbc106c55b171507e610681f8991f1424647500f849a09d207cc58501f12c1e5838b1c86ab462c1aa4fe9875a126c2614fe58e7a487a65ed29b19793d460d6833e9e9b3d348078f5104e23fa27a6cfe504da09cc7a64fe59e9209bc7f253a18ee23fba9cfc56d01f1482e0b6920aa71f1a4c1a28aec9ecb075c133411d9eca04b408e8ee2a71706941ba4351832a06641a880b3034a011c00a9387870e008a9c1c50312f94dce9788ac486a300840d2835100294d8e1c9842ca68f1c34176512f862a06a4188486da2fa21b275ac6fd1d6a44ba9a0c16503260674060533f89a21052974c42508ad07e60fc92c525d14c3e39f92270e1d4bfe1c292c49b5751146d552fd862a02f438752f196a609345dc52e981aa0bb2963c0d500454b1616782d10045489e16a9226a57f06ac0a744db89c2136c3874149820e052295cd067206a1dc4831522785ae008a690c5731a41488e9119226a53b05b42aa529b8ac2158c64d52718e82128c16b870ea4c341b401180d7097d06f60de81aea4b3043c187525581ba0bc2924c70d062148b661a874ca44f33442bb8cdea433510c4e08577136515164e6856f137d0f462a283d0a42b05a42aa4ddf8226377a05ac0b5016e1c3a74ec71b1d39484e16b8310a41f0b141618bcaa417129c2a851e98e3a34ea8eac6830eba421a70fd1d509f2141c4d840ad80e602b427a87991c3d42e685c84f90a0e26e28f2c501135547564d08501199d430686084f90a0e24e2860caef0a0224da85cccd70a0226a2853d0a7185d02b605680730a4601cc3cc81c923aa16da7bbc4ef1d6b06ac27442bb8e1a49940b782ba9ccb1c6c3908c3e9cbf068c0c94d1d8c5a18c45d84ceb848e19a265dc6ff03c1305e4e5855d133521b63918d388cd3) (q (ReplayFast.packedGroup 6 0x248c50d8ccd05e20b3c47f870101c2506c011414180c200f47638a950e361da40a088c120e21dd41a283751d8e2a5432588db048201940ce8b2c91b73b1c54a8223145e0c7c0e089228283018401e8ec7152a2a4c546923d054e192c0a0823e8f1f1c6c46188ed247a376c3ba457b952a2a4c54686310e361da454886970af61a3c50285e7118623b491e86599bb638b22f3c89511623a24a2081eb049a286c2c18a428af72a4c5488697152a2a34318871b0ed2295434882b906e60d1471688ed11e2225445887af288509d611181d98e7e15ea01ec76f1c12286c13a8ec7152a0c7451782230e7e00f40ec8a8d0cfe18fc2f3857b8d72187a0ecce0914363b1c54a831d145e00f454982230642248c0f4948b054e08d411b8e1121ee236c8d8403d8e7e088c34482bf0d0a369c3228243007a067410781d9062909d67048a1b03d22a3c13a8a93057e1a146d38a8d1f8e2a5432c878f0eb228bc18d8923028a10fe8ac824284eb2a3c0f4876f0d7e1a6c13a834528fa47b454688ed0d1a19fc102868b0bda22c454886b314aa022421f8fa484eb1a6c7048a1b03d21da41b982a7057228146f18a950af63f1c3178a43151a09d433f824d1521378e3b483731c12378c50d4e0983d21da41018a8d1c122a547638a8f1c9e2a4c8bc947d046e4a1a704ce0903d2080c5468fc7151e1da43b286bf0c62433c80f83450c960dcc15382351c2208a446d862123620f5434b94531522173447f50cf8e36080c54681f3040207a43b28fd911a6236454888950b9a1a042f288ff14aa0e64a29839b14ce4c3483684c3206328bc072831f1245407e1018a8d0c6207cc10081e90eca13d480f88ed112a1794744839915221a0452a839b1196299a80fc64b09ea1c6c3ba8e2d0d2643dc5488a2f0b9a0c7c47f892328a601941ea9285081629dc1d284f914cd3f1e3b4862d1c76224c83884c9152651f48cf8ddb868a50ea264c769057e19f49448a9080c301842648a1b1bb647f47e38a930f2e45aa7e3c1e904062a348fe9481152a3f1c5478e3928fa23f4108834505f229dc517874105960c427e3c203151a07a48fe9481152a18c438d8ddb03f62814100901f0556192c81890cf0e1617342e782ed1522514c06888d3110e248c0948fc6a19f192c76585f911fe514c1bd930d145e0c7c49183d500ca4a14826861d1e3629dc38082c91c621ecc53387ef09f20f2c2378aea91ff1c5c16882ed01a202d4491873f11fd40c632581fb0d2e43dc5488a2f0b9a2f0c33a831f1246439483f90cf1bd6299c06894530856156c53f501f84062a348fe9481152a18c46ed901f0c9640c280fd1fd29022a546ed8697152217345e186750c961a5c5488203151a18c40f9820103f643dc517831f1246439483f90cf1bd6299c0689453270e456c80f839b14a947f66ed8203151a07a41538237057e08a45499179152a467c547862123621a5c87b8a91145e17345e18675063e0e34736892328a603446f551b1a33e2a3c318871b201a48f446188c1112a41c42f087750b7a0be430f873f145d467e34d91cb1d9248f26edc203151a07ec10081e91bb60a9c11a8237057e384454988db152a45e67639107151e28bc8a2ce3905f251f246dca930d2648f431888c3118a23048bc889511b641c41cc91cb1d123f648938a8f152213d4207840b09160f5c7d68a770aee29fa6edcddb1c13393c5494ddba9022a5404086310e361a4c6ed83450eea23b447888950f5e17943648399088a47f452a4ddb8d7e1dbc1b881c1033a1aec491831f145e373e111830e965b248c18788ff863e28ba264c06111fe2cb454984c9152a1e3c517831b289e248a596ca43058a07a45968a95063a0c8451789231c1243dc8a28a8d03ea08146e783451bb63ade114948a9bb72a541908923063a28bc187810700461724a094dcf8e361dd447688291d6e0b9c57684b1018613d46ed8a671b9e29da8a2ce0921ee1c6c0f4914523620d143ba88f10f5e48f4032919ea36307a48a291b1151e1cfc3188e090d7e484c188870b05aa4c340328023048607f41539390a36351f447e834524b229da8a2c211044638e454750f78d261a6c34b8a8f1522088c39f8e418b9a187a704ce090c962a3a704c1e91c1223b444a91cb0caa2a32704c22d03d247b491883450ada0c3c92c8107034629dc2bb88fd14fe2a342a8855303ea08141c98022965b19745964de3846e2cb68838a2f0636390449148ff8ec215ec70e8a948af70cac0f4831d064228bc49183571c8e0b4c12381d725ca2a4c9548a8f0d3618bc6e28a7711fa2a342bd827491fb18bc935457b8c5e1a6c47f88fd03fe081450282a9055615ec9cc8ddb247e2bac2328b2c9bb713d427c8a67076a232e83684bc8af728bc47f88fd118a230446d9071248647b491884f50ada376c1a78a77236215ec014427583d21b2c46188951026472c54681ff04ea2812030cde3152a382454680611c9e2a4c31890f7054e0ae450292a7145e23cc50d832103d6248c9c88e47048e09d440a8805106a232c8e586cb151e1a4c8a25391940a2a4c521939111861b2c349869b151e4516111873f22894e4616281eb112a20a488f82e70732030c25a939114cd4a9e6f18a950e360c7c18e8923143633341788583059e0b4438680e101ca290c130802314ce0d24a47883d233a) (ReplayFast.packedGroup 6 0xe0c2ff8f3b1e4a19bc35e8bc92226458c3c4936e904b17eca7f8e4d250618ca3efc10b06251f562248caa8fa30fa479742b38d8617f400581ad1e6e11cc14a8051109e2b7c15981cd03a61f441358f270d4a392c130865f06724d3a2a1c5fd2a320004005854282f73c74093817a87071f7c14c8463103e206c412915510321f547268ad710ce0dec1c1865f086e10bc7984eef999a437476dc04501e1139e283850919d9138e28f8e8e83bf138c27381de887710ec77781251f0d10ee09b8eda84eb09d421d508fa11e25e2a91c74109d95486a90952313fe03244fc5523818a031c55c5521926e244c0658930a3eb1e248fa4f7384520dc2196c32d1ee61104799432d888e10e47984257865a095aa8fc11f020554762678102aa3701241e15519854615faa8bd0991f2f1ee402e4eaf9f2e3abaa8ac92714d6032450f4f6396762b340f58c189daf3d8c0958ed6aa2715a42b58c92a64f125c993551183960dc2a87c3b11c19513e1d8944e9c4b0ed47128dc8aa1b0ed429d550b8a4637520c3c0a7030d5426115840aaa0f1c04385861caa0b088c1214f0d8bfe3c3291ac68d2469540e38585f2aa030fe42fb51a38e02468aa7fcf230bba3cb277acef50cc23c021dfc68b077d451e32e86a29c1b1a2c2f7414d8d123832084c0d3021214540a64a438776451c6e34a3da9fe290c2b08a3ca9ff15942b48c52a9fb12949e154fba67640faa7cc6970c621c6c3a68d2928ae237a96bd2d714e1352e2b2856114d129066a58c650aca29026a5c55f0ab2290a545ca8b0aca352a858c59d0b5242c295bc17504b24f7a0bac02302ea4ea2570c3a9084a2b826a2c5630ad6290a0fbc5cb03ee371a548d2b71522157c6a254f78ac22de2a7ac693247953ce2d381baa9e3275c23c899aa9df26b42b089d6a9db0c7461254eb864226fa83ed07d239553a62b08956a9cf2cd42b08b3aa9cb18b44f34b1581962c52a71cd1d174a18bc5d454e1863a25aaa6fc3eb09e553760e485b6865f0cbc2ef54db863a2dc25e7c03d152d114e2298bcea9b318bc4ef54d799de14244d354d592c207ac4f054d38a06141c4e854d194e2032451254cf8a06141c4ea54cd99fa18b468254cb838a0542a64c5071369531e4f480c91765486608d83528a8b48642a289d8a98b0b1419bc24d066d46d60d0819b2369515e15394568a930e4c2a48434a98702d401154c18f1a0d7c5ef54bf89324f0aa5ec1a70a9d52ee1a28330a9730a9c91e54b784460b2c89754b5846a0d841b954b38ace268aa58c3d7295f192c94254ad849a274aa55c1ff29531a342f854a7877612f2a52c78d06be4f9c74251f58e72165c3a84f51834e3d425a6cac1169a09345d75109a21247d2a51c6311531528624b8741021e13baa4fc715293b1d7c3b64d578e4a355c3bb549b891e1c94613857309ee355a01cc0390109526602080849b5f125c6d7548f9d16143ca44c0470979520e1a482c70661520634b8664a8df011c07746d38da62f22a27c68b0bed510e05980b70aa1506e315869b0e4642c2a00c48708ad4aa617c92a8a72319fc9be52a98542086a953c425072d492637f9248a51317fc1508854a50f1cf46b188ff004546fe23891bea4d7088c11f51ff8f1a47f61b08750a363048409881351dc5469633f9086a33f02d4077517984de0a4c156516b88460982884d1ff0559441e1c18469079543de208854e86670b1c19941d1863a257a095c12b03623d8c884418783a209b40c350e59e563c7478f8f25004a3c9a867c31d1229019e3308066a0631f1407f501f85260ad23e4c7d30f913f1e4ab89530ae6258a13fce1104fe079a79ec38d07b52f46165804505d91f762fe90ef100e1f7431941ef8bfe07bc1e5401397a20f2c0068013109d384e33f946e8d5311cc3544e098b0e15422bac69d0aea1dca6f1c0b102292cb6087814e9617012410740d1a58a008c06882ec952b12243ca8c4e91ff173c1ec862291b7039429584c08f1f080c16882cf2801179e07590dc8af71c242aa8395085d13260758e0084eb09d449e8503126d10ee57e8b1d0a0a251a13ac5090a0e2bca0a0c75d0d023872030c69b1c7651f444a834511863cf201ec061007a050413a8a951c9e2a4c54787690d36132415382b9140a10ec52a868b0d022a34548862b0bce469221dc769151e1324153869b08762a4433f8a8d0b7e18ac36588c3112a177c1cc839b14ce14a4709443b886e1da454784c905720a9c34d86bf0cbe1a4432991071d861d6451787010dfa17cc21d8e6f068a0d2452183f9067a41ac120443b91da23c445887af1f4a10ec36644c986e60d148f688f129122a343298ec30eb2091437e83f90be509d60a08a8f00c200f43b482751526132433f868b152229542bd82a706e60d148f6853311e21ebc21d93988af7170c317869b0e461b2c69488c3118a2304458883920e23e9430192310822105c265856d14fe2c2c53b44c982822a3c030803d151a16fc13a8a930c5e1a6c3a287691f8e15ec3c786830d0222545028a550bbe07ac1cd8a1b14ce0bc4479903084eb1a24342867d140a2a34548862d0d3e179c47684c88283393c7638a950ede018401e81410cfe1a2c2e2863f04ea28bc18f831d1246286c17880e529050506030803d15263b1c54a87650af617340a086930c9643dc517831f063a))) (q (q (ReplayFast.packedGroup 6 0xac3d9881b114e017c7668093045e08ac7908f291e460adc8358f2704a70a4c1368252856f08cc79c822f1e52024c79080a302263cec11585f90442186430b8f2f060e213415b901f1e5609ac79381a9034a06b413186711e3a3c7c79b865f1e6213441e843078d8e3ccc1ff83f51e6a53fc4114113853218da02fc05f1e5208a44828f22805718cc766802b04523ca404f830b005608a4179911d0da647ba015c6331d9a0bcc791802b00ba1ecc88e83171e5618cc791869d1e5208c479c83531e6e3b340158223043e0bcc6e08dbf108a1fbc88e86d31e42027400891611e3a1ee40d18307061a044c08587bf0f863c7c8e483c70f820c9c9018f2f1e663cd4793846f079243f479d83f10706312436a94ff29b11b4e0ce819b1e3a1e8c78f469d8c663b3401582f3013e47843d98845223a0c5c2d18f2a862f067c0d481a51e420c5c78e45a3813e0a5c884834f04d609b42d14633812608bc8f745a39e4e0cac83f4467a1321ee4164438388de0674790809d16520b2479687b907e21efc1e38f3286a706ac0d681a11e3a00447904133833a04d479041279e6a049c099819d1e410ad60988f21033a0a960928f1c853f3c740ce81311e41046e23884670d3a3cba07fc11b033e06940d68f211e3e3cdc07f8069023e0e0c766411b9e560a9414f8093046608bc7908f391e52048436180a305f60ad440f881b226221143d183531e3e1dc408d429f9d9a04947668f2b054a168c790819b03423c7c79b84730c6600ac7918229053e027c7944633833602aca8b8aac8b4706c40088f3904620dc207fc1a5035a3c7c79b806901fe0e0e2398233045e3ce479482990d86028c45590c881ff06b479b8473034a3c7c0348ecd013a022c99f85a31e5d022e14c808b0705004679582fb0da63cec766809d0c663c8c015886f23c23c7c3d987b5034e44743db8f372a3e03fc26384d1099a00447978f350c320f7c79e83e51e5a3cc41cf8f32862f0c5c78f46d39d9a02743698f1f034e022c79582fb1e563cdc3b8809d243244d2369cf2b1d9a18cc791802b05f621ba31bc6c3056918ce0d88f72853f02bc03482fb21d9022e766808b053e0a9414c8f271e563ca40ee819f035206940d68f211e3a3c7c0558f37023e08a4791802b23c221bc3d987bb05e644743e782271d4e452c2fc84cd1e5e3cd41ef94ff0c660f943608f328b4701a4a1c8869099a00b479a850d87be3cb220ac50d0c321052286c4c700420f6c20ac76b1e5d0f262fd82a51c9a00343d243c7814204c4a7943839e7208c479441ef835a3cdc0d284d11e3e01a443e84151e4e0a543698f288237069c79b4103845e0dc2049c3c91e72013c0498f2f04563c8c0f78f330206046a159c2fb1e39040e1598f2d01263cbc0cf8f2b25060bec081411b87fe3cd2081c4cf02061f8c432947515bd024e0ce8adf1e3a024c3f087cd009e067c79583c91e7208bc79482fb02363cd409487c08127067c795819b01560bec4c4404f809e3cd404982af87da3cba049d2831e4a0f2479c85ff009e3cd41fc8f2d06fa068479b846f0796218c881886121320bf410c800f115d013e79283c91e720acc796804f1e5e0df40cf8f2b0342067479b8f1d08de0c04944404f8fba013c79283c91e720f1c79782af1e4e0a6c0e9819d0342067c0cd8f1d1e6e3cac78f90e5099a0c0450080930cbe17e43b786bc809f013c159c3f91e6a0f2479c83f507c63ccc1e38f2e809f0f2479c8f251e7617f4151850d07063cd42d182351e521d2c31b88a721864aa410b804f05663caa1c1c3c91e720ffc1f68f3307063cba286cf2d07923ce479285fd0d821b0c7998f29046a3c8c877880710ca068479b83e908e63cbc1be850c90471d2c31a47dd87d23cca2d1cf2329fe1f721e4c3ef1e5e067c795884f1c9608cc79282391e4610041fd82f922823ccc796880708c60df443285a3079107be0f783c710cd1a761f28f3282370a5c1f68ecd013e025c0928f25226a046c4118353069e0ab415a876f065609ac35f907f1e4e01ac89b869d1e76186435d4103899e04a408142af833e3cac0ce82a10342066c78e8f37060202ac4c487e10236208c88191411e46075c11a8f2904360d4c1a785f90ede0cac35d82610d7e09ac1574989931204161f68f34809f028c790808b04360be40cf8f2a8017013c180800b22ae45dc8c1800f0439002e004800b0209280610e8a01219513c623284f09ca30a5c3e3480d8796203416448c790ee3942286c3cb0bfe1432230c23b1e52392c029806d08c202943e38871080602942308f351cc2231a725c2951c9539861fd8e608ed706b43b54e4b84663c92427c23b1e51168e94184cf08063cd20f7c37d08c607bc1e4819d1e3a06843b541ef8bba00dc43287bd10c61f3c4128ecd03de3ca436385a30c652096050805a8b4745542318053014e213c0cf9157052e3caa0f7c3c71e6a0fe4796837d08c608d479194ff006e07bc286c22f1e490e0e1e38f3507f23cb41be8f3b07061b04794823510490f1e9b78f87269e0f1c0ce8f1d03423cdc2d18e4b0fc61d2c09487d70a194d3e231934f079d4dbe2318f8707924d3e2679283833a3c727c3c8612132392e0d0819f033a3cdc795819b1e3a02ac17d88ae95bf068479b4ad788063ce2433cf3507f23cb2427c5f900da3cc40358f271b7e) (ReplayFast.packedGroup 6 0x132c79a87ab0bfe3ce41fb80a91e5900460068f2500063c740d48f2b0542068c78f8069000a3ccc0ce8f21014a06ac79b805109e21afc23180290f96455c8aa85a700221602009c0051e66118c0018f1d03463c7c034800d1e4a01440ce8f21014a06a479582a100521f2c8ab915503563cdc27886bf00563cd42658e7500230f3c73e876f0bf21aec79d4003800a3ccc231800d1e4a01440088f3500263c84052800309a23cdc0d681a71e563c7c05582a1060201a48ab90ed22aa047c766802b88060fe479c889f1e59000e0028f3300263c84052846300563cac0d28f1f00060484a1c400380be001479980131e4200ac79581ad1e6e169c23180a500063b340088f35001a3c94151829b1e763c9c1fc83cf1e5a21848aa87cb10ea160423e84810ede0cb435f947080bf00ac79581a51e3e01a40d68f37000a3ccc0098f2108c602940018ecd001a3c942fc85ff0c023ce479d84611e62048499f821303dd00ae0028f3300263c8423180a500063b340088f35001a3c94150800b0bfe2b5a009c0051e66118c0068f25009e066c0d0819f1d9a3c7c79b8f2b014213440b04011800a3ccc231800d1e4a133c0088f21009e066c0cf8ecd1e3e3cac05081608023001479980a50b56048c3e28123001a3c94a8e830b0055001600880971e720014766800d1e4a004c78e81a91e5602bc9544013800a3b3400880131e52025c79c800d1e4a0bf411a8f23039e02bc10c4011900e219404b8f39000a3b340068f2507fe0fa41fa8f351e5e3cb42ff91950996133c0088f368027025c79c80051d9a024c790800d1e4a0a5405183ff07d20fd479a8f2f1e5a17fc1be801300be11bc4038f3710ca06ac1e684cf1e3902be2ff87d0812f00142008ecc802306ac78e4005800a3ce40088f2b035a3cdc08c81a91e3a0694055819f1e4202741f983e71e5a3cbc01687a7229500460028f39001a3c9415080111e3a068c0d5819d1e3e3cdc7908069013a025c08d87f1015d046e0068f2500a21f1c23783e71e5d02be0dd85a507fa3cd204bc29f00230ad40068f2506020a8400886d31e42027404b40118fc2440c0068f250602001479c9129042a027c79182371e5100160068f2500220274790819d0336067c78e8f1f1e560c0415a86d302aa42640028f96802300440068f25015e3cbc2ff801305423cac08c8467061502be15a80ae8233067c0d48f21023e3c72057c0af1e6201b400881131e6a04648e8850c823301b40068f250f6645fc88e8e791e5606a40d28f1d11723c7a089c00d1e4a013479b82c90f6645fc88e8e791e5606a40d28f1d099a02ac08040af801a3c94026801107ca0f740938f2d059200b43d987b50f7604643db87cf01fe3cec045829b052a3c9c794866f015e2c42045c127001a3c940288adb00d23c7c0d181a5011503fe1518542815f0f5c2fc83dd1e5a0f9479a9281213e10dc2418649015e075ca7f8635256a0e82057c53904d20cac0b98f1f0aa2058c38680af067e06a478e4091884609a2008c0911e7602340268f3708de3cbc00887b305920f94093404d801a3c940d581ad03423c740268f2a81230234048800d1e4a11cc08d8f37035606b4045c17b1e55017e048800d1e4a17fc237821b1e6e06ac0d68f1d00570c047954011a186046488e8091001a3c9400885f9227a085c10d8f27039a003c0158f1d06023cac0cf81ad1e423cdc75384cd07ca3cd2015c1a303563c7c79b846b1e620e343378269086a0cac46e4011a23a2024046800d1e4a00ac79580111e6e06ac0d08f1d009b466c790402b833e06a40d281ad1e423c740558f371d4e11ac2638f3d1e6100460468091001a3c942b6846b1e620e3479e83e502f6068c78f8e7b22ca197c79381d304ad003600680111e42024c0ce82a51d99004600681b100223b3411781211e3a06a41b840118262003615b911d001a3ca4118822f04523ce4766802b06a6013402f8f2b1e6e1ee48bf87bf01fe3c8404e81bb00220f1c2cd85a51e3a3ccc79a81a31e3e01a408986d51e76022c23991568227122c1f283f1086e3cbc79694ff223103fe0ce82b30da5003600680a3013e014e79080931d9900ae15b911d005606a40d2830b1e3a02ac79780ff02023cec20a8e54801b0adc40c911d0056003440f882122fe20bc3df805f1d9a024c119822b1e423ce479181bb02263cbc029826b04da3c9c0ee906b20ee098c2fc8f3b0cbe0c1c07f82990d4a3c7423981ab1e6d044e0498f2106163cac0898f370b4a169c79a83ff1e65044e0d581a71e3a02ac556405384663ce41158093054e0adc40c802b1b8236fc02985f90c320c1c79d80ff1e3a06a40d58f2b1e6e1dc423982990d4d014e115822720d6008414483db07d201941f683e303be375c2598936801b0a9c0158053001a3cbc0898f23048a18348358f2705264272089c1d5045a395479c81131e7500360298ecd00be45fc02682b7223a00ac1858f2b052e0ab4129822d22b23ce42fc83531e6e11bc8ab800d1019094e13582971d9a0a9c15b8819108a00ac79182450b4609b417d8f271e3a07748358263035617e4305865f1e6e3cec3b886a880a70adc88e802b012608cc1158f211e723c8c0898f3b04a63c9c0ee90771e5e014c1858f2b04aa09ac131866f1e6201b42348e50861706a40d281ad1e3a02ac8a58f36856f)) (q (ReplayFast.packedGroup 6 0x233a278c56d2461133e2c88db280eb00c41ce87c900e913360f5889510524d942f044b3811e1c246e544818d3e348a23fc4fd11a50e0e3be88bb07061af223ec49908e710a49e1446f86c247d2235d5231f52044473444678e5221fc3f5913a88cb1e349f3443d9e1610f478444619d623eaa226c019003a03c221dd5150876031c065895a8877269c0628b72883f1e6484644158d2e51021f1c7370ea10f6636c848a87a3065401f8192879f2f1ca3943cd849a4f221e4c0b724a5040e081830e85df039425f870d09361274a2982ee878f1994740833087431a0c70e439f8d12527a1cdc03f01050e0e3ca82ac86a734846c3432d8b12321a18bc06529290c2e340912482ff1bc437d817e860f008413042f7a35a178215bc4790d910ad628f9370842f039c10b42b38d5a1d5a157c357256602e418942ad8eba386a152d413265636347a093ea85431e5c34482bd0dcd0a7e87986552a050a6e2f9870b05dd0a561de84c284fb171431e940e84e72f44479426f87ae095e11191da84ab173c1ec861c84a70f5c3d6421da8a623ca10dc223225d086616587d911e5085e1038dec842b145c27542138b2e377a0f7c01f003603ba0efc1df018e032451141df94de03145bb41cfa29a073c283850919a10776a6994d6805300a47a98f4b04da3d3a0eac76906e5073e8a681cf1a59074e241845e839f45342828cda839b3b9c3608ee8837706ec82f86c3204906ee36086c5205906de2b78d3e8303346c2b98d4282f7351c68f8d6682c7058c4eb89ad09ee26f20b1c1630eaa268a0b1c5031ee905864c589910a06266a0aac1551f12049477841558262048477241338dfe1c34189412f93ea0c845df41279e263c5c3b88f06824718ac2df86c91d92177a08fcbaf0c5e2eda08ed1b10875046e16281eb298a09348dc818105cd046637685bd0776371c26181e923d5044e1d784c4820b1bfc63441018cfe097c7a088e2814b0934a4140a38e7e1c0405180a505da03ac5f690f3183204043188c1f111a0412080c0a30e7e1c040528ccd1c6a25bc8798c190e7a2ff428082ed01d62fb40f4871911a6159c5878c1d02022f6a052c73f01461bfc59d84431d2a1cfc0518bed014a04162b38bda814b1cf439f80a317fa2fb424786ff1676110c05281c51b4e307c38c8649183218c43a688d9020a30740808b0e820b22542e08e8905c2233a080c6ff01ff05a46e540a589ea13e46408bec81471cf437f831d063e028c5bf8957014a13d427c8c8116dd029618e831f0146255c39e80a5173203fc055c1c5015503fe06f8b6f0c9202be2b38b5c814b0c7418f8957038a369c5cf8b7f0e321bfc318874d11b2235c35a887f014a02ac06180df16de123c25b929f0bb6233c17b82c709aa50b45a540a5814a02ae03280a99cbe051a052c6310e321d3446c88950bca0e647448b9d0dfe037c5b7839b253e2d746e5818f1f59028e39e87190e021bec1768ccd1c6a030c07581e913461d5487988ad139e028c43d87fd0fe623843a6863113aa1e5c44689911b7a461433e89d281471cf44d9848f0eaa1bf437f84b70ab6159c1cc89c1132210941ea8396812f3d446d640938d06097433c408f88522392045d2d70ad2159467a406d8d021a3c039406ba60a4c5202fc76901021172029cd210ee5014638586fd0621013e34681ff23e1013608e8129026e04ba014c029202209c47f5402984e609bc7f34013889a021400d842e80231a045e1400f805a2092006c4631131002e2a884348013184c30d870e800b18449e840038ea61bf43394001800a3ccc009800108ca3cdc001804d1d99000e0018f2f020a003479280051e6600042328f37035a3cac0d58f1d0602068479081a70156004c2d58123206100060028f330026013c79080091e5606a40d281ad1e3a02ac79b85a70242000479a84cd036e04043f187d70ad2142a000c0011d9a000c1574009800a3ccc009801100023b34004804f1e42000c797800d1e4a014415080290f7e002c78e81ab1e6e169c0dd83ed02663cd2005c00d1e4a01440028f330026002415091572306000c7978301043a003c1f690ed02463cd2004c0051e66004c0018f2f001a3c94034808f1e3e068c0d281a71e3a3cac79b800b099a0412000c04f1e4200147998013001a3c9402980690002002478f81a3034a3c74795811f0f4e2a9a029c0051e66004c008800d1e4a15fc1508f2b0352069408c8f1d1e3e0b243d9911d1171013e0028f3300260034792804f033a067c7668f1d21f63caa009c0a1014a014a008c5f900063cbc0028f33001a3c940098ecd01263c841f783e307da3ce47968f350bfa16ac79d801100063cbc0028f33001a3c94028805f1e7a131c03580290f8e1f2c438847d086e428429c85930afa3cda035c0031e5e0e340068f2505420a6c7958f27034a06b48b2405f800a3ccc0068f2500a23cc4196837f08fa21d4439887110ae16c43e3839f083e0a6c14a8f230cbe3c9c794802b83ae09f413140138026003479282a104263cac08c8467062d004e2fc80131e6a049c08980010115004e0018f2f001a3c941f583df1e723cb407f802d1e7611fc008c06b00da01a47938f311e3e3cf45e4866f034a47d435e4003800a3ccc0068f2508c6000c78e81a9034606ac0ce8f2b1e3e3cdc79082a100d202940098ecd0022) (ReplayFast.packedGroup 6 0x7f40114aa7892e12f2525ca4b29a2031c0628b78949726b449680cb12c1291e19089d89477311c2b28a3a944331dc2b28a4a9437158c2b58a9294034b7c53949898ac2286a4aed0711cdd241638582d7252123fe2838c8e91c7121c37348bf917e047a46ec5f507c217c245fca470196316245dc49f0b22464c39c81a309d922e603e80ee915f08c4889828881231c0437c80909157498c5d448a98e020246383870d0121229e249857709a5227e1a490d69133300c08f48878e421c6c604487d9a4235a243dc71b29f5185e06980e3004516ce39186168aff15fc2d945db8c56176a157c2d7055d0a7e101829e90f31c9497948758e2a4c9a439c42529f9193e04c917888d31a1432740ad8bb202b220ec46908391efe29587be90e31e6495d486f8f3253721cfc797073d0e863ae83a088c7118c45f42b38f120aca12ac73d04a921b630c86b690d31df435c48678d0e5002432c5c72721218e28a94a090bf1cf447f48578cfa51aa42ac76f10d9206e3a2881a8f231e448fc439b83220e6a427c67f11c5213624b948e905f1d743ad86b8904b0b5c97e4823a8aa4e923f4c4710fd1208600b888690371c6c8be48198b36511a3eec2d526bd0e3e1c2838f09851f5e02290d88f9b03bc07980471c411eee0e083708eab152c21a46018546180236ec68b0906502235ac0df0a563752354c4750d9d195e3448c448b671ad4039411f8b662e7432b8b830d52195c5c186dd17761c942d98b9d0ae61d543dd87d7177220643e68b63023e23a43ee8b4106922d3c2b0856516ea46dc51047dd8f762edc36e8bbb0fae2ee42d98b9d0cae2e0c2b987cd16c6047c575869b175e1c9440c87550ebe16cc5ce85610aca2dd451087150932332c9059265084a38bc98747d78b662e743ee88190b661f5a36ec6dd21d22ee236ec5b3173a206436e8499160120662d99374901b52e41b846dd8dba16cc5ce856116ea14ac4ae831f294a2d0236ec5b3173a158c2b08b6303c22dd208fc6dd023d202646c883d066511963c68464900f0d2491f47f18e263a623f1c69b0b611f8620788a908191f660a985548f9f12348fd81328eab1d542d98b9d0f9e1aa627a84fd0d511f3e3aa85b3173a1f3c5dc87d90fbb158c5b147d98b66131c2cc87d7973a4a8c58047cf8f762edc2d98755098e16645ce8bbb0f9a2d8c3e788d720e2309ca088baf068a16cc5ce85610aca2dd451087c912ba0c7c0d58dcf16811f4615c83708dbb1b745db47cfa4861d3436e8bae8f9b16cc2b18b9c8f971e5ca4f47c989323a523dfc0e3076e13023ddc7970b662e742b185610ab22d8c5ba8b910d0e527a3d1c5c5278d1cce39986a0844b08940f347559706195e2d98b9d0ac615845b188c916e916ce26f8bb90a37197442344df89be06842d944df8cae25743cc84df0eaa146c3a585010a0e04a409a8b8316ea3e2c2dd83f30a751d560d585b289bf16cc27a851b09be2e0c27a851b01f61efc3aa451b8cae257418f8b410f46146c5db87bb023e18c45d387c18d7248ca3ddc65712ba0c7c5a087a3177616cc2b6851b0f762eda32bc5310f562dd42d987c11706161432b47c5835a36da3e0c7ab16ea072c3df80fb1d1d1efe3cc84f9091e1e8c5dd85b30ada21e46ab47bb91d22bac1a2869b061e088c5d742a58caa0a923d9c3a509791eae2938e3e8f4f38ac3a647a584461ada3d1c5b30b0e2e443b8855f14411dc61b08db68ed71a3c62247538b8a371a369c68f293d16ce3cc85b28d4f19548a146a583fe19be32a944e8b671a9428d8bb70cde2eec3b585b309ea1d4c5dc8fd911be1ebc36782a722ce16cc35386a50a362edc3378bbb09ea1d4c5dc93fb175e1b4c4ae8a210abe2e448ba81a3034a373c93446a796ea1a9c352851b176e19bc5dd876b0b6613d43a98bb91fb2237c3d786cf054e459a3b5c66f1776146c5db875317721a942d984f527f62ebc3188523174e2dd4324856716c51d562918b748ea714bc2d946ed8eea42bc36644e987ae1cf424b84e88b67537451085690abe16cc5c886d916e91b763188649174d1b6671087d519951b4e0e58e428d6b1a3c84646a58d4a318c5ba46a9a2162ee2352c6a50d4f15a451046a588ea440234ec713222d19be337869d0a5e2ee234ec69d1d0a2d0234ec66f063e14c44ae466f8b6e072c742895d1682067c8e7831f177116ae2d584bc8caf156c5c8451b8a361e540e184890b7118263ca92ca8a3712243ca866f0a3618245dc866f0ada1e54349865709ea163c5dd8aeb0c523a5a32bc795034216ea304c52f0c12217c5dd46098c1219bc3b787950cae122436e466f9b4e16bc33781cb039228842b48b751c42380434e80b328dd1a7624c8e010aaa07bc88d466f97221a1c2ae8b628ccb1a3415c92968c6f178474685a28c6b0c7461846338c66365434f8d988c671a5c34d8d928c3b365c6ce86951b35186e345842507561172300c4710c02215230bc5c30d3e1812309c59523fd18462c98c868c1b10a49e184a701e2011c01f8fac8c17337428389be8bb716fc91893f7227d16c674d86c882471a6c09145ab8b6642142db45a7842250522d2c69b23da4fdc30245a3858a0b9a2cbc2270479160601c814684330d7c10c446588ca1d422bfc681211915f62b289fe8a870d5c1698dc48a1b0d6c23291388a1703740a84505858e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2692870ca1d0642249286cc57709260c4418a834501f6355a865c3a50c2d15ee3af87150a46388c70087cd016602d42e6857aa1930b5c9664c8f991e277a83bc5310f8940860ec901186ba36da0ecc1d91ade18bc6b590c520410d8e1b190f883b3404483b81d921ba03ac85740c182da0302862c73f296d41de8088ba920ee40440ec90a9215f158467e50a980ca037c29594caa0ef0c844ef501183b2404431790dd11e622b4075930d0ac233e2808d0110c5e41dc5d2909d8642276a84cc629208a09bc845c5cd0d7141de808907703b142164da8321170141de98690850ac64d342b08b5f0ebe2dc41d79076a10b4c3419085630ab215844c989c3134a0ebc3af907789321c543ee84c320634994937501183b218bc3a2901f0ac6158465f942919f1228e38a875f2622228a648c0d7039d281e2b18561192107660ec8a071ade18bc9588d6a940f281c2b28a9c940f0764317856525622a623a3d30d04461cfc0319227225d076681882230e7e40443a3862920ee291454d930d294a41745508a1d0d2e0c84162892500ca541415c8a0703b209342de8051068a0f1a83bd03104461cfc986905d0aca2e6419089cf263e15a42af8ced15be350282ec2cb21ba486c10e5031a02218bc6b5862f204b159454c5011953a15946b74747a06218bc80887470e9618a4a52902515322a8439f85cd0446411430f93a114f21a4c1e2857310f223bc41b88a709a613642b18a81091a03ec52b8db5035a0c3a822c22327d940c654e90258aca4042811c35d02160c3a808c75d1ade18bc6b58223261a1cfc2e6901120432e6419089cf203f0d740858dcea0231c5c412821c9ffb352c2b48a8c8d5323a446f856d0f5e1aa48e244a1894243827f5c2cd199a08048548deb1fcf02cc0784187830e1b22355c6ab1bb10bbe29382ee91c71a1c47145ab892e143c2d54bbb8b0a2eea7dbc41114991f6e07587db097d3eae03f819486670d24838883b21ae15b4199815322e93e9e1268414819b1e640664f9785723a7e3cc8e9e9c571a5c128486f8d2e38aa3e2c7c510dd3e26211826685671ab433e82b28fb310443ec4ebd849a4822339c3991d790ace33982b29f0f091c0474f758d6e1d5a7a9c8930fda5102769c78b093238242c3925e9da338042c38751a8861f32230c70d225d111e3188a1a88731e341b48750811b1184092808d1da610e42238ed09e9f163c779c6b70efd065e77981969e973c540928fbe9e7f06949d94f3ba36a4e521adc35b2332066c9ca4f398d1e36f279bc5871b693cd60f586369e671a3c84d4f3180fe39140cd81969e5f16f41854f2d8e6e47fa795c68f1c393c861a294628c4f173431346db8db63a2210cc73b04310a3e347807f051d38ae3d794570d951b6e715889c8ce71d6c0f2936322d50ace36d8f2110ad000e33e86ad0f12000c33981ad0dfa0aca794c1ad1b693c9e12e933701253c9621481a50aa53c8e6cd948500453c26175870e842f085c7844f218ba610b25bac67d16e93c7e358908a9e3b0d7c8a74f138b0e1e2c2db4f0b8d061db2784d1bd1b5a09646cd4ef383360662767c68b08bd10f61d484bc8797039c963408d887a3b3a030c62b00c1016e1e5808d00b53bc677381311f153ba63cc90c49dcb04840be42a3824a0484779409585460252766c37d07393aee3cc8eba9d931a046e14ebda6761792758c68718893a9e3cc91669d371a4c9264e9981de1c3425f4e9787ee17d2749c07f0d1e0a42747c3b110c93a36075934709853a0617d82f91f3139f62e183c6978f2f1c7fe4e7b8d2a1b2273cc30b0e1236d2734c5bf0c56177a6fcc4991bf12016449889d10762014405811a9c630d8423248db9c621c3473488da9ceb45ac33c45818346160246dc7bf01a20e9446d4e69859e38c2730c2c7058a2cea72fc68b07764522728c4111ed102fe05f93ee8de719441da852927821bca634c6ff0a5231a2726cebd160613e45794e4b8d821b1c8154c03a77e300c5c54e2b900a403a70dcd530ae235c22d0c071000101a603485a09c070d5c8894ddf824215126ebd0450d8a4082443c71f110d371629184c4839f41b42614163839e058a6e0c617098111fe38f847e9b7f1d7c6df48dba0da236a6dfc70f1b37129c252802288c33ac42308f3f088e3eda6ccc68f03a5359e70185ba9a7f1e2c8c6819f0b6d1a8e32986a29a47158c2b58bce9a371a0c8ee44f7a0de360c69e84f71a21323e1908ba899070c8468e4c6383f60bc262cc7351af9302627c91e49437286c52e85651971030625380c0812b02548df4c03974615dc5bf4be1a67235ca5e8d24317c24f225e3c2fd1f4d2f0e01d94c29777127c2764bb9863a25425d7cbaf2541077e0ef892b0196257a5dbc56714b92ebe2b4856714bd2e9e48e856b13152b1e2b4892c89f72b1c27d897909f225aa27dc4fb0a0e301a563c96917d214045fb494992922b1a5ced05d0d86408a5c8cd971b3a18ac6c84b8395aa2b1418d89468ea306843a8461d8c6618725bac78928d91f6e386849b093a514c641445b88b61f6c22b4b6380fe1a3c9c946d98db2332c295842f03de470a5a7c65b11212d0612d81e6802310a40084b29893a03ba45cc49d11712c46a5387091b8d2c3e2958112960317540f34adf8a56388a56dc6451d252b5e355864289c7043c2714aad83e2) (q (ReplayFast.packedGroup 6 0x1024032822b13da01441a2853289bf45ac87c89e6886745ac09784df135610cc8da44dfa2d6137c2b089d489bf45ac8da812f086718a4345944f07624cac48282a51c1a041c37e8eb706290e4e79e8456871345ac3e0812e83bf45ac097919b07121acc0e091bd03be0e4c31784331762141c28b909f290e2e3426f8bb516c22e3c34b8417086241425d8c12f2336077c1c9862f290e2dca219d48712b50e4e097916b03be46f41c481c123361acca4384df17622ddc5df895f2442141c28b909f171a46b47b490510ada4a0421983931f51470ea438b769efb0ae475341df864204bc8b5919b0712077c31791bd03821acc4f589e50d2e145c3a582df0f8a03cc21d8f7ca24b1a34843509f8e8218a4088c68b213e0a940888bba83bf04bc8b58389237a07048cd86b3224a1d2c0ef4b8d949a4a045c641df85be0c844d589f513da1a7c28b87c501e6077c7be51bd825e45ac8cd91bd0406470c8e8862f23af2e6c2b08b72a3a32ddc2b08b9ea38704bc0e0919b238618bc19091c9934e15844e851c3a2d607041909109a21227528dec12f233618a4a2791bd0c5e46fe8a48cb50ace33ba8ded16b025e18a4a2791b5a36a33cc2b18c96a36b1584a0651b1a99e33cc28489aaa35b2d9408f841717250e263a087130c521d742e3867f2342213c8bb94ab26564654a3b88c707120b4c73a519b8c5217148225195840a07d4011517d8c5247c49958205004545e68369178a1ef15b487b509f8762120c36e884f213e10123d1c1cb02a10f769fc83dd07e244cc3b493f9234245f42dd43dda2661da49fc91a10b760f743d151938be61c2425e429b8c5217cc14d85c90b9631928bfc30f034606747eb4cc7998e17ca8bec3df0f4545e630b93fe8e8f16242dc45f7802e0f042fb85ef8c524f6c38985ef0e121c0c37e8746a2ef1c4c3ae85c724e145ae1ae92e4a2cf0d7484c4149819e05226c6ccf709fa3372533d27d14cd17de31485f70be20f046c647e9a08e413c801902720261fa483251659896067c8eb51618c524f6c1dd8e5f0bde172c30b50e5a1ca5324669493f924a264c038893ea29b159c52c514b8ab251628a4c5610ac6324a865c52b1c02432c7105143939e140c4d25141874a498289ec565124d44ee0d1830ea2732ed489bc32113d544a607592168d7b1b9c33e86bca24f14ac9524be197c2350288dc56719d944660ce830ea20706fc0b48fd68c23127c30841e583ca19da84ec527039616ea0a5c52b029542660df8374a0bb15141908c02a0431c543af84990e1d370629586290c3e188438485d10b9e0f746e04d0596d2158c5d14cfd8e2a41b4987403b876e103c01d84c4998f08ac20445418a8233b2641d223224d3196076909c954f0ef425f84bd0752185a1dec49b20da185c1de84c49313156c2b08c6492a715ac2ae8a649147522425f47478fae130a097ce4f025d182e30589510a022daa305c4f90a0e254a269c60b09f214044d742138932228a0ecc569131104be0ec862d0c6204bc10984d30a2e33f44f387471a0a3a2c55383a52042320a3a3c6310c5a1f142b48aa289a71d14109812f03b218c43168d7709a634144648563198d134e0ec862d0c62084c2b08d768383147c03281c11659084e0978629208a1c241eb8213213104be0ec86310c5a04bc26990f90e8e3474479827321ba07cc8088aa30ad23414836910320411d1e31686312249134e39f81d90c62088c89484d322362e12269d129203e0764318873f04464c3482e895f0a0244640bc812f0c5244dc38a857b1726134c5df875b06be1d1c9248df6a26f1cfc111930d20ba44d62b48b76a2530c848944747a61a088c39f835f0e8e492490987d6a26306ac6e75129a03e0764318911905be05e439f812f0ad226ac2bd90d98abe2722269c4930e7e43642bb870b09a54466111873f025e076431891192022288c88dd30d20b9446680f81d90c6204bc80885e7864224aa097c1d90c6218b40978d770aca07643168631025e35dc551911b1a3a179c88c511b83b218b4318812f2236449619089e6a23707643168631025e35dc88d85651545447679e8408a23718b431890a922331584682412f83b218c480f873f04464c3488c8565025d446682e91168ff30c844d5412f8e7e07643188223261a407c097905d0ff224ac1908a228ff31cfc111930d20ba18c488091170ff244bc6cfc70d244e0edc6cf5117973e0c844ea47f98e7e18c4314911716ee2e14247857309a61c2c0288315068a03eca4d44d38e361cfc9d0861f078a1a4c26987f9224d445e3188321221315844d5412fa03e076431890c5294a04ba880d1011a5614044ea51018a1213f44dd4747844618a43a38240a043036410e4cfd8a2e01940e58b2c8b17162c69f4b8d8b0a4b620eccb8d2202277c8108a9d03b215a467e8321175223cc13990dd01b207cc836821d22070e946e45101a1f2076287ec0650c52432412088c700462614205509d81b2008a5c6c62f171a408454c81d9213a157c6a6509d8c5e43e484e8ba521fa15a467c50fda1ba148c06c8e21074a087284ec62f213943e60e5853121c30194085814e971b40840ec901f04461cfc986905d21f2438487e855f171943f619090fb8abe270a87cc73f04464c3482e857b21df4384877856916e143be2b490ed86422692872c50109f2) (ReplayFast.packedGroup 6 0x29a2993c6290dfe358c8364dc1924a15ac4c94a698dfe185c11086b91b811ece83687b287eb019403183f51b922ca46e24447888e4c7a52bca5714d218c4219c433192d295e5db863114ad4c560978bf50c622fba982c3b527e54c061d7845ea5fb0edc02284c4a5f741b43d980ef00460e940e747b38a5612fc29587b30c2d4a1e1eb9286a5e7499c5f052ef8e421c7461252eba0d60a2a6c6c50309fa335a5fec4f917f92c366c6850316194b86206840f07aa0f0a96fc1731bda154c3868f509bdb05cc2aa40e1840e03846f652d985b2089a95ac36125c9487652b8a6897632ec46774541a56a1502600c71d1801446e4b7850717d906060c08571243932ce503911b19654a0694087d508154b5e0e18da694d34c0453452cdaa2629aa965ca73063a4c5a963c3211329495e18e91fa82871a1c24288c9075e050c8a1c45f1e7a495a273c4e722854aee032843f857e10fc12252a981d63a3417692a5876e0e949624f778e7a0f5c28884971eed4a8e18e80aea49f1a1492740afa80a02bc5b74bd797ae2f6c2b38bec993749f410081f319354a8660e856117e52f5e2b1856117ad142e032850aa52f0f247bb52918e1a3dda93ecccd05e2039c96244eb835a06a42754c9ba58a0f2c1764a73a4fa15942b58bda94c3326c539856714c1326e2b4856b19354a264b48569122d43f687e8bed0aca28aa52bc5690ace295a3a3c1c30e8d4a0e849896698c30394a304c2f98c214044c147bf84c60ad61ac8c2e82130194314873d092e0f5c08487bf056a358c719527d9452158c51752718a46359a937c52b1c41497e0978ffd24be4bec0979269863a3ff25abcffd24be2d5c18e8a1496af15ac18e8b56a4bf15a42b3831d14253ff67fe8bd70ad628aa7fec5690ace28a2129c73d04a5352e6a58ffd19d9494e2918e229e9307ac0388f489d7b0b1c75e521b8ad64ca2600c71f0e42300290cc55d0ac6350a3e5c6870f95484e1908972a4130c745f851fb863e256a656c55f1aa129766568a5d0aba2a1a656c56b0abe32b28fccbe30ad628da602cc051cc947d62e28148a3d747848f2c31d11a947865a191db864225da2c0c0df038a06642c08192a393047c5618b51014a2efa2d5c58d0b55470e9338c189a6b35542b78d34a37b319417651ad9502157452b4ca78abe329a8cdc71b0ee945f62ad8b928197032c0004bb78ad22eda8a4c5690ac22a5a853c359214d43f62b492ea91c7366c0b885548f2b1e5447150ad98520c7c4ef509f825e303a40cce2f0c3d0cee40c938506751f7e1d58e0c86cf0d9c3ef4e25816a03c2097d4a5025d0e260208045033107660ec92e1142905261dd8e0c825f04bc314916b02920e241da884f05361f04712862f0d4e2e6c2b1856516c236fc50f46a7876a148c3534e258c5204bc0a483b5053645ac1c48e25144636fc3538b650a46158c5cf4e259c4a15ac5b24e258d1638947d4c565173d0a6e101829a87130c841c446a78c52464c7d484bc87131a9c1c4862f029245ac0978629076a213c3e087ad213e249c6df89950ac62744a8585231b92035c8c9849b2329427e317909f214b15ac4ca509f8c5e18a43458e250aca27421c4c12f0c520e2442783b50291040e081814687130c841c450518a4637248c98fa9893614ce24e9194871304bc0a4916b0c520e2435387ad0a6624ac6df89990ac6275475bc5230f8936fe3148c938d16397c06b82a48a671eb42b5899913ce27d42998b8d8aca27523d6c3b500ca14ac83a849b21591a9e0a4950d025d05268b5812f0c5205243d691a104061a9c5bb862f1f522dca353c12f0c521eb442791a104060524353862f171a04bc75b87ad829245ac09787ad0c5e324ca4387c116e5324e09794870f5a18bc0a483890ac22e6c2b49011143d1eb60a4916b025e470c353c12f290e04bc8b581490c521eb438986a70d163834381908723a12e361d892ee8f5b0ec4353c56716c90526190814889bf0934a6290a50ccd0f7e34686a682932e340a4862f025e18a426f884f07be324c4d343df8c524684102867f2656171c427875d0e261cfc11187ad07be0e1491390fd1b7e19244d0855d1315137e5c681490c5e0e244d3812f09be324e1d88c930ac643e467744df8c5e269c317812f21f233bc8a4835d09bd2e360a48b8d1f5204bc314884f0cfe4cac31782a5120a0ec42ad85670ad2265465481df14b13ea60978eb78c5219fc2e3884f0eba1c4c39f82230f5a0e14412917c971b05243178389171a27ac2b090f91af52e360a4862f071204bc5c68eb70762159c87c89949d6f18bc097862921f2279434b85670ab615a44ca89c5124e1a2c36e8e0d054a10442de920b0ada4c2a5d8c4f91a4d2e360a483890c5e04bc5d88b8d076246fa5d8c62f23912e360a483890c5e46fc317812f0d16137c15285610ab615a40d68d4324162a3a26fc6290d163834152810727a5077e08380c1819e03020a4c321025e18a40ef884f0cfe45ac0a489ab054a0ec40328107192e46d4298814f038e10ce2b58a6e829310cc0ef812f0c52213c33f916b054a0ec42b38569133229740328531038e0522219c12f0c52077c427916b076246d20efc32122d60e240ef843309be43e44d544dfa2d6137c87c89f489bf137c8b5812f0c5214cc2b390f9133114cea2786dd0762120c2088f3d1c1a))) (q (ReplayFast.packedGroup 6 0x42a47278e3f22c246b48998e3f03a2393c52e8147a4aa18a471a8c9b07aa468c11480dd00ca07141b881a9028d29769548a5d0ac253328d6c1d12266113435a8e3f1c9e458618e91d0a26b15845bb51339c7e074404488db0bdd0346068801d1a9d449e39c8e30a1e741dc04450d980ca043269fc531090634fa72fcd0b1a262bec0528c5a9c7f329c0e8429f80ca295a0e8ce4f025e0a7c0e891e0853f393c8f281d1853e4aa40e847db8a461f6a0e8ce4f03a2397c71f812f1c9e442418f8561183d38fe0e88e4f1cbe38fc241829f1b6e06b48e24e3f9c9e38fc18f8567133138fe727812f0ace2f8a5c6c1c91d4e36dc64d82b9003602143c7c1a5032907462268e4f025e1e3c0e889768f1f393c097831f06422d0a226c6290713080c66682858e161e3a07ac64903923a9c1c4913304fa0a140cc8195016603d21c4ce5707120a0e1418084853f02245c6829f05370ed414d429f971a02246e990f3053e11341688f409c1b04546f1849d097d2e36727812f1c1a38fc727812f171a446c86c855f182543667278e3f171a148c86c511b8a46388471194bf074a10ba86cc31f0abe2724711856b133142d629187990e2e42346d285830d2207cc100906d03c13d5e19990d888a7114c18f94e513bd2e36727812f171a159460f44e98a2213a25c6c31f171939de38b81fb0572369471b88a905152e367278b8c9c7f393c71f8e5fa83e4c5271fc12f1c9e15a4706c92b063e28da68ec5ef194f14c471f4b1583963aec52bc1a9029d23562e286290ff2506487983a725890fd61008e768113022446a812f07ea295c31793b894af0224727812f24ed0fd60448e4f11aa1b64a7186a707ea18a48f383b914ad235636c88d501121924353928c94af14c40328a5691ab022436c83f5025e23543188b3d162a4c2246ac0891c9e1b641fa812f16862c5446a4c09a26a288a551caa30c5e528a58ac5311bf92b3e8d68a338ad6329a044ca33159e18c431780890db204bc35394ec94672b3c318862901121b6429183f5007604bc51993490a461c54a8585c521e204148cf4acf863a04bc5678a3381121b6429183f51bf902260978089162a18bc904856914652c56727812f248a393c097856923992b3e72791da8bcf159c48d40898bce013c32487f9011204bc567933101e60c8458a831d25060002567c0650db214c42f387f914af072c3d1932901ed1fe6102827c8bcf04bc2f38631181e1b64727815b14ad179e36c8e4f14d2179c2b487f894d310cc0adc7990396056a436cc0919b2141c4dd46d98db20fd42f7886d1a3a4c5a436ca690c6204bc99f46d98bde29a431783f5025e18a4567886d076a1b649664acf9cbe21b609785ef14d218c41fa862910da0ebc36c8c0e90db1d2c09785ef14d218c41fa91d9064221b415c8087063a30645678bdd12e201c423c852b1ead21b63188e4f025e0c7460c862917ba25c423c852b224e01945ce886d048536a6347845f00fa0d6495b4d3f876236a25fed11b0a0614244b44be997d22ff45f64be98a0613f45f44d1d876a18a446486490d1642d422f8f3d08121a948af4a699c9e04bc68e4a5d9ade18b46bb46d98a5636a231ac63514d10fd672783f51c1a458424186d91a7e29728b0ce0d1c9e04bc68e862f0c624cfc8b093170c92497e5cd8565143d458609786291cbe486c190925f0d16458418e8972a4bf54343d689949cbf04bc3248d4d863a29ca69fc6a70c6218bc1fa8e0d1a7e1b6472784830e8a32fc2ae8d4c95472a8c3168a9c8c6b04bc31a862d24c5383609785ef09062d5a2fbc55f191917be72792ab257a4cdc324934c88a704bc614862d18610fd62298e4f025e18a41fa925f0d16120c324944f0762383461a85bd0b924af472f91610bde17dc040939308ba510c208856d1a3a18bc9a7811f176a48847fd534f825e4b3618e9212a57b4cdc3178a6b94d615842b48a8e94d733bc2b28a6aa4bf0fd4727925f269e4af49668a530d4e4d8e2ac8a54a59b15742b186a714fd4af62b5855f0aca1a9c652514da59a544c8a6528da51a28542b38a12a51b15a495e4bb7976e4a345364bb78ad215ac64a4433976e10ca9a7c3b5093237242455347854e075291ac50309f22dfa1fac12f07ea18c491a8483267f4cec50e856517314cee18e928198321594518523587ea18c4989812f063a46be5ee856b14610fd61fa8e4f025e120c68ecd1d26764dda68ed33b183d0fd668e8e4f0c52286c52e852307ea126494093c29a3b393c68e8483266d34768d7831d1a3a2d928d7c12f23f134762b58a22915750841bb445388a622aa534cd1d175122ae4558a69025e1eac84d88ab14d204bc72787ab23d529a6455848314d1426e3188c0e94d3393c52b48ab9156114e1ef8453246922ae09788ab0c6229a499f8b9894d304bc84d93470e2a3ccc45586310c5e393c99f8d6b14d246ba84dc8ab0c624c7a455d3470e2a393c09788ab269e1a3c84d93631a3a2d0c53488d4a6c718b438a868f213604bc7278635063a29a48f0535f8e6e38c29a7ce4f09154d1e9a3934d8c62352a9a3ce4f266d34fe29187370b1e34fa36cc4830b0e1b6299fc56523b2287299dc565267328dc18e8a22a66f4cdc537856519e54cde2b0856915252ffe38f872117fd362e34b8d8aa6530544058814e94d314ac58781e10936) (q (ReplayFast.packedGroup 6 0x3aec60280891d2213d43a688d9107a281c2b48a0901ba3cfa2e7c2dd11b61f6c58a933685bb43143ed808926be399416e85cf10da1d3446c883d14ba3fac52485831d4e08dc3204a5d940e15842b48c991412192c32045cf85ba1f6c9af8a5d266e173c64d4a4980e64cda503ce5f17e90b765038f770d4e1f6c9af8e6501120b743a688d911ae20f45248aa901b203ac504855f0ad6313463291f91562304a632c31f1eae27d2626cc6b189a2ac643982951a9d2aa635382ed05e21c1c1688dc318ca514a524cc990aca4aa4504ca49155228dc50480a515610b7627a910105ba12f264ccb1b1afa307c6c280a518e927264e4855913a931968b9869098a347dc6ed8d28983351346c04a979a0215846b94a8b951615642af8a9697f3298c2af8cce97df15642b28a8097d72fac2b4855b14592fae5f5855f1455142e2858d6c962f2fbc2b08c1895eb2bd458b49fb98ca514c17849d393f615945664295859e319414a92c48fb743143ed48d5a02a200c80247db8fb6192c46a8641193601cc9af85cf13a62c5603280dd0151274e0108267003e192c0448745193214dc08a90151f7e26245c68bd7197a0c7c17d89d28b9f0f542e78bf893130cec58a9251049a262258acb15049a31442ac8c52998f4b542b0910c994333846764b1599ca33c246aca070fb6192c46a83f501a20f541fa80d1162a14c4955887323652c561fa80d100ca102c58a83a325552fe63258ca091ab1f6c9af864b01121d1446a90fd14ba221c27d874d11ae331c5f994fb11a617040f48ccd05e20b0446687a900c612ac1228bf9054e34a2663cbef0ad228c246ac7db26be0224663879914ba347418f8c0d11aa34946eac7210e9a237c3d788d91162234c2e091f70d2e34a4a408349030d34964d4856912513476390808909a6430487290b9063e196444a883d207e0294257897c8cb31a5c46188ed0cb21b2a52ec51714b9331e39080890e8a326451e8d4b0e9a236444a8779198e0c7c606834913a747dc47489d30ae626e2663c64b07ae328639e93c68ef316f438587790bc129763258a5c9933192c27a8a5d02c530364d78569125d2fce51a856917e52e76564856913f5034696280d08fb74aa486287db0d4e42d416e8dc8940f429c2c147db8d4e236c7bb864b01124d7c4438d230fb60ebc26181e101da036427a8e2f0e9a236444a8a070e024b141ea93c6940f02246668d4f03d221cc5488e89140e4d123edca73063e246c2b289908d4f1c3424e849b1a9d174652d936c85bb0edc1d292c503a217440f9822104ca079a0e8c3b7074a31948368df6838f12f4262849b18c9051e0ff82b9048903d67258b9c817f1d9438780b5017d028e3478e76811318a40a380f5014614c41c487c50111028e0e381d10c5e028c09782dd17e2158460d42dd825e071c0518c0d028d071e07a81470d6a375404440f583a218bc051812f05ba1f6c16e8089038e051c31486a701e9071e0e8862f014604bc16e81c70fb531861908966838f051c09781c7014630363248bd6889b25bc1908b3a85bb11340a341c781460744317812f038e0b743edd213167d0b760a381c7076a18a49fc80890ff207d40e780d7232a0f542e2906d1b7e1c4ca11876528ce01cc09782dd0e1e1cdc727848b198e0a6e35c8620838f0a6c0a3c1c7028e14c43ed87c51a39051e05181d1025e18c47278c19028e1f6e0e381d1025e028c3188c9901ca31845878c0d0aba2f720e3c1d1025e18c4607812f03a218c4051862f184a393c31481c70fb64c542b4864114611f6e09781d10c62028c0e387db1462446c2af8c0c94bb0f5c39e8d6314b9071e09781d10c62028c7278c19028e18c40978c190ac62f741d78e8d0c6204bc94041478ac24c52051c1470146071c64cd0a90111071e0a388db0147028c0e88631025e071c607479f8f3e3f220e3c1472552071c0e886310146281e18f8a0697f71a5c43c4a459a4a159453c4a07939e1594492450b8aca2a6a177ca450aca31c20e3c1470a46142c177808901be071c9ec46d994f215ac650450b828e028c0e88631025e303c18f92a9124a446c87d4147828e028c0e886310a1617be2f794da8153071405445ef8ac246aa285c14721e6051c05181d10c62427a0a3c50b0db2281c0a385ee940f142c36c80a303a218c42f78bfb19da281c6708b8d19352fee318856119312e362e783d5074612949534a5da52233341768201252d142e36c8a5d0a62142c68e4a5d9c9e18a452e86418f322e340e48c9b1b6e3a9c24185b907aa0e8c434864094bb028c0e88631063e23564d2856912491b6605181d10c5e18c467c86d90ac235aa36cc1d10146393c2b486d91545142e0e3850a8db318bc318831f13b6056c5c640a38c52297471f913328ce235436c80730d6a508c1da93f90eca19242e28713025e0c749db84991be2035c0fa82dd0e1e028c2b18bfaa26738fc3248a5d2546235646a8e3f83a218bc52e844d0db238fc35a92569c7f07443178a5d089a0c748eb4dd58a5603946ea4a5d889a022452e804f0c9238fc29881c700ca4f5c7eb4e3f8c52113404486a701ea2976226808920ee11340e8862f24ad074672781d11c7e297489986d9215204bc71ace35183d44ce727812f14ba38fc60f9133255238d28d6cc1f22c3159451b4e358ac22fd252ed13303a2) (ReplayFast.packedGroup 6 0x3b44798f15199a1c2c1788f7707ae281c94284090d72122c30691b281db0ae41788b2b0b063334167826111e61c0432582311b3a0e247c2801b01da14dc08e8e3102c614dc3868fa32512381c0d281ad0017002c2ab91b29f471c2c38686750ed20dd40d281ad0aa21aec72c4f85999a1c047188ccd11e60bc446692a5258a0ae4595864b1b3a18a42c182cf04c21c2c3868f8506ea0d140d281ad22ea1aec7d184bd09ea2a449ac8a8b11d247dc0bd4fa3a2b612f47cac4f5100f286c9908bd9263a29044038c5e9f0b192c31482a70ed219d425e84f507fa117c7a5c5d114364c84694931c9b3b3334380870d05e23d2c0768d9d1f063e141ba81a9035a13b6a6f84ec9f0b1da422f92aa9f071c041fe83e725213d2e66682f119ca14444664f478d0219d220dd0af1add0d562b8815484ef262413b833a812332844c48dab271a1a5c920402f8d06024200ac01508360d54114802e8efb1df435d4f439ee60c4278acccd04820b3c1134f11953e157c6a94f0f835a16e2250c75d0b9a1282373c67d0dcd12867f284a100453c368758df290eb1d742e688749dcb3c547df8fdd1eb63b947e54f078a8a418a782cf1502623d2c0ce8fdc9e03064408e94ee8cc3413c832866120251efe3df87610e2e108c15a49bf83364662455c361115526ee4df89bb23ee26e277fcfdd02423efa09bcf4b026e04a47734efb9cd619e43b4911103a93bde959835722753586555855f1ac116c64f985b102a92cbe8cb8b2e812307541bc839b01220a2277acf4b11a93bc696291bc9dd708ec11791a28bfb0d6413086790ed2444204ac5fd026e04947d98fc1012a3d0a2fec137024a3e522fdc5fd1dee17ec78045ff854604c40928f850bfe3e0a013c2c9004e02747a34ee39f7a0bf480146ed9d3a1bb233ac6bb0ce93b8635d8edf85d619d271ec0471c4917f62fe8f0c9a6f3bfc77e8ef71e023b7c77a85fb1a6d165e66682cf0b2d1e7617e879c9c0f381c17e82f91f45381e71e8ff885470a8c7784a5793da381c4f242cb85963d2a401ca5706e909ce86e82731fce4aca14ecf051df63b8c783812705391e76191880310663b843ce8eea91ab3efc80282fd11a90b2e1c482cb0e79193e7ad90150c9e40a277cc2fd10053bd677a8ef89e07089c1214d9d808e01241784d4f9e223c3c3308f029a7b41a480c866120a516c669e8d650aee36721d4c6970b610a5635384bd097e0ea406c82951a9d06de3458c4481eb03d483390290d8a416a0bdc1b702f53fa638583969ddf093457e4edb8ad2156c5444d1f8d2a45720bdcd2b1b0a15dc0bd41b79a3e06dc0bd4e6583520dd239ecccd05da011484844a387ae1cf494884ef199a0bb42518eda9c0f277403089f09a171a6c8e94ce79afa15846854a07940e0bc2537cce70abe29ba654c655076a41421e0c3c101d237c2528c3bb20a9290e64e855f14a1254e4a98a4298bf48646548559196929fe2b1855d0ad629fa4a9c3bb0d163fa49c98041039e07dc04045f792a617dc5274b97a60627fa1c9c06509060e4a51fca3f0abe317a52eceef0ad62972572cae50ad615745014ae593fa157c5724b6d944e157c5cb4a1996da28642ad8a1496db15a42af8b6c9a83289c2b48b7a98632254458903f282e0942547ccd30ad229e252ac4991cca0e1c2aa486b8abe157452a446d951e157c6a1437f97aa51041bf846d10d5302e95690f7260d2b3634b869f18610e4e8f384070d1e192c1c94ac9959215845664a2f945e157c6054a6794ce40fa5eccbd925b932de97a8b34992b32542b38561196d33860618e068417290c1dd81f70416073a650cca119c24352546cd410abe2a327e4c56715cd3d5e55c8561157d310e2b18c429ddf284c2ae8a1894ef29dc2b18a509d9348d45b584fd16dd3b065a48561169532b66568a9c9d6b288c2af8b929c0f0e646f842098412381c66683a707724b12748c1f7077a529a746cf3d080d1ea68e087a89cef0d248fb4e6589324ff272fc78b1c97120c6b34d1794ee157c68b4e3f8aca15a44d14e378abe27026edc9510a06255a1d5c68b07564ba26d2ce8d075a07e208ac1151dad34fe37f918c9a4b013c0ff868d051641ac32a823e983b159460e4acb9592156c5654d1d81ae2ab2675c6971a5247dc29f923b0d91325664a856319e13396380929107a64b12533c1e90732299a2f3c5690bcd333e3ad87890cad02ee08a80bb2681326e9b18a52852b1c3414a4c6b8caa34fa142c6550509319632590448b171ce42c54c4d8ebe222a453c725114d0efe19c83be9827193498242538c7a094a602c79921391f7e3ae8ec88b931e4c5ef43398b921f7a048c33901212fd624d917296b70b2c7774ab18e123ad21e7c02d079d2aa6325937a83f307e493e4a698c7e47d2533c28f19d64e8a52ec55f16b52926533850309fa298a3bec77d08c9281e02388cc8713378ca0381148147192c6d282b91c6e07ec38b80a3071124a631f93f88b9f1a2c2f840dd81ba07ec2c185ce91530e5c37f862290db265c2b589288fb74e0481f936b2679190621794be8b9f03740fd87171cee318c66682b901461da44548ec107360de21c4c24511522c8c76040dd81ba18fc1c440dd9c9e037216ec1d11b9103763ed82dd01ba437c46d8a69266d037616e87db11b60fd406880210b9e4d7c75d81a90f7e)))) (q (q (ReplayFast.packedGroup 6 0x6b424586711e4608c429b816301da029c1a990271f7a41647ed86c7024227ca053c233208e409c8278fbd20b23f6c88380a7024206d4430423382f61514318831f238630b2076cfbf1fba41249f0906309a204844d940a3847e1c5c1788ccd0e0e1c0438582cf11e602545e180630e1a51fc46682270ed24a9405183d5051619c41cb405981ce071c38b82f1199a1c1c380870b059e23cc04a8bc306f6018c751870d0806192c119840107f60fbc6728397071203b49548e93005e47741458191031e2f241b88059035a154202cc1630b320f6402c83e106a70d4c2ac887c80b3411c80180591fdd0f860bd85451bae0c7c3008fff0d8a3fda1ecc5991f8241946ef8fde805f1da401740ed897a2332073c1c701ce08fc1ec8ccd11e6025416782270e2e0bc466687070e021c2c1678bc307aa541c35c81bf06e206942fe8195084e00e2073c3d9255233343808ea301da23cc14281c70e2e0bc4383870b059e02545e1870d0b0618a432583fb07de0e5c07384252205039e18385990822058c29b9217084e1aec473861d01ce40ac80b826d1fe503b6666870111e60f640e3871705e21c1c38582cf012a2f0c031858307a63394201823f20fe089c38587010e1a03b4a8343d9999a1c0475181c70e2e0bc4383870b059e23cc04a8bc300c60a14386858322be51fc4668769254a12f41ff83ed0806117c1cb823f20fe089c9e3842b07b2111c9ac43d980522b920e3cccd0e0238c40e342959f7e23540908fdc838f0f649548ccd012a1c5c17887070e021c2c16788f31786071c2c182b904c208bc11d837b1d460a1438682df07ce1acc14a83890a6e058c1f084ed011218748038fc105fa1df2276d00520ce3efc7f888d500b204848248fdd1e7a23421f0c1630a6e1acc2cc83e102c614dc4c49014852b0f9c1ec92a9199a025438b82f10e0e1c0438582cf11e62f0c0e382b9054e018c75182850e1a160c1e98ce509ea0ffc1fc8397082206fc3088431052a13b404483eb26ba18ac6bc8a078ab2356a276c8e709d90a563b484510529239e91688d91162112e650898917aa4e321f3c3d92552333404a871705e21c1c380870b059e2f0c0e385830572098411d80631d4619d434083e70a6e112c35d867a91a3066c2aa477d97ee15846104619a00a40547df8fcb004a40d2225cf3d070e122c20243e7859e0984385870d07a6339414e83f9072d0f6666687011c6202540318ccd05e22334952870d07b212f21f0c0890c3a2e44690906487b333343808ea311e6025403182f1119a4a9438b87070e160b3c5e181c70b061c3427a83ed072e0f641f0808926b221cc99043e1999a025438b82f10e0e1c0438582cf11e62f0c0e385831d460a9c15c8063119a4a9427a870d07da0e5c1ec83e110e63d2a1f0d359245a23645488a8b107a34a464c856514110f662158427100d09de4ed831f1849071e1ea8eea812b025415f865b0489025666688f3059e0254122823d0c96089a073c61d165e419204acccd0e023a8c4798285059e1c2c383870d05e2160c38b82b904c20254954927d01ce071c78a82270c5209dc1c4853702c60f6479e83e107ce38c435d81bf0cf60474225845708b21da4780818f06ea15541a2854511d236aa225c1bf023a1a4422543d9812a4aa4666870104ee23cc1c482f105a2160c16782b904c249f407381c71e2a0a1438b8e310e023a8c0b185370c520ae413081c7044e1c2c383870d0c320f641cb83a30d22112c473811c88970a9c4688e0712ea25ec4bc8d2912ed0f663838387080e0f6423a8425089606fc468811d1c0e15144bd897912ee4dfc4b9461984c21c2c380870d0cea1a041ec93870cf61df42a7921687b30f64203427791e60bc46668583059e0ae41308095255249f407381c71e2a18a415387011d460a14385870d1f060f4c67284f507ee38c41cb829d037e1844218861909e606b40d38375032a1da403782768c33068c0ca806f08a209de276922d11b2204c13b44ed8c3a4d741f586cb118630c48f943eb9b061584688429d8cea109c3b48085037e0a569c58194838f0ae43808ea30e161c3432583d52a0e03b429b8127881610341d1848a81db38c435c81bf024e13cc0d681a701d9049e0d181a901db0dd43b48679032a109c04240958b06333416782b904c21c0475188f30e161c3417880ed033a066c21c81a10c323c5450384ed07d602541f083db0036071c4664095999a1c0475180ed0b06066c47984390342186478a86bb0e1a1c2c15c82cf04c2067450384ed07d6089c1b482d1012a058c4fd92a522ea0a542188396812b0ae41788b2b0b06333416782610e1a23cc7038127012a4a2495284bc824f3c5c093829d18ce30ea1f5c5830572333447982850c521c0475182a7059e0b44385870d05e213d429b84bb07d627ec8ba839708222a449ac8a8b245a34a446c90ad107a477c64c85591ab113b6380870d09d9281e35d8e530cf60f642a890a121d63e542034619999a1c0475180ed087206840ce8583059e0ae4130870b0c9609047c28a07046214dc30c42318e021c3458240ed999a1c0471880ed048223cc78a8583199a0b3c15c82610e1608c47c28537140e1866205840f0c32122c7298fa381ba022a7c2c8f31e2a333416782d10e161c344fd92a507aa1024a8383970d723676213848a8463) (q (ReplayFast.packedGroup 6 0x5611c8294800b00bc100800501e2002c00a94430342017e0d68370802b46cc002c02f03e61a9c06c89fb074a12f400a80050a521d0c27a80d9005e07cc4fd83a50d4e002c17481fb0402017c8108395297d017e38b805f0ec23c243df405fa8fe1d8c387839500be201a002c0d9005e07cc4fd8ec7000a4d645c6932080b3066c0d09174800b00bc06c81f313f6016400283d50d4e0e941008e2f072e080c06e8427088d01661ea864b074a0804205840504560162002cec70016001414e8371034a06b40bb429d833606840bbd17526b1001627a80d9005e07cc4fd83d50d4e0e941008e2f072e192c00a838900160ba406181fb0e2e03742158427000a0d64012c9bf06e10016a3f8769000a098476f869315da2a2a002c177110e1d3447087b10b321d7432f834506e206c47358edf000a090c01280550a8a04e417d8a72846308c455285691a0d0a166b285591b0508c6a3e8126839b08c466441279ae2159454f4015805e08040f983c900160ba410181e90e2e51fc3b18793002a03c439e801f0166049c25191b30aaa510c208856d255618342eb80b50e320734044808a839b073404591b117fa07740aa8893063e41c43f692311f4a27c20e6c08b038f352c4698e72830346c44f9415589ce472c0ee4127801651fc01781f3002a0804078876303f61c5c8d9944309ba389409381811e0605549554181801651fc3c9802f03e60054100871705d212847d141558ed2457c1ff83f908bd049e01782030c960fdc1fe90bf21664aaa00ac0d913f60e9429d400b80160054013c16703010056017800b115a4aa4114823503f60b7c73680150712009c8858163037e0474073c05d014312940b49491220501762cc85451f7a404c77c9002804f0054017800b255208dc29b8ec30dfe009c0df8c87035a3ab2013c02f001600547368389115a071c0178237255214dc761909503f6080c76387930e8a08a411a81e905be06fc35d8ead034a039c0768155024e295c013838d070a0f9419487c30f720734164805d014200b481e41cd9a9e073477e4027846e3b0c84a86fd0df61bfc76387930e8a08a410082df004e0e8c6de819504ef11441cb402782aa0a0c245843106521f0c3dc80271a9e34dc0e6c79d0399049e0a08126838f00bc11b800b2552005429b83891cda08a411a8ec3212a06fc75682a3034a15147e190091f9e220c80c4025a0723f0c8048fcf004a4062093c1bf1d5a06947eb4015805e002c4568237046a0f4c3088127005e08040fd820303e6002c06a8e6d045222b411b83c9255208d41748717002a443c42f83d3054e1aec0df81c701120fac30e8b91000e09dc1c5840908ea1b344609071050a18ac70d9230850b356c2ad8d0684ef1c3c26d84dd04ee17ec31585ff13c109de6ad89e906aa35e20e3c2eb038d0056017800b115a08040f983c905d2005204ec36f0329005627a802f046e443c114885f07a639b49548235054e080c0fd820103d21c5c35d81bf013a0a8c00a84f30dfa1c640e3806b245a236444a8ca10467234c71d89e4802b0c6427a83d309ba1c3c43b85bd081211d400a922d00d5071e14e867a813b0c6427a83d3098e138426d8877218e16f42e9840908ea0054916861d1fc6410c78d9057209a02741e7401591b2237c44a87af0bc21b3c20d400b805e0054a2980b30302002a015c53702c6047477285451dc6423a005c02b001600540e38ec707b5071e0178e6d0056002c00a945303f6080c41081f304023bc41148237046a0b7c29b81631dea46cc1ed81c70c1a510c04481a1035a04747038978838f122c97040a38b3202246b083530cc100ae017801503e60804778802b0145025604a8f10836b32fc0e38233036a15ac54f42338c5618c4118c56b1549071e229856b155d06d63178276812b18ac3188aa50abe356a005c02f002a514c10181f304023bc411b82350016102c20683c30892238c8d9400b805e00540f982011de2025429b87930016068470b400b805e0054a2980b3001606061ac919881db03b40c0862b24ce34d20c0c1811aba15bc69d40ed81da18ac5f040ed830235ea073c17b02aa4422005c02f046e07cc10080151de2025429b8ec30dfa3b1ca2980b3016e080c11a8e6d0d76039c204800b0dc9039e35d8e6d0916002e729800a812b025426e80a3805e0054a2981f304023bc4a2191b2812b00bc0fd8203002a514c41080b703e6080477884f30057164c8d94015805e08dc11a82e904021c5c00f80f10d4e0e94015910b08160f4c00a402b805e080400f80f1074a1a9c1148237046a0ba438b85290a220e2400a840900b21d0c051809500560bac1cb40a3805e080400f80f10a2214a4353871705d208d400a838909ea080c0fd82b5014500561ea8f3d07221d0c00a870e8147007c07883a5045208dc11a840908ea01643a18095072e174c35c94bf046e039c1b780a301124d62073c599046e08d4153880700be0dd41a280a3011218745c886ed0b61028e2cc80a30c3a029e1a99068814716645488a8b18a205ec69e409586f60e543879191068e01dc20c8601000d016600f8e2f05363674454402f9c9e33343808e31038e1c5c1788ccd0e0e1c0438582cf11e602545e180631d460a14168858301ce016411f80a302f24aa4749802f23ba0a2c0c8911320d60dc42fc83d50352) (ReplayFast.packedGroup 6 0x37ac176870b03f64b1416881f300ce098401286bb036a06940cf8227012a06b41c487011d461c341018237046a38440e385370056103420587d50aad071e5fa92a5276906d617e8edf0cf61da41c3947f091608dca1240258e161c041ea864b278e087417e82290456009477d4067800a437404a838905da1c04751802f03f60804962870b0e0e1c346f5820303e61c5c16f81b5255214dc0b18067038e0e341398267053a039e1148235009a039a139ce750d0207542458237046a1f820e3c537053a08a473681c6836b001486e809507120bb43808ea3005e07ec10092c50e1a37ac10181f305be09840da8067044e09cc11b8235038e013497f840f0982122c0b1887300b909ce1b8819b034212fca4b41c7846e08d4205804d074a058c703908f1de9019e385870107aa192c03393c6836b001404a82ed0e023a8c3868537254a130a04ac00505da00bc10092c507a60254380870d0569037617e81a527dd025601781f303f6080c100800521ba0bb46f592c519ca0254385829d046e08d40cb83d305060e8c8f48e670811025638083d30e161c340e382b51d4614441e980dd0d720224a5783eb012a21cc0da41c78e020f4c385870d056a071a10ec70b0e02463a0e3cea30a2213d41e981e901ba1ae4a57808b186a071a06ec3d300ce098433a876906ea06840ce84f280cf192c3118229045641fc77d82fd004b0e1c9da4005800a45ac01240278ab2272a012c025004e0094075800528b600bc033853702c60874097835d218a516c17982e903f607cc16f826101ba1acc30e8325202e40dc41988452186480c3688fcd200e066c7b940dd84c2037210ec00528b60094075806702c614dc017835d0439095640d874d11ae41c446c8895014226ec1198c2713c5087617981fb03e60b7c0be903504c2405410e881f1092480c7e5818f0336068c3278229052908768c1881d0da20c8c802822b1e0905f611b822d22320dc206ec0dd0dfa19d47a3917f045207520aac7230fc5036688a8237046a0c6204dc3d718ca088c325908b0c4100960178005004a0ba439e8b5b016602dc033835d28b6058c29b90c504e600bc0fd93d3061e08b4114822b20fe0dc40ea81a10cea1aec2a8809b025e055204dc2cb1e0d009604d800506ae00bc77b82290049026e04d80d9000a00bc10081f302fa1bfc71984bc82ab0d4c30e9064813703640028067218a00bc100820303f607cc27a84bb0a52026c12a86fd0e3208740aa812f26b10bf621388e482ab07a40aa834504c23d1c9ac874d11b2235c44a907115222a2c74492f30eed0876439821c82ab16640aa8353061a0c3c116822920fe075435d867505f90c360ce837106ea08dc73687691dc21aec17e415583d21d3446c88d7112a41c4186830f045241fc0ea867515222a2c74492f30ee60554656430d8e9a237c3d788d9112a07a40ce837106ea2cac1538e6d0ed23b8422f8a9108ea3a243678cac82fb05f4017409b8a5213d40028067218a00bc101825506ba026a076c237046a0da4076409b83d2026c187821104520dc402c8a1b263a4c7c71c8c5e81371bf40ce81a303560c341b8837522ea0a9c73687690cea1aec7a5812f06a6187481d8fd12016026c80d42fd8c3a41a212ac02f000a05f6174835d01b903b62cc82a30a8a3d7478c8fe102fa3f3a06ec0911e8502864eb89d513b248fc4e84067800a00bc033835d005e0ba43a08091833a0c4a033c74105d20d747a140059c9e0012005c50713b100160028027005e07ec0f98005079602840488389000a03ac01781fb03e60f2c0bc80dd00160ba4101871705be166412a910b02c61d0c17e836f07460c1c194822700ba1aec88a89850ffe03b40c88385204e413c7ac906500ce404a1c2c353063e331a076c5990fd20474076801486530dcc19487630ffd0dbe894800485fb442c3a181630b320dec0bd8fbd1d8a2614823822720061aec17e860120c90ca60ea83710322117212ac09107120014075802f03f607cc1e580dd0016080c0f485370cba1e4c7518f0306e61bfc37e871907f20fb41a283970d76104490b915b06de09546d58ca128fa452a12ac32904aa34bc63c8d8119ee308c58f848f0b823af21b7c59902f64f8c60f89d518b234ac07e8fc48653435467642c9912a472a12ad47d02ef350c2ad8cee8123001401380050c2202420aac6951b15024600280eb04aa442c0358255000a03ac017820303f607cc1e583d3156203740f4817701120b248d8815511261fb4225841123d20e640484255800a03ac12a832886ab15846bc43298a3a01aa12ac4f5005e07ec0f98005079603ac06e820302ee022491688d9112a095437e8328868f0fe41fb8242865313d4164c089245a236444a83d3059247a41cc83a30fb50b26044922d11b222c4208844a84ab00bc0f9817704020f2400283cb07a603ac00582e90406095415ac1a9035a13ca12ac0890e2e0dcc3b1870f0ef232820bbc02f040207cc00280d505d6037495481fb04c21aec729921681bb0014013802f000a22b40fd80a1000a4aa47638717005e08040f982e901aa22b4325817702c614dc717800b03f6166412a80dd07d60d4c81390630d861ae483242558c961d7412a82b528ee3bea15ac6ff07aa192c1cb8d9d08090a760df837084ab0f5443b95090c4505de25086b904a9))) (q (q (ReplayFast.packedGroup 6 0xf4e505856516390f3e6cd842524290d9e39d836686271a5473e42b3876a19548c9400380060acc18986fd10ad0f2e37f8df6879337c41fb8e00878716546434395a30217da1c7d13b067d0516175814500450e3637f8eaa8717019411e43898e3e1c7469843879cf643d493643858b7e18121b7d14914010d6e364834788ea30c2194ca6f0ad2156c54342ed85da15a42af8af086473a3422b4319947e14044c0855f12310c4e130802108590c3628888ba860f148c76942fd9276157c48942ed93fe156c50142e98b0e3cdc7928d3e85bb158463842d198ea158462d42cf8ace314a0bbd14b02ed0b2e9f18d470ab633ca15ac93d0aca244a156c24702a612ca14ac92d0aca275a13bd14d0d3610ca139c56d0d2639e210ac3d30429099e4ce8567135d011e023803f01a909562e68e5320fe187a0d7c18f035d090e3259286847327bc4f9869713ed05c60b88550843b156c2b48a74826b1734735867882533bfc09481351f1508660b784a50856155206ec1f30ac2316439a80dd1831080e6868eef18b907ce0f99225245508063868fe883f7174c0a2c30705f900e601c8145033107ce689920d1a1d07461c68df2832f3b6c674855f14e105ee13088e481ab120c340845e81a318ac4f9408d8ac22472033c75d111500be2b28ca4800b00143c68219000a00bc3b88ca7000a4d7c03392b50119019e002802f01aa0804068945303e605ec96282ed016e02cc70490e900cd03c62ad89ac81a300140178021003e006c0bd80f101a20bb2017c0051c9e00bc7188737011903560028ccd01a31c04718408d8f1a0d8435b837503421dfa017c005005e0d843c69228805f001411881d10c5200bc100820301a200143c690e90eb61c5c0cb87010e6e0bb4046853701e2007c06a907511160f0a06ac78d2969023601781fb000a1e3410081970102074410181f301a20e2438b805d21d21d6c77883a5043a31bc39b878d06c232fc314837506e645640d08235091610241c6808d211e3abc06a89cb137a15bc4eb41d1800a0744118c78d044f0d8484c41d183a21c0417680050e6e1bf4017820103f607cc06883890cbe1e34874835b0462089c0178005040207cc8748ef1043a4d62113c02f03f600143c6820103a21c04176835b0e6e1bf40f980d10712197c87482270463058c29b80f1016608c43bd82611ca64aaa118c37304c2456411b8618844f00bc002878d0402074410181f30eb63bc41d2821d18de1cdc38c86ff03d212f427a874d11b222545678e3b18bd087621594be83a338c40024197800a00bc2868465034a07ec0f9826103a2065c95581d1800a00bc0f982010e2e1d6c77886a7074a174c38782e90985065e25991b281a3449c002c005194e0342073c8730045037634d8d7481a300141fa80d111b6037458a88732555037600288db162a46ca06ac56b154502562ac8c1480bb1e5c156404da5d608f200ac2610ce900167278004800f266c2b389ac800b001438b80071ba6318c86e82f105da07cc10087070e0200540bd92c500563a8c040805d01aa104c1d188730906116420880dd068a013430e8d61012a1fec47891bb1d3a1dd206ac70b0e020f5432593c680bb001c00282f104021c5c86e82ed0e0e00ac3808ea303e605ec962870d0fbe017421593c2800f00140039011000a001c07382e90f32035439e835d0049035600280e703e605ea03bc55f195d00961b98229061d001e0738201040607ec0028717032e03543e28db71d4e14bc0d48229046e08d40e880250d721bec18c8077000e20640448b91159a30e20e8c7170eba00aa0e3c56b133506d61a281b4832f00143cc819728fd06d690e8433229a51f4530419781ce080400281f302f603c406e8369035a510c002823703e605ec3cc85b9108e120c02e417b83a21a9c6e440e7800a1c5c666870d0e0e1c0438582cf05ba00ac712806301ce23cca4a859681cf00143cc80e701ba0da470c40e791e6001438b8ccd0e161c3416782dd0e021c1c0158e2500c638f43cc80e7034a0da40d6817b1e2a0ff42dc417b91e61c5c0028ccd0e0e00ac38682cf05ba1c0475187990c9605ec1f285b882f71c3420484830aa2017207ac92d01db15a44d640e7800a03763cc80a383860dd2026c04d01433b542b4855b1241025612893690cc5019e3ef805d892245ec026c31f17d500ae75382b9004b1e646db81c9210e06940d681951fae11542dc40158a2e3392002ce4f000a0bb43808ea3005e07ec86e8201258a1c2c383870d1bd6080c0f9871705be02541c48067068a09840d68025044e1aec00a80dd255214dc0b180e70056090c02683e9071a03d42a783eb02f60224831404d834a064c0d293ef032e21641d182768057058c29b81e90c5208e402680a104aa15844d6401580ce00146f590dd005e07ec1768201258a07cc13080250d76089c04a81ad07121c04751870b0e1a080c16f819f034a06d41c685570cf600ac1c7821d02c601740518015009900ae11b82351c2203b476b802b01122e442a28bf50b6227a44f094f1283506d600282ed00ce06946f590dd033e00bc0fd8201258a07cc13080250d76089c04a81ad068a0e243808ea305a21c2c386820303d20b7c0da81c70aa2087425f816300ba013411c829501122e4411883ea843b14dc1a381ce838f00bc100800521ba) (ReplayFast.packedGroup 6 0x3f6446c8895223e13341cc80c308c2130a0a8d231099644fa042c59311e602145b4856b144d02162c988f30c1a00a42c988f3025e026c98985ab0e2a297404284990a02148c6fb911b114619ec0f785cd02a116ae2c988f308674a3419085e6813700a42d5921d0b2623cc2d58489251a026c5308799086617c48a6866183d601822f3c5e7174d12262c98661091119ee7ec8a5d0c3e236471085bf112a36821c1c715057e1b8454a8b4f07060752244c5930c9e0afc3cc84890cb61af437045ab8f3216aa338c64b24d5198615f835f03aa2d3a327c2bf0c8a49aa30fcb610ad6287a2d7d09b23d5164e2c987ab0b5d174e1a282a72a2116be002861f0b5e0c742e9461f800a16bc306c94f0ad624522f9c00523d517c65cb856725f1162e27a858b09f5174e4b3856b122d172e85289268b5f0c7c1908a0f0ad62cca27dc7450c160c7427d4597977225a22c9c00516ad147653f8c9a89bb005c47144d18e2a019a24dc55910d511a63cc8746887b126c21e445598d21bca210c6550f5908b611688ae87f70b5448243df8ea238021eec65b25750af6957924c80071e345ba86ad057a0d843ab813f0e021bc40d385951096000a138c27116c90da61268b4a861313d40028ed30b2d09f61cc81ce84ef1c548ea42718ace2dda132c565143908964fc856b156d05463af8499261d02fe134828a810b2d642b58a168057087c5a040298056312401480850b8a24a431e827d23e21cfca54815100e6099411283a70e26489c05f8f4083bb07141bc41518e7e18f494981c9286a0f72042c029010a0ed432a93ad0be502160148c4900561954042868d07be1994895860d0c3219c2042c02b06ba00ac62492e507f63124014802b1b6e01cc002827702a2099415392e50caa13443a286b30e0e07748d8827506d240747fa82711ec2021401f80af05ca3dfa0a8c655048a07540318151054a4f4c05881a327dd09de0148c490056134483b8f1d038a0c2432a80651d7e0a9c38384f504ee4ca473f876905490c269fa802980520c2449483b525550c26015845506be0d140148c49000a134418483b50842174c15984f50cc11156184859306120ed44948c13189200ac1fd8309182600a462484d10e8a0acc39e82a71e951086184852b05650fee39d878d1ee90da60f9869b0d2a1372184c029255505462fa83fb0be103de07b8150805300ac1ae802884ef0da432a8065029e0c241204029805213d4159802b04ee4d7c39f92930386187a13bc799189200ac12786c5000a312412786b31d7603cc2688655251a298413b8f7f05ca3fd2127c2bf08a900a628e824f057200a2127c0290056093c1af82bf08d1093e1278799005610842348e850b5e0dd2234c0291892134415386ec88430afc014424f80520a9c624802b09a2093c1af84690dd9093e0438c49005600142688ebb049e099432a86e4849f1e647239163061e06749c44029989200ac21080290d1a1cd41458269248e172c74b4029884200ac014835f1d0a16bc1b8402988aa312421085310056093c1ab82650cf6312400280f309a21acc32a824522be00a4a90864f1efd1cf632a824503aa5402210c7990e7a1a341488b2308421a7239ecc49000a134474f8655047e021c8b186e484a7088c129422f845e053a39ac79925151c3e0e48fd68e0f46d464a8d2919791bb65db84331a522982375c2d306ae391c8b1838e8dcb03cc80a8ff11eb63dec13895208d8b1cec7ba46a7995615522e9c5d31be119ee31f926a844b0b541124671a25609a2330d3811962484462f460d86ae18322c8c5911d09193e13b8a608c4706ac8ba46019fb2422489c45fb838a2cb22c1cb7b16ee2daca088b6e82eb0d5c723825f02e9010e0df91ee805700ac01cc2b91a4900ae2c180050056010c2fd86010642188c5ec8563093200e44b346238b0225ba300cb330ac62cea2fdc02b17ae010e2c18c4900560014268831d008617ec039831d023e0c7c390874d11b220f4311831d063e255c30081c502a63f5a311d3ab0ac6126401c894e80870014951802b8b06010c3898765005502a6389875d234900e606f8c81007202a230fc63d07b918661dc83a7243d183632a92468c032afc19b8b4a8bff0ae488a45fd95f2158458c45fbaa1a1ad49dd45f796ee38145bd404383921c4c84387030bea010c1a8405f8f32017c2db45d78f32359a2e9c1ef0c8116e68be8b768b630d1445a459789ea3c4c2c581cb0c15160e2cb858324d1165e2c180052519164e27a82b28b07147400292ca8aaf167c3644545863a2d2a29dc31d17c5147632a83b50a46464a279d2c9174513b63a2874f168d138634d8a588017140c00544dd8a0e27c226dc7992939134631491a1011113066a28a3a89471d7478444a19636158457d44918e3e1e9a200c401160d1156342864d1121114e3588e1288971d6c37544499ea63a2219bc2c7066d0a0e2b1856115c501060208282888f14249c1415982b2272a218c507130501de03b8a890aba297a03bc56b00ed10ae2158c2e885b148c72f442b8a1213f44bf44198832301c3948c3288331cac3968d388827379c4a9440ba4f233c2200c4010a1213f449c4401927a140458143e18f1a069c1f043f58c52213c04443ef8f1a0d847a743e797de2a321f0c3611de50f6655585651afd0f5e54d8d1f1539)) (q (ReplayFast.packedGroup 6 0x1c1e21492de866716ec37280050e0e1d8c18e831f0fc20cca3ffc00503b11f86002875f0f323e5c3b587c392a215a448a47638e0e16ec37287630f8643f43f487db8dca1a3c7ec88df0f5a21bc8d647c38dca16ec38387e10ec700143af87991f2e1d8c3b58bdf23d61f6c1a291f717e51c1e00285bb0dca1f0c383831d06671ffc08f87e309324f0c20887e906651ffe3728429297e1f8e18e81d88e0f001437287e321fa1c1c3f4c4f51c451c1e2dd8fd911b21c1c4e947e38dca1f8621494bf21f91f0e00285bb0dca1e643e1831d0fc611643f043339fb2236446b88b11c560cca3f0c7e909ea1f643f047e9823e1dbc7ec88d90fbe20f473b91c88fc700143e1831d0dca10a4a5f8dfb0fbe0d2413987e182b6182a3efca110ad22d223e1c0050b761b943e187db1fb2236446f88d70f5e41c43df870715a22b4c481890119d51c1e45888950e0e2d0c08f8fa716611efe7ec88d90e362fcc5ce88d30f7e07ac59a47db89ea1f6471187d48fb3161492547c38dca10a4a5f86e51bf600143ea87c317391f560ad84fa8f8700143728fd904e623641a288130f7e2cd4515832103d6133494481891d4a54423dfc8950ad2283c3dcd11f096a13323d8d1df24bd1eb660e8a348f4f357c08f427395da09cc474479d84be4f7a3abca0f0abe2ce20a1c79715ae050a2ddc88d0dc915261d7875688b3120c1d78c4f0a4637246e285bb0a92448422c477b8fb22f521b4c369157d1de6508824d13f10f8624c85871c123cb41f047718d2630c23b2c4fd11922e223b1c79920f611ca3abc79920f63722026c065057201323a8c48708d1024e21480931e4e1c247944747945e15943a3474f8e9e15642af8a928e9f351c2b28a868e971d2c2ac855f14091d2e584856514051d1e2ac8a2c86672d441998eb48dcb001437246f39c76257444946e58de60c7453986f30dca329c1644743900a3a22379d3170dca2ccc18f894f0f564a322e8c5d1167e0f748fd46e58ad61b9418e832116ae245c3d58a728dcb283c18f89150dca159c50a46e7a652461a372c7ab262d1b8610f90e28d5b1734987404d862e013233dc67d15b519c60028c0e810b02140148003263d1306190899282130c744b240038212000c26084fd09ea0214338849b0aca29dc45d8a528ce3158c260c08502121304a528085265a021433d46358ac60b2229dc44327990b2618e8c608007000c08494c1010a3534372400382121e340028029059218a404480030a761cdc35883610ead14ee31886348593042404282c90dca4aac2b185650e7a147446c831d0e9a29cc38f859114ed0b2629d80850dca0b243628d4c85931b940428671059232e465a924311b21cf495542c98ce21b94042921b143615ac8448a0511b207ac164467b8ad64b4a338c6ad0a771b94042853b0dda15ac19089228a77158c379446192b214245cc4109810a00a498f81090e961184042931c89c3291c5d1446189c21b9c15c831709c2042437084fd0a121b9437382b908c20c743388f7712d5138608486e10e36021433d853b09c11b8637382b90dc20c5c37086e5010a1b9c15c867108851b8637280850dce0ae438d867b021213d4230874300ca08f41088d23197232d42df869b0c0a228444a8e6909360e647108ca485130ae43709295048a08fc0ea8b230512380c83547439a461bb2373c6e50cf60214084831d0dce14ec3a187470632088c53947478e36138650d90b10aca13823a1c0850de51b9e372867b08c20c74042853b19722b9c3768bdb03d61b9c64f88fd0d8a32d2373cdaf10c615b41e285db203e32d2355c5cd296114ee0428d228983001498b41098982022409786310c5a042429d944901121ab433e86ab226d14ee0028bbf0ba22ed2084c4c10c5a18c4097808902121b9c29d80890d5a19f435592c68dcf00145b285d116c10426260862d0c6204bc044862908c200a43708109063a12243568a3715a6021c2958f48891304bc04480050b5e12242e8c67d0d55042631480890dc204bc2308005010a00a42e885af29c62e7c5118ac30a56042418c8071010e2e141108573219616647ac45d18dc200143cb82bf0cfa1aac373823f048a021c560906b07fe3d32260c085263a1b9423080851fb2236446f88d7107a1ebc838867b1a46286c39e826b057217442b2851d11f623e424c8ceb14b6454434184c10516091c5f388b502a60d142a881a106e1174615c826b010a286c24d8fd911ae41c446f87af121e24446528ceb0ba21a0c376828b04b6432a39ec49b112a1cf42b2851d0e0e27f239ec89515ce3294383c4cd19c2447a33dc6e5010a348c15f80850cf61bce37685650642246a376c32113211aae32286aa8dcb001404293168dc30ae434192948b5700142d546c584460c6235ed2ed16f51ab615f867b8cb63afa2d5cb990b27158c5af44898e8a0c74190908e88c34aac042c08521f2164a18cc065292502162c98799010a026e1ae8bde810b164c85180850642026c497856b1339026e04283210052370404283210b561c5404d84890b2604bc47984cb03d6118427a867b0b961cfc11192b10ce2192c2bd82a70482397418c86db00c621b42e6912f104a3a6233dc67b0ad6263447e89988cf724ac47e891e88c307ac0978fd911b2225471d85cb0e7e088c23044cb922615ac49a4461825e) (ReplayFast.packedGroup 6 0x15c06180aa80af04ac0098399053e36ac7ec871b11b253ec37d811e8027369c026814f00260d640b3817e80270134009812b029e13b438d858f0e9a237c3d791eb04020dc415383171d52064c0d186cf08ea42cc0d3816509da47ac18b82a70e361a043a688d911be1ebc91e86930d363b7c83f8e6b07161d1402b82430a6e0daa1c5d2cd26a50dae95c8fed1c0e192c1728b3e80af01340bc87450df6015c9a982430a6d0c5e153871b0d02030c2c7874d11b2237c3d7923d0d9e1a4c34d84752166117c37d8e4926a600742e682611ca508060a791eb009a004c09584ed068a080418b80c31e7d0c5e0fd871b0b1e2bb43a68273247e1a4c46c8e590df617349a9420184c20694759414f809a053c1008167032508060a7804d01b6004c340812b019e0bac1ac8309084e11740c7833f03a208020a7c04d0156013406d80130d0204ac06180cf05d6053c1b882a70a9208ec14fc4f521b2101a11dcdab1fb2236446f86fb0f5e16e491e869b0d263b7c83f8e6b06324d4a0a7c04d01b6004c095814f037b13d414f414f809a033c0d6844d068a030c3408dab15da1a4c76f907f1cd606a41c5834506d6162c8418db1110e1d3446c86fb180623a4a2584f28027369c02680730256004c0cc806f029e13b48f587a70d2e06f409ecfd9027a47da0dec74504ea0ccc283824d2879053e02680ab002704ac00984ed23d6163c38d8fd911ae41c43d38e2d0d2e04f61a284568027004c032851f0219004e061812b110e019411d8769080e1d3446c88df112a1ebc00987bb068a04f418e84cd159104f608f91d11d1247dc1c381e9062e2ed2009c4070256030c02680650476036c153836b037a04f40b4814f257e004c0ca440797d20c7476441bd910e1d342fb88d88027068c64385530026101c207864b09c904f635c804d0186221c06784f5027a1d3446c88d7112a21fc2fb8169037a15b4372864b171a008c11083190c4207a41e288d30bc21a6444c46e5910e1d3446f87af0dca037418e8aeb247a30fa2fbc6fb271a36ac69491d08477221c0268375100606b40d284f5032a1d3446c823b190e154c228908284771bec9c6929f0bed04ae3c6942e80af3dec7b58f71046e08ec0958f6f1db200dc02b46e5823e30043a688df0f5e1b9237dc31d099a2b2a372d1d10d961a548eb41d187aa0742355c0e91d51185e15c81dc8b7702cc9ad458f97fa0c74283445791b2225481f839911be1ebc45882510d921b2c2088475054e115c3b483768b171bec644425fa2b6394c12f802281b7036c75445079bb6141c2848b6e8a930c2c04786bb095741fc7358318889b10a40b48552888f01341f0c3e10b1e10c60e48799238a10b679688aa87c31e6403386f127e10da60e4807f034e0652066c1c90c120afc0d680cc82c31d1447f81608667111c2188c52861b1a4c0b189a70d5626a2184c79d243d05fe19f82db2179050e24c832c809b0014372817f01121a043188309028645948f5804d0a562c3c0f8843d0c2d050e18486e502fe02243188629028647ac0ad8adf0e9d0c26186831d06120762186d0fd061305fc31885bb194e47aa0c6d07d211105fe002817f09ea063418e83330dca0f841b48309061a10b403291ff03424afa216c8c927750c26372831d0612056c18e831f0f590da637283690eca13ca1f0c17f031a0c7419986e50a9207620bfc18d063a0ccc0bf8f3b09da289c1f087ab0aca13ca1b4c7e109d905fe0c6831d0e421b940bf8715089a3ccc216874d11b222c49a5849908fa047c9e1841117aa1de42b28368885b05fc372842d089b05fc0c6831d066613b45138b6d0aca13cc2c4887088971c54225417f831a0c740ec83e10dca11340bf8e30889b0f840c6831d089a047c2c585c10e421d34a7d88d9143230243ef88b10b0e141479684ab15720f345b9458b831a0c7496b81d8889b063418e81d907c2063418e86e505d228621f0c18d063a0ccc6a0430d89ea32ea0c6c3e10e8e0c343728adf03190c361f090fc831b0f84372844d031a14243ed8bfc831b0ccc27683e10dca43f438a8f330e8e1b9487e844d066613b423e818d061a234c2b289d303d6283a186c30d0b150f861f086e502b61d5c2eb458b8e3e2cdc190896a8a93056c2c584ec87c30ccc37285490fc60f842938c0524ea52fa1f0c6e5066613b43a883e08fc71f849448321141e15a459a47e182b61b922a4c6e505d2329c2764333800a0ccc2a487e1063a4d2a3f0c54906661d1a3edc4fd119225aa3abc55f265e1d5a2ebd39b167115263cc85d70dca1f6c2a484588fb71b942eb87d58e2a1e6403347bfa1fa0c743ff47ad922a1d8e2af89548baf00142eb46598f320ae48888bde8baf0ccc5f5831d143113ee34082bf090e45a42eb8693038613d49de8aec86671b9427d87e909f60014372833308fa196418e811f2686028c19581871f52288a32cc6e5066613ec051847d26860cac3f485d9000a1c6c3d687db11a6061c8b08f6281471e641ac80a2830f3f6446f87af11b222c438d88d30d2e34a40c3841489f700143b187e10dca393c002871b0f321efc18e811f0faa1f8c32c8e050d2e22c40e582511f6e13ea3f1c15b23d51f566288c088f7f1b943f08e4f000a1efc27a87d90fa91efe00286e50f7e2fcc3478f9729f247aa3f0c6e50e0e0cca3b1c7e321f9))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec158401f8572010c15c801f0486023200fc0831192020c001824323de07f40f8906d24ba007c38a868f2982459409781a10d760f6c05a812f05e6066c0ce8551061e4174115906920963c648168fcf1f8611c414c809f024a01a205ac0d910b1020e041835d03a9020e1219165025e53040a88243000653040fe81f1025e1c5483680830e820a341b8834501b208b444987f320e21fac46f860109ea1d2425f92fb08d61e0405880b50ada0c5427781290b7a1ddc10883c50c0e27aa116c71503fa07a42f0822d0b7a467a146c1fd03e241b428881a108d5020e00191ef03fa020c16481fd03e241b4a609165053e0a32164c19b25650a7e13481a106ba06740cd848b061e4f4c2a8822b1be63c3488e427f879e2ab211fc21f03e208fa13ec73f044643249868aad0d89099e6d78515035a068492c822b165900aea14802a847b1d74785422d83d207c40fe827d0bc906d63a692010e3e53aa0c8c3cf0045062e1b8819d1b9d0546002818b0c02236446b9071015e22540a8418b800a058428383210ac652ca0bec0650a3e17ea0a8c32104ce442419091bf225a01e49fd84451321000e00180bf8572010a025c8a111da0542001c003000a012c05f824302fa02360ec83211c7e0234491417d8f32145c72540bf800a196c121804b0006192c05f848308d2039e0508321143102fea60881b05721a3c097874502c61d3446c88df112a1ebc8d9933714d644b471d839903d20e1c8ee828b1ce601f412d842909ba039a03cd4110155012e001864b0cb6530404281e90bb24aac3cc81b517bd000e001804b057201e41fb840302fa08f410f82b9039e09fc0c5837906e21da41ab80be831706440c592b3045909fe15c8d1b032247ba03cc0030572012c03c81e7043e097c1c6823c80f3000c02581f103cd012e03c81fd00c60edc074804a84bf0b5410f912e83cf4504465402b80ca4e742958e95076e0e94384870d093a4984556821f03ce08f47388a848007001415c825f0d1e0ebc01580031c4611f41e4840307fa07bc6d4817d0516444c11e400384be00ac347864b2982232440d80030cb60014097905d02fa477403e827109ea1d3446b907115161d3c918934b08da0c8489e427183c22ca4089402b875e49bc015425f810a05f61ae817c84870ae4a45402b8d1e0ebc032852b161e12f421e80d30e121c341de8aad043e00ac11e827f2725000e291800305721e646e881a106f108ee291800511920ebc0f081131b320e4c45c40038a460fcc2418dc90dfe1c343e282b904ee000c94c8735045a44ba10cc07f1c8a16ec0ca4201843207ea0f2c2eb0d76097a0ebc1f103fa324455641d3800a004a0decd8d0815059603f868f0f323ce40e4835103a5002e00593e8802701342ec80130c5a02240b293f5091217420b2c04d002618c42ec85af20ee42a48e88631063a38d2086c07f0d02477408683af27463cc42138d1c821b01fc34091dd037e395a009c04d00263df408681d7009a004c0df8164821b01340e281bd01be043486941bd84020794009804d038a312c15c8371068a08ec35e81bd196e09c46ea8aed11d248fc08f86930486159c2b18b6e84872d745b085730b9a52c45ac423b83ca0332100c04d00261e3430b41e5802601340d7c1c502cb01fc0ca81a50fa1052e1b0914e802701340f287c50a46004c0a581e5035e013419082c90aba159c0b281430b2d075e0eb853a83cb052c29d801303af18d42b1894f063e2cca0d7ccb7063e165c0c9c567129d052e0269077009a004c2c08013015e033618e8bd680270134009814b019a1e646db87c50f5613441a284f523d61e9c8fb83e109d9052e0df8da6821b068c0a540cd8026043429d80cd09fa142446494e12775033602681bf019905962eb831d279d0336066810d09da1c6c3a688df0f5e075c8f58013009a1aac0b2847d03260d141b88309054e53d48ad41938a7613b457688e9247e1a4c82e857122b6175c8f1831d063e21d44ad416580260134066810d09da1c6c3a688df0f5e236444481d70d0247ac1008371054e48f4367869308ea0794208842911920ebc82e85990d561a0422f81af0326130c0a981a302ca123476f854720fe3abc2eb41af9bc606ba100c4ed068a23a413988c920b9075e066810d09da47ac009804d0e8a01cc3d385c100ae13d44648113085610049dd80c31e6905fe34b8e2d07520d1c476413d8d2e04f2086c01328520132066c2310099004e0268013019a013400987c509ea3a9c1538db7068a111c08691eb09da1aa47ec410d82b6004e02681bf002502ae7ec88df0f5e1fdc46c88950e3616fc71d912d273248fc34d86050c0621448a9846280af3f64628869711b2237c3b487af06b5004e6d380570256004c1cc80ab09da47ac2c78fd911b222542ef85bd021a053e7ec88df0f5e09cc18583450d262032086cfd911b222542f2810d05ca033a086c6fb019f50c48c540ab8156013406d805700260e8c1ac83088157013402b812b021a036c05580cf05d60514047830b20fe075c18c86ba821b013406d801300ae04ac34080650156030c067814f06e20a9c11d84f5021a101a0a7c0db0156033c17586810f1e113c33c84ab1be5015e00983990256015c27687a70b1e21ea02bc04d0256004c1cc80570c22221c20394fb023e0c749504057809a) (q (ReplayFast.packedGroup 6 0x62608f8b8f030707ec041417d825e3f6446b887f11b2225438d832103d623241218e3b20ba1bfc38688e9225e0d1411187cf136d04f602f803d26a20c844e6855913b1027e02f803d276e0c844c786ed0aba270202fd4a50932027c27a88a31c0200f400185d900be043e3e6801d041e388c042410b84464b6a02fc09f0fd2017a05ac9570ac6253a04fc03d0006042c04f8135021e11f409e82b5064202d209ec12f1fb22364458871b0932090c08f88d3278607a420887b117aa0944327824d0d2e2d42087c003013e00f4085812f12922324087413588fa1baa087c1b511b21264121817c813f042c464810b007a000c097810f1fb2235c838809f026a0c8455d8abf10f2309c349834525ca2b0ca0880571582004408f41359fb2235c838893d127221e46138693068a4b944a2941100ae25040088942813f04bc7ec88d911621c6c6088437093214e42548243111a11f404f811f11a6015c0f68b51049a0dfa087cc11007a000c09781b511b225244588437093214e4254812f04862d545c4871f08fa027c11f811e821700f4001812f0bb2017c04281e904264c4438c820f003a03bc3398df080bf000c88140419a0a0c844ec8563133900f6002803d008213d402f4041821e00f4851800300821eac097810b1fb2236446f82ed1432225426687af03d6447c7448399096a0e5409e832929160a9c09a818303121a0453641838d9e4de409a413d83960afc30481ad2a21043e01e81cb0f32043c27a85890b6d046e04286e70f45043e01e90ab000601043d5810b021e056c946410f8f56043c0ad85f0821f04bc7ec88d9107a22543cc81cb27121c6c3d581eb099a447c46985e11c760e6425a85bd021e046c45f8a6d03060624a3185d30269046e2148fad02f60064040410fa03e4532085c03d00821eac081c15b14c1017e0e5805f2046042c11740b593f2159455f403d8082000c05a803d0382040c7268ec903d6292495585650ad22234668906f11fa407c5354103a366040ca528b0c820713d4087849f0b22548c0d08296807b02d40208103236604bc7ec88d9112a1c6c001811b0a8606ec0ec813d03d6062c01e856915e5062e2b0857c827b4aac46985e11ce616f4214817a823704bc001811b25624b9c5358fd911b2225471d85bf0e36076499b813d05c207ac05588cf091e2bca08dcfd911b220f44148813112a07649558a3d027a00f42b48af303d6133408d85e1030639cc2de8f8717cd04f69558fd911ae41c446c88950e3615842b28a6313fe21e40f5869311a617847978e72820702d402094a506dd02d60018041016a040c09e876f09ea348c0178133154d053e2b2855909fa29d2017c51d093600ba09ec4f51c02034c24c88a31c4252fc811821f270d040e08190cb0267087c81140b58006062c020813d029e4d2c0978fd911b202d41ab92b3034604cc121874a816b04bc7ec88d9107a22543b7874b148207ac12184cd1c76123438680b5179e11b40c18f21049102d60978fd911ae41c42b2855914ea02d4541414f827a01040a78adf262d053e001812f1fb223643b78d2315be1cf209ec003008204f4081ca8b0e761434873835f1d0a06841b8902302160d9c15f821f04521e9408182d7010a038c0a2413d8316053c09e817d97461594513414f8b2a3a1209ec13d141a159458f413d893204bc12188d90e9a1c7c53e85651a5d010683b8040826b07ac13d82f7102a1ba47ea4041808213d40e290e0808305f409a812f1fb2236444a81c51b4e42a40018041067604f40a787b9253d053e0978fd911ae21fc8388cdf2446320c6798cd124621a4c4538cef078a095a09ed217025e3f6446b90711b4e15849f18559190604f403c8ce30d264e3439f82230c963902020c135025e3f6446b871b038a369c854800318220104037818d157e2c6c5798b0315ba04f424785fd28be16f40a7418d825e01bc7ec88d720e215845778afb10f204f4a0886930bfa004457b406f85063f245794041982204d40978fd911b207146d38f1d2152000c02080db00de06345cf813d023e08040a7922703be0baa0c6c12f1fb2235c83885610b062dac5bb8b7310f204f439f864b0d26095408f404180ca04bc05791b503d613340c680c3237e0664362864b00825412037c12f1fb2235c83888d91026225438d81c503d6133488f88d30bc2030c25a85bd033201bc13c827b048e0a9c047947919ae38a467840b5844602d209ad0a9038a3c7409a829789c62c3209ac00321523c74116828d03d605f409a428d963e158457f41359e3a36ac6088cbd038a369c09781351b0a063480f8d7a826b04bc2b08cdd1a2611fc0c68d0f1a121a0421481350d89007e4268e8b01de0074107801e84cf1cfc2e6825f02f5090e44a84cd264a447a11fc8d3049a07b41bf422da8962e8a0ddc2d50dc1062e46490d104ce02120a8c681085237cc384847281b31c1c05640b5825e309c2b983450a9a124204fc74d11b22254a7d911f023d026e910811e8007001400140838eba1ab2001c00300d31e6404d40038572000a00fc8c90109000e001835d0315000e15c80430572007c042868f052201f414582430006530411f8245011a10dc8b2826b025e41b446492fb04e20ebc1ff83ed098605740599471256609a423e905d0b320d748169039209641a482f829708e2) (ReplayFast.packedGroup 6 0x41b202ec4d1028a1c5402e8091075e001408684c301ae0bac07d8023043e03a207dc68103a2109c1cb40e981ae030c268809109ea1c5402e847d050a002c1a9835d03ca0c3c07d81831ab618ac07441838ab234b46bc84931a1503a65ca8d5b18da2c4c2df8f348123006c93280e91d52367c37f836d0121060605f817da2064d9a0a2c17d04ee088c3ae873f0b9a44bc16a8715104a4ac40c080db0289060639f8ec7000a40442bd807682fb3b1c041417b88fa272a0b0c9f5139227b460589e682a326cc2ac89b0827b068c31141359be2126493280d7032104ce45181e6821f088c632826f09d21734434805081071c54986873f04be036c8368023244e020c058810b0986068c1d78a5526cd036e32582230e7e018c1db912f04821c3491740d9a9ee2e82058c2d70162042a025d0f90095029e0f5874280f32ef43158bb2809701e4a2d804b1e3a000c045404ba91a01e40e0901f28b6000c002804b2806022c03580a705ae077a025c00301a6000ca01808b00d6158406c8ba11b062c746bc8c77009607ac2df862b096a18da069cd151a0e344466d8b7919ea2bf42df862b282207ac8b685e0814f0ae4045806b038a036c74981f104fd012e001808b00d615845d08d790b7e18ac73488931136225483887fd014e34b42478729065e517c1718c77096e0d8c0258d86814f35e403584cf1b6613c46c340798f5601e485480d301c6001409992fa80f32c3c03c90a900064c8203cc52d21b500f62cc80a6805f17040f584992786288420882c5049a178c903401f94fe00ba005cd870ab235a2001c0050006007c01e800b09ea1f14073800309ea007c005803d01aa182c190801f000600f403c800a81ab1d0407c81a3177501e627a87c50bce017e24184688007007c01e805f01ce017c00f800b007a000c09790ab021e01e41908d41251a05447ec8dfb0146236408f87df116204f203cc5e7181a03543e18dfb00f1043e005805f003e00f4001810f06424a3409a87070dd504d60a8812f2156480446c88b1251a35043ef8135027a047a0a8c9f90ad22ae209ed28d1f4e1d446044135a15604bc3a882730d0210a413383451bea4f4c38481a31b95043e855812f0bce303406a87c300f21c1c0978fd911b2225403c81eb099a10a41338e3b087503564898569126d01e67ec88d90e3607ac26688d3101d017e808800a803f00f40058003003e13d43e285d90f3213d402f83af04e2044c01f80d508b1017e27a808525fa083c00e825f01de0f2a012c7c509323804451810e803f002c01283210006404402f801f13f208942af92531579017e38a879905a6107c1ab86eb071e075403382290109007e01e800b2146000c01283212022176400f805f025e480446c88b10f3201e452e8135023e04f475a82bf090e1a1c3b886e2827b3e9c0c341358faa297203cc12f0e2a428c2ec801f2402236445888950ebe126403c81e92622083c7448e3b0fba047c23e861e80f3021423e811f297e10448ef8bd504a209345a686970c9e2d4202fc12f004a0c8490088d9116200f40018b6d1292289c2b58b69026a11f403c8b54804b002c38a87990006017c20f835725661bac6db81a30d020094042405f80be00f40058003025e04f40a884cb24a60bf20a8c7c51b6e143c1a28143127223a42bb893a827b04bc7ec88d9112a1c6c8519011027a1eb40f582431c761bfc384870d225e41fc11182330b9613ec7a3413d9fb2236445884990486253448a856b129e11f403cc11f0b82093433494be80bf002c851800b007a000c09785d91292258c808801f125e06d42af88d9139a1264121400b800a002a02bd3611345002ea52805f007a000c3a280570e92141c13a800b064202340f5812f00f2268c25784b1223e2274405855b0b462704608833280f31d142b085a90b3a158c0b0888d030242c434b937f0619015e02f803d011a017c03c80cf182201e402f8003045a02bc09e871b025e176402b873f02fa097c0f48b0b238e234c0bd4057911a2e7c0a88057023d05f6097864f173e015c08f842904cd04f6097807900be08b438d8fd911ae21fc8388611027905ee7d6811e827b15841168b6b0ae6309c1a292e50f9e160c8eb9131190d01e602f803d000604bc1908079067636ac7ec88d9112a133488f84b5134215644d1407980be00f46088321000601e404fc9370ac224f203cc321025e07ac03c89a313b23f6446c88950f7101e6001812f0ac2158c4d7898b0e363f6446988d91352225413984290bc238ec1a285bd134e05ec39f822305aa0c4202fd4a500f2017c01e934b0642027c71b8bce813f15642b2892080f301e402f803d013e4eec46493b6813f00f4190809f1382157437684f50157044c1d781e101d2232c37f825e813f1d142ac898f1192208a03cc05f007a000c03c809f1c1e2afa04fc3211276156449e4079a7aa00f402f809f027a05f438a8079098e125c93281890ab202ac0c68b9e8157000c09780570156047c0c18b9a8313125c93284c70e2a06245c9818d8f2e0afc97291151d610626001812f00ae02ac0c44079807a017c04f813d02fa04bc7ec88d710fe1c6c38a800320ba2bac474834525ca01e45cf8b7f00ae1a6c3e7811f173649940c14079825e23a41a28fd911ae21fc838871b0e2a000c2ac8b7d17261f3c02b807924ca))) (q (ReplayFast.packedGroup 6 0x48cc05e802880a3002c19080150caa15942b0856300a2042c02f8cd514c6336438d812f0d3642c40c0410b82a2267c4c6891f01af0f04528814880a3158c2b0800b0e36005432a812f09fa15cc3a688e915d6236446b8345116241c443f87cf00a2035c02f93e30312325a06bc18b139203ec0b0405189fa04bc2b98aeb0d26158c2ac865527621a6c028805f2296061c8df405193ca271407d8994802b000c00a888d057e516ca45802f805e164a00ac00b025e516c00180150382049406b8223021e319413784e7271e014206bc003025e035c5d48461174a1a6c9fd859f15d5035e1908561134a2324017c56302610056005812f0006005480f802f0ac2035c68090a90aca2a8206bc56501ae13f42b98aeb03e642a41eb402f800600bc2ac8cc5152e2b7c6aa402f80060e242ac85650ac2158c06b802f19f242a454c40d7948a42a4669402f825e000c27e85730e9a23a457588d7068a1a6c43f87cf1aa211cc6604015801604bca2d8003024a1e7c38d874d11ae41c400a8ba9170250442b98879174a158c349873f0c964ac45af82550a7e047a00ac0030642277c4da94110ac2276c01789a4801752948b5945b0016361c58e8ba1000635c46c180150e82094c09a8d790c6635fc06b92cf18ed035e2e18723058a0f3474188b30ff6054c42188f12a1a12349f28dbb24610056005945b163a360c6c380031ae20bcc00a811700be0c9c67a881d0fea035c6bf86970ab6352404594030ad2071460886490cde06e463b8f650d6609347e94053879a4f24125834e802b361c69687251b062e8458e80151afe1bac63b82c500a6073c6bc40538d2e170c1e68e8311661fec0a9884311e212349188dbb00a5005643283b50029002e8b5800a807b158c661400ba94a002ca2d803d00062eac1298bb3026a2f045de8723023e1a54562890b121a0bcc375832525e22d4c41993c90ff622c447888c31cde15d41a587c7055605aa005c03d28b6002c12994a528b600f4005810b0ac25434688410b826a1bac2b0950d1a1a317468a8afd0216341a0b5c47b0d9904d64328c4922ee0e9c8ca410b8b861c8c34d82c5079a3a0c45987fb02a620ac4788135273e1dca01ed4a5007902f60858311232a20bc05e8304827b4eb40a4403d8376516c01e813d0e7e1b1498682232192465209ec05f00ca195406b813d1c8e458c13181f5048104f630e85610086344457e8cdb1a0e3174686887921fe0f3206bc05f10ca0ec4a01405f8a56108415990f1261a1fe42e281f519f900f601e81630a6e005437587c10c3a1acc2b09403040619bc7b29016802b1c4c3ae88651892171c33f83b9074e07d4152805f002a1cfc111882480bf14dc0b192b302ea05ac2cc805e807b19541da8865039e187435985590aca158c01e813d03b6074465180d714f5076e05580d7154907460e880d7220507462b28ab307b252fc2b98e50807b2a249b38dbf0079073e39f8aa9043506eea2d800b800615942b18a9f198615849ae800b19fd06d634f811e833349cc1908264824b04945d641918d1606362e38df483172d94190899880bf292c079805e82fb3f6446c88b1107a05f20c4c693030f048406e4181825e3f6472d818080af033c1908056830727441908b9a830304bc34d923f0d960d14153947882fb4ec434b856d09bd051638f871d1a4d04d62b1855900d64d5c6578de507764eb434580c30bea41e40f485a318d904ce21e8b110a66529a098c4c1198504964f183211b2104862e3830a81f70ce48d08473094e4652074c20f161648ba06dc1531e41034e68685611afd02c69ac8adf264102662cc85788123062c57985691409020e0418eed024a3e02041c12102623b7203dc695089101de2b48a2480eb080c68a8d11082a343202fce8506a63de2023c73f000a097c1d780db25f602c40e7402f8c964c3439f825f0446001406d906d0046083c0588241097e0fe4261400b827a035a001c0470016516c001802f0f32017c8b3819680bf000c017805f012100bea2d802e809707ac224402f811602fc04594a500d6184401740439b0e158468a402f811601ac6089403000a00bc021888d01a5010e2b08ba11afe31dc6c38b1d1a5a0b1442a8800805f0d741118dcf226249240d185508017011c005804b00063adc88d807704761e6475b845900ed002ea52945b0952011c001807b086e00bc9ac800b02f2223446483af050a3484041859910aa1acc30e8773208223b447888130f5e010c03f82b916c63d7c817837b013201d2021c3af20821bac07482a7008503a6365862b0bba364c593900f190900be023807b000a000c446813d0106187406b9323005e0ae40748173256503a634783d90b82126451093c3058a104433188b30bc607a41458247222651941e3402f87b21bac01783d281af0ebc09a821f06ba0c3a03dc003264202fc001817d2641011ea528003008e01eca2d80912022017c0cb40918f32459c5d7407ba8b601aca01808b00ba11cc37f825f1b3501761d9807b1f59011e02e80470097149486d4047a022012c00280030122148c089804704e10246808800500ee148c2c483de80bb000c025945b00ba024438a8741092e035c288813281af1d7416a821f03b6108c58040ab9af2158c664405d80ba02469ac847d264101760c080ab09a2024402e86ff04be) (q (ReplayFast.packedGroup 6 0x6be5cf862b1731066603c8baa832f3a045e34013987a004c614418b8e7249320c3c7130eb6060e3c682fe8303013c31f85c5029216020bac69b0e4e41c43f591ed05f20e120b5c5c103d60b9c8b887a9104d058e34f86f282c30d241e34151814a0d247b641478b8a18fc2e78028828b27dc1a48986826b433c48b41278006074a092c0030099046e1ed840881f701cc7b24095849a403c408944080cf03ec6208095182a039c0338c210b0e10c2033c0fb188200145a28095182a039c0568bd3058a30e456a824d0b821e343ad81070ac22fdc24c81bf00ce178c153883f0b620dda07dc11b17ee03ec61e86870f2e420c2ad8561182a0cb461040fb81f6039c092411b8236049604a8c148237039c3e58c3d01f72b5405680c181822f4a073c1251472039c2c4925a81cf308423e811a818330e40608be5024e30ac7d381071166158c2ae8835184203ec60a40c181823084073811b8ac22fda073c0c1184230e408d88c91856301c7d390ff17f503060738bf70182049451c40e798721a5c13585670ad2156c5f28a39182a00145a280e724b504c673588bc824f158c610856719522fda092c095182a15a42b28bf724a6308208dc3b10d16046c9d6937c823728e465485651841044603f861b0932082c0fb9030820f07ac0028b4481f746147318bf7073246a2073c65f15aa161c62080e711da22c441e875f01f62fdc2b38be502222f4c0568106822322c41269441020f30ac082c79901a903ee32f849901f62f4ca62824d02a6199c208855481f71264060816f0d4e3722073c56d0b0a3a743b940958ab2025461040d58e260bfa04ac55b0abe2fdc0608a3880cf019c24c80948183120c2918ee8817f148c08940bd89064c02033c715058a06dc0338c2b187207ac2e0900f0bc62052058c34503a9026e4a3824d130d0266001863a80d30ae40ff8e9280af100c7554053a9aa251a00ec01d002e083a001c005000500f61da93ae805f3114a4f809880171d7c795400380d2002c01e8003005707fc02340038056070401e80030e8a014c01780030e8a014c01588c90ac2026a01ec00b005600f43468741026a1954152912b016100f6001805728b600f46b84057801600ac02b80031ae223249e2405786ba1722015c02b22ca002a023c66f005100ae005802b008e019432a814680831c8c2d2402b808e002c7cb8041000632cc023800b005602f40208047001609f40328003294a0ae405f8085048a364431480571b1d02fe0f881fd0f65015e02b8d70817b14d40234041808e002c7cb800b008e06bc02380030081011e023806980d2002a058c665055e09a2023c047017e002a02bd27b198634cc6c484790ae614f2029cb99139e0c846b840478016011c02981ff009e1954144405380064c7a023c00b0006011c3528d4a808f002c34794a500061a94a2d83af024a011c93d8127025e323c3cf90850c02235c838805308fa015c8128d6a80af50440878d6c80a741740cc92311ad50096293917920da0eb425e400b8016009402987ab039641dc0ad853100ca046a012c00b0f32459c02980570866002c0298057016232a40018025243902c602980e70016015c6548003159d023649f800080af002c808808d00ae002c80880b1011b000c02990ef00a6023400580258a460092058c65500a10236029800b0f32459c046409ba1da2dc2046c79901ce017e241927080af195428b87410221014e00580570a3240440298517195203540cb405780161e6402986a3195219548b38baf00a3192402840538016000ca2d805320222a7a029c5690abe15ac67f8d5324a6330a019c033128d014624186dd0d160ec48a14033933603cc52580870b4224b200ac0b10115002e8b58051006604d43a0800b017a19543898015025e516c96781c1294a060ca8686b301ba138404680571d96127c7c4901d00a6141c13a8333064252b2029c71d0e9a2bac46c88d70ada22c4838920b18160a943458c94806700540058051017a0514097945b05e6529404d805f01820374082874d161a13dc72681bd01f6230c46288c1116220e4838919b176216cc9e4805300661b42082c05f017a529406080dd028a237c46b87af01f634ac6bb8cf3173e35f499b848f0b8601cca2f82d081f704bc36582a72915030632a867f10ca0a941fd83b1020e485c06092aa813752940a2812f09c2060c88b809b09ea058c08282b3076a097c10288ca81371a6c3a688df11ae1ebc838923f24621b2c1a2856d20ba0a9c0ea82a52416510c04683b51be1014600a800b00062e6419089cf03820054001800b17320c844e78d6f294a000c80f8d6b1ae601040c090a90a81010698f804107cd0056a52801480832b7c6a54015a2d60054005812f00a21d0432a80bd026a0704967950d013615942b0822d0642010204dc71b01f6026c283874d15d6237c3d78557226903ee38d83210ac225f40f98937135626a44d3824d21622f42028c0150caa014407d85651a0a08b4085813d144d03ee0058015017a206c0288655025e0c842b285610082017c6898dab2536342407d868b07623064586810f8e9a237c3d78386808301044978c93135d01460058015017a195409780510ab215942b085630216219404d939716fa285c5b580d716b1042e1d883b5015d02f6389873f261a192455482230b8a) (ReplayFast.packedGroup 6 0x7ac76391bf00c243a465e406b808207ac135803d00e601ac64a809100df3a2412686db11260a9c41d85b103a901ae01e804104d601cc0f5806b000601b42e08e89113a202c037807b06363b1c5f8407b8ed23b1c62b89a70db60a9c0ee406f8ac2483c17384b5019212b41978ec713a2306c290872d1a4d01b6036856120e501b67638d0280d701040f58687007a09ac039876900d6339c03090e9183101ae02081eb1c76224c41d806b05a20b1412686db06620a9c058406b807a1da402081eb1c762254461889d1016224c3f685bf0d2a0f3436582a703ba000c02582c325c60c6c17384ad12f9012e5e2856117950126020826b007a485c00280cf00961a04343868b00da4e344c482cb194207ac024806b1d8e05dc315807a80970014067804b009201aa025c005019e485c01e804104d605043c98e1d1d8e4e3403989890b161d6c76183650c52194c06e804b1941012618e8003198d01060018041011600f4037814d0852012437b9214809310a40c1807f1f5a05443af868f293a06ac047825b013a01241d1816c813b01fc749809d034e11320d5c70b0dfa175433688c7051d060e214830b0e1252f46e5406f807a0104045806900de01ac0e98ca0829b0104045803d029a059e79986f70785053601e8041011601a4037814d152e074c021414d811601bc0a681d30efa1c9c06981ab02e20d240c1862902ce054c8ce881711ea1dd47168693288a0faa0dec5611b0506ae01e816f02cd060e01e80410116060c03781d30efa46740a981668307170441f8841106a1fec5338e8882cf00f4020808b037e3eaa0a6c03d0082022c034814d162d058e16e8c54829b01bc01e8041011601a4a058121800a17ba045c06f008200f419d81670276022c3af80031592074c3908af5030e493c14684a10692027c04485fd075211d418e83ab03f23d5a04fc1210d260442037c06f000a3d5c3c9914725ee2b2418d809e80df010479585ff0b910106037818321d232f490b875f030605348da83a1192a1e4c34e8cb30b823b1c2e482b9237e0d143158163008207a4a1f4183a806000c5eb8005254505c662e856118ed05b66cd929d0045059e57e8561163905460b684a71b9504ee383807281f3000c5eb409181220b3c62340918ac2310a045cad90ac22b7201ed2ab23661d7c00180f91a960134045803d06de3cac0488e1d0d0e4cdc3c980051d8e07643308a6a82231c9c1a4877511da20f4a4182ad233903e6955868b01f2022c8d9875f1c3903e600187be807b46cc3af92ab007a352c3898182807b000c00281d9007a4cdc8d9875f2556013404587110f0e1cbc626876d1ce61a3c2e0809103d63b1c9618a6b0a1a22cc1e68a3c81b716540b840ab867246541df403da3661d7c3c4803d0fe2352a01ed2ab2366000c3af804d240a022a00ac0f9002a2a940ed803d000a2ecc0018c3306363aec4f44015807a365400a8c8502a2044405586b302ce06fc6db8d791f563324245847901b5044601e8015190a05443c6816728ba0d04380825d1ee9036e0a88015190a00f40b3834104ba000c8358db71af20cfc3868c331b2e1874800903306023eec0d58dad20c215c46ad40ab8d0630dc12e870b0ce900f600a8359190900560a880150d1a1c4c01e81c1154900f60a88015007a08245d9403d82a2000c619803d1b2e1e3418d861713d100f600a81510d1a036c683803d1bd202aa01ec64d007902ae06d8d07000630cc1a4876f02a2005434687130c661acc09d9087015635e40888a0681b7054400a868d0e26156c6ad84db06a900560de80151ab605442ac8f971af100560a880db1a0e005424c827708e602aa06dc1cf02a2005434180db1b2e1e342c58e3081b7071416f8015000630cc3938349039a205c06d919d0186531c0a98de0839b23d43ba87770ace1a4c2b68e791991036e00a800318660b1c06d8150838b15a455240db9016205c17381c5290500566c48d9303be341c07c80051766170406d8411039a365c3c680031866054418d89e90c2e3e5c00a41cd9b2a364c0018c33058e054439383491c5a23b42b4855b0ac2159c4678aa51ab635e4664848d06d2153a06dc0db1b2a03e60e681ce81b7077c6838d8906aa1afc6c980030ab6356c06d81e5091e34e452685850a2e03e40d187d903a1036e3cc8d93107e22cc12886930c3a00142c38bb3057a036c3bf41e58b8230cc16388430e4e10644758d9683bf36240ef81e503ce356c0a8875b0f1a1dac2ae8cc883cf05446c481df03ca1d6c3c6876b060e02aa0f2cd930b82000c61982c71b2e187439383490eea23b441e88b1119e0944246841103ca356c2aa81532339079624984171a72232466441df83be2ba46bc41df82a20e7c50341cd800630cc18d83dd13d105460a88aa5039a076e2b28d78837b00145d98003037a30ca0e6c1cd000630cc0028bb30636056c4f441cd82a207320e8c215085d05460e78151000630cc83b81bc82a3054405541cf800a2eca0a8cd790ab215846ad8d0708fa05440758df882a335e42ac8d5b0ac2341c3e58b27000630cc6c98073190a073c6c481871b2e18743938150839f2c9c1268bb3058612642e086ef0bc620fc459877b066d071612381e90572225a0e0c5650abe35e426d8d5a837b0c6c4f441bb80060c6c5fb41b98006303a0dbc4bb26b5)))) (q (q (ReplayFast.packedGroup 6 0x600085170f32004c0e1858d0b6a0dd41f484ea8027145c3cc81c31cca0472000c0050002013c423831b019a033c06980cd0026148c241803b04e1004e423804f00020c6c0669335019d00060278013019a211c0678003168a0314063935f00061e6406680d11706030461e82bf0cf61e545f2808700e200040f7864117ca157460a40c180063104001856b0abe2f9460a80e701460302068c799000615ac2af8be50da63052063c003009e211c06680d9019d013e00980cd108e033c001804d06420c7c0688005167a03cc063804f028e192455a8b3325821682068c005063e0c840668003009a32a459e4013819a000c0688005002601341908b3d01ba32a459a40dd819a211c2b480ce802703440668847019e000c00980d98ad22fda009c0cd108e033c002800301a200542918ca90706383461580130c5604dc03182710ad62f92068c847063e0c6c06680cf000a0344069c56916f10346002831f0636211c06680cf0006148c65483831c1a023c09b806304e24cd2067c0cf06360c7c0028a24819f000c51c8321000a283a063c0c7018a2cd2066cdb71efa06b40d291c509061c3a064c6ff065902563588737012902c63899124815f0ed41fa40a58f323112040c41307761a2c29380e3087a3a440409392813f00fc059818f01dd0276446895e812b171433f84530c4e39ac46e4091800610fa010ce0b046a1a146f794270722046a00dc0210036083a047d4e30331022e0028b6f0116000c5f6831b25ee268a045ccf500062fb418e800516dd01ee3c691a680d70934163816080c30184a6c89e080c318b4068405d8c1e18543eb404b81e603bc05b84bc809344840ae839a808705940e4807f0d1e056c05e82191b3101062148681069204443498e790cee15b412390d72312520a01ec03d234100460018011000a02bc06680428023000c008403d885204c2008c03d0c92012401e804b00221a4c02181d300820172025c04303a60104025806100bb2c5c02e8a9680c3192401e404b8086012c3cb81d3008200f43248a9708361a5c035404b8086074c020803d00921d7c06a8b17152e0174349801100d61a5c321841a80834d7c01ec0490ebe0184927868b030e0634030866f000600f4024804104d604ec030807b00964a8412680430112061c3af924f0d66062407d8655203901ee0248043000a061c3af924f063a00f4020826b027647441168ec10692027c1638075823e01b6126806c80c3010c00181d302422c5a02ec03d00920104135813b02c60d24021919b022223b4035883d0149010e02e8043000a036202ec04300ba516c03080490ebe48140a08043000a047c8e894e7058e01d40308041049a0cc442087fb00864f2476391d680eb1e4c0308043068a0d241ba8373045a1cbc21c40618086012401e804104d6017409d80051d81017600280ae808701243af803d008209ac02e8713008601843c98e1d05fe19fc039809080c30104135803d280604ec0b8404380921d7c02e924f00c201d4a01804307d6022c069809f00f5022e020824d00c2017403a8043058a02540364075858a01243af924f0e2601043c98e1d05fe19fc8da8cbd192a0934036834901f10186162805d030e500c020818700921c4c3c6949d0cfe3254126872f0ebe493c8da8b2508ca46fc1a2831280bb012401e804104d60174659940b0276058c1628061007a0124020826b196604ec0b1814100d609343af920508362a5c036834900062c5a036c69706620f1c40b86e911ea38b2030c03d009201041358cb30276058c0a0806b049a1cbc03085b108c901ae6b6856119f5018601e8041009232cc3af826b0276058c902841b294a2c5ca15814110821fec7aa856119f609349e48ec719f10176024875f007a010413580611c3a500c09d806d00ba01d43c6806b293901d60b8804101a609340218075116e205ca41808e80eb010c0698171008209ac7d381bd00e901ae01e80490ebe018470e804104d6500c09d817100ba034c036876700de01ac1a2808b008602561a4808f80061df2045c6f108c90176030805c80f7000c073405d807a01243af8e1d28060544045807b00ba0c2a045c151011e0176384870b0dea1bf402e84a280f71a4c01e80490ebe3874a018429008209ac09d817120fe09840f19215089a1bfc2ca81ad0622010c088806680db00f4024875f00c23874020826b280604ec0b882c503d61e5c841806d0c5201bc23980d280df0b140f58e89049a1b6c44982a7107652ec1b9406d809200f43af8e1d28061e5c841804104d604ec0b8806d068a11cc06985c1049a37741e3406d809200f43af8e1d28061e5c84180ff00921d7c70e87971bb200f4024804104d6500c09d817101a61a4ca1d809480c3012401e804104d601840379103008207ac024826b007a04ec340868701160b1403685c1049a01ec1a288b5078e20fc96187310e5e037203dc6870d024d1c03d406d99ce18ac036408b85a218ac7638c570ac231ca03dc04103d6170404a900f0d2620543f392c30e620372037c0610ed20104024803d04d6500c09d86810d0e05c4069806b068a4262035c5c1049a0b140f588b5078e20fc420882b106a0a042d18e63201e12d43618d1080c301040f5804904d600f4030940302761a040b8806f01a501863b4806b028219f48da81410082) (q (ReplayFast.packedGroup 6 0x18ac8f6817511da230441e86cb04da520a01cc003006a00dc0028b53168a1e5c01c803d090e070c787403d978200ee5d0855900822e5201cc0050026196c08b80d2806f000c0028b45006a2f045a98349058e003c08b811f26e617041e386930d2e1a7c5de80150f2e0afc32280c10dbe1a1c068400f8cb2001499180050572003c5a983590539003e08b8039006e00ec8b2800f0013192c004400f800a045c314810d022e003a01dc00500722eac01d916500f100ee0028117002a00dc0018b45006a2f041a48ba122ca2ef4086815508f2004a01bd165000a00e45d5811f0b82000c5a2803517820d245d08727177a38b434b88ed11621414331848d0822156490a8b94806b08c40029323000a045c06780350a463b442af8b94806b01dc01d403181a22e82016c24d058e1cac2e18695079a4c6c1e3400d800a013418f831b018e0054006935f178100360068005009a0c7c18d80c7002a030400b876f0e4e00b45c3803101fa13fc2b98b53113e0b1c1a488ef2936355c41888370076124c18184d90ac62e5410883c5002611f414d403186360c7c065923902de0f440ca8561007612648db8097035a0aec1b88e7106810036002804d063e0c6c0638015018206c4006802d170e03f439684ff26be2f042b985ad111e20dc85d84d5172a123c02c803a805b005c026831f018e00547bb8010801f0304002804d063e0342006c005009a0c7c18d8bbd0182005c23c8013001a2324008400d802e0044060804d06360c7c0028b8709fe03f45de84790026002436384751756031c00a83af001e17740068f8f081e08d47ce400f800a06849af8faf0ae62f02006c005009a0c7c060831b177a11e40098009075e2e1c07e86c10d8e11d40638015001a0cd420483d5005a003c6f89238801f1c5425c800e805b000c1208f9304423952007c05d1f42067c1148eb8801b0ebc38a84ff0362001402a806307da4c9c26180c302721f94838887917821cdc21c8f331ac603a47c64009800a013418f831b018e005406080d3002600f4254871501763ddc5c3819d01fa13fc7df8e15075e3ec402d8fb900120fb47da800d06fa21743db839d006200dc01a8f451f223d9c0248451045621640cb400981fa3ee47d88e151f7e1cb438a84a91dce1024096800f005a0f147b387b509721edc1ce84950702135c44088cf05820bd40048f9880b70ffc1f28ee71f6a00b41be8ecd10a61f4c3f787bd00b502ee002804d063e034c01e831b1756031c00a8f77009a0c6c18f8005170e03f400980c100060ebc06b82a302523e2c1ff81b31f7202ec06740d79bc6507426140bb809a0c6c18f8005177a030423b847b08ea004c1d78b8701fa12a4063890d1216000c8918b8301760a8c0948fb107da3ed4006837d10ba45543db9157073a0aa40f68f9f046a3e4205dcde3283a02ea069c5630181031e026831b063e001404780c7178103462b18012818f031c09540cb863e0c6c99140c7800a013418d831f002e06fc9914039800600e2047c5f9009a0c6c18f8005177a1a6c06391ed11de23c441c87af011e03440658baa81a31a6c3959145070a07a42d386ca81970014026831f06362ef447887af01820adc00988ed1162005c001950f0d4a032c2de8b83023e520406892f0811f013418d831f000a2ef42fc869b018e47b447688b10006023c065811f2792091c3328b8325e20014026831f0bf20c6c0478bbd0d36031c8f688ed1162032c08f93c9048e1994060801701a301cc2b280ce8197013418d80170216213a063c76f009a0c7c002831b068a0bec17c834916a6031c04780cb03460d0419f870b05b60b64a55810104c5032e026831f000a032c7cd86b30b8e4684427950f03ea1864009856b019d032e00180ca818f013417c83450006031c74080cba0d64b6419e40c783460d0419f906b0e1640343598bc90cd637ca060c04d002e0304062831b063e00145d040c58006275c221800512ad013600b8003009a013c03a80c1184101d6001832100e9030600b8759015714a40084075800a2cea038c00500cf000c02fc1d3181d013e02680170ac615940088559009e017c2b2856300ce369464984550025019e0018a29019e48dc0a4405f802e004402685630aca156402780510a521d62028c0110ab215942b18003019e2f9460a8c2b00ce1a3c03f8ae123ba0ebc0eb404f809a000c3a28321019e074c33880031b4a2ce406b8b32809b000c026897903a625c400b896f007a0ed42b1856512ce04f448b404d807a14a4001879b12f600f4026896b002e25bc42d86a10f0625dc37f8973097a50441cc88ed112a39a422a8970809b144c399403d8022005e00b8001019a00f4423892c807b211c00080170ad6266c01e879900bd00f600b800101d9005e00280cd0006013400081b9002e0c7401e808512ce07fc96090931952245c07980cb12d100f600b80010006033418e8917009a06e43a28dcd0d4a013c8b7803d0abe25b201ec7130d16107c4b2893312ee00f44ba808902fa13d43ec8050809f000c066804d03721a9403a4017819a000c02681b90e26000448a804f0d1602ac352932b083e01c400b876280eb23ac0284017802e366c06d40718006252c4a682c7126222344af874522de0d242af8955007a01d2027c001019a183201dc1bb16f1004e001933316cd) (ReplayFast.packedGroup 6 0xdc02d8008806f042c01b405b80b61ac439b807b0129016e001805b002229a498b405b957e01cc02d405d821618e202dc04103a62e6459d8089023e0c7c4ab93f5173e00b45cd81810021015e02b8059824e2e6202bc041157e00449a58499262e2e8c044811f049a042ca5394bf09ea10447ec88d9116236e49568b9f0c722e6a004c011023e042c1fa8ba30e3601cc98b934b0d16388400484f5173e043c5348b9a80ab0e642948e20809f02640004041800a2d2c0278c7725ee0102027c003179600142a240499cd22254461889320e21a6c8f6812324620d3436540419306000c18d8bca8063070c2c3878b006200ce1b0877e8063229402093dd1e2600c42c38e850f161b54796836123fe00141f791cf0dfe0ba470480871c86068ca1983f107fe21940798ed70066074c84b808c8083161c1b080c9231900c63c58031047a1bc430940318b0e1e2c018819b085a11a2018c5870f1638242a986f7094a41ec11e842e805f1954649401980322b52009c5230a5614a400982950a56004c29480310a2226f429189d700821a2466789f70ae61e5c32b802f0e0a015c1ff82a0808314ac00985290062148c4eb855913961f2c88140318a4614ac294801313ae00f401d80130a5614a41d7803113c24eb4345937c806314ac29485110a4600ec02083af000a013c00989d7137a009c4eb80310b2a27bc2e089f313ee08e43928bfb1ff623b420888b11d0e4e8c04d84148083004c294852b009227bc29189d700aa01044e540558a4614ac29480130ab2275a024c5230a5614a400989d70092104466580268093004c295852913e6197c027803b0a46275c28889bd009227dc11c872517f615647b48ffb11da272c00a85c1116246dc4f08db928ce026a024c03b0a5614a4009852313ae016402a8559139646dc8ba81530091016629585230a52004c01e89d680ab14a4009852b13e63e9400a87370c92278474d8250809f00ec009852b0a5214444de852313ae15b42b789cb0932321a024c005001e261c45b881717ce059c04d4041893236d401ec563133500ee009852b0a52148c14a402185ce000c1618978802714ac0098021000617ca010c7970a2214ac038864d182649fc1da802107fe024201ac005063a003a011c0090869004e29185290a56031429580131c4e01c2009c5110a56004c0028023136e158c4c6864900cd008e29585110026001400789b9011213d438e92430d2a49b446c88df082222543d78e7b056e11d44c6803b075e05744da893903d63a22009c0890a5613d438f874d11b2237c46b88b10f5e008c2b18035000a003c2ac86c90d9611dc23d859f007a322c00988f7132a4f247d28467052610740af8156802714ac2948013000a000c033818722dd00f6295831d000625d201ac52b0026008c01a84f50ac6022438f874d11b215640028693007a1a544ca90e7030e017a01ec005001e02244cb89c7007a126487381870486303a01ec715132e3ccc4a1403593e21a544f540238a5601c4295863d000a003c18e804e802714ac27a871b0ac6004c3a688d720e2008c01a803b17f650444cb864913c900ee1da85110a5613d44c689b90d16192408789b6806b389c011c12709ea1c6c009874d11ae41c42b185110a56264c4da8bfb13ba11f493940138a5604bc31880af0ce1003e011800f12b10036009802312b2003404e400f8026061c007401380262564011c00f004643a44b040138caa005c05a400f801e00d44af803b12c2008c4ac800d002500ee9d3800f92a2064c01a895f086e003c008864709061e44297895b0ada00ec4ac8651108d00ee01a895f12c648c447688950bb639a41e283990cba1012007c9610046003c4ac4035806a00ec28d8010807700d44b0802312b200e61278010806b258c01d803512c2008c4ac824f0c9a49fc1da8fc72776213c4ad83f5007100d622a8529006a256201dc78512c2008c4ac803b2a1a254201dc78512c2008c4ac824f29d100e60da8aea806f18f442740358046442c4b040319f5a12646f8809f1b95008e2ec8066802732a405a400f929e0036006864912b61c74007874d11be1ebc1d8868b10ca0e1c08f400f80262324007850680274eec654860a801f195400b400d8c5e18c44ad864912b100263cb875f0d0e36f400680230012109414387550025002624280090d0e0034011800f08b5008e0b984b2801f05bc0078bcc8033041c61540138c4a003e37c8342801b1a1c0068429001e1d7c2a5876d0e2e0a1a007c009001a10a43438425001e098c00c81ad2751003e3af9080801b1a1c31286f71bd9002600486870ebe368c37c8f508013024c0068287042e0022006c68725a2153a004c1730ebe024c14382cd0e2e10949478687068615448ba82590dfe1c2401180e1040e01f417882911c7a1b5ca1b4001822e001401a8bc100022eac32a80c101a2195408b8649111a023c00a4001800a00240188005001200040079323174204ec91c400981460006006800500024b945de4001800600145a2803517822d4c0078117170600f400a8009002600042b18ba08003045c3258000801300dc0018005168a00d45e08b530076045c35f80010c520022006c0390012176408b862903520032004c00516a6000c08b800f170600d45e08b45177a00f400a85d9001100f61a4869b228a))) (q (q (ReplayFast.packedGroup 6 0x1bc02d8f77294a013c00989bd12f2030c396816a8043001c14a4017889600560088007802a266c02f80070286005460b4007800e00563cc859b00ba27bc002800f002a010c4a3801713c202b403b4017802e1e6438980d50d16527438189cb1b8e03c200ac799125a005402a876100421dac076402180ba27bc00a80550ec204144f08023000a003c2cd894700a600da00ac92d002e01744f78005001e0cac32c8947013603d4016803113ee0084416882705021fec41d8481298a00540c2875323722782010c02d006227dc0118659128e03d424c8005001e01744f7802100a6000c127811912f208e4035402d80c224b2011c00500c5005e0118017018600b4020807f27950106002802d00c6005a016c01700461e6402e8005001e015c449883b005a01645ef8f7d068a24b4525946322360562016c99b00be266c00b80c303924414024401783d20014007801700ae22744058020802f005c02a876100461e64002876b135a2b1c3cc81c90082391200bc005001e07a402e89ef005a27842e086370c52005a02bc02d13c201744f781e91cc60e644cd9185135a004c7108c16804701744f7802d13c217040f48005001e251c02b89f30046016404d82c500ea00848b88637105a18a414087fb1b9a46e45ea8441133501d60118059128e00b44f0859b00ba27bc002800f00ea01e4496402380ae27cc002800f128e00b402e89ef13c2008c03a892d14964d0c0e34023800a003c02b89f3005a4b9c4bc82c300360174011894713c207a44f7802122e220b41cc87f310ce266c8c28ae91359015e002800f128e00b402e89ef13c207a42cd86bf00f600de010882d0fe600dc02b407b800a00b44a389e10f32166c02e89ef001e01d44968a4b0e2a01e402a841f08b21a4203cc037014d01d606187990b364f2c03a807780b200dc0374075815a5262016c05d13de093c4f9859b03fe251c03a8059000603044bc86290c7e00b400a40758e26166c20f85e9018101862af89ca80bb0184496805d133615a42af817b1359018e061804f1495018602e899b0d021d740308715210e275c2ac817a80c31a044d680110ab61e644e590830659017602e805f8ad624b202ec05d0d0610dc8818c1680bb1d742b1856713ae02944d64051800625e2027c013022501262ae89ca80831dac079807f1cad0066002800180320c6c18f80010082442c2cd80aa8083006418d831f0002146c00540198032045c32e804c8033045c026865500820c8400c8051009d006608b8041064201340018049019e1f140e48db71d4e3df420181a9046e0064041404980060104190856917ee148c2af856b182a388c5f24041822e013432e8117009a000432a8066803f13d400f87c5024a010400f84f500ba017c0308a7514f215740248a4280c3017c2b5855f193a012468c405f843a2fe202ec041003e13d428084f900ba15ac2af805f1c3e056c646405f8abe017c024815b1385017e6548a3280bb01745408ca914c901762ae805d0142056c527405d80ba32a4567405d8092056c492404981020014022404189ea010428080491c02388471183b5024e017498980e51b81017618e8003235d012600f80310092040c26940498082140400f81250092329c2f3404989f20124280801f09ea120c02e8dfd134e1924872405d803e120c27a869f0b86056c6e890e50ada1b74208930a8093007c27a8bb71bfe42e2020c4f5008201240928a8e809313d4020801f009201743af84830d16192476783230162457a02ec005251a0c740018ffc8093007c27a804107620e9c024805d232a021202ec3b1010a17ac25386a701723a8400b4049810a17b43af8049016602dc3534049810a370c8c340419c42388c1da81250db1007e020801f008213d40088e211c460ed4093931e8083004427a805d0092380426480df0082002a024c01100ba0184024805e80c30044a1486b5024e4cf202fc7450189017627a87450a12158c2ac84fd00ba50a4711882280bb32743e4898c803f13d40a78d170a02007c00887450226000c062874701ca0c74005405b80c2279c4ed86310029016602d80590026004202dd10b00a9016628d8054808b0eec2098b11008a012a02bce89000a07ac0074055930e001400780030211012e02584c480532c440144023804610ba024c31f00e901060018442801700240059165173d002e020800b023e2e8400181d3173237a400440418016047c1d080088017000c004800b173201040158ba0808300240058b99057219940ff947a80172cec0e98ba100ae2dfc005804121d22e8a020c7110f261cb402d804116ba00241358907121215745c587a100aa01245cd404180121a3c799908d174601041a4817e801701640058b5c80b7176435f81af1d8e2e6a005c08b0012002c10640598ace022a02bc1d3219a2e8201bc629018100260048ba10156442a004c057001200dc55f8059262e022408f800316760c7c4ab812717321c4c5cd868b00b60f745cf405b8f1a00b4846804080b3049c5cc8e8f16ba4c6402bc00900062cec18f814b12ad00260048003024e2cec5cc831f0216255c9ce80108013049c5cc8059006e4c5c9a581910012015a02cc797024e2e6438986850c9a52744429354806f0164001805b174601745cf8abf167600dc08f805f008239841a4806c80bf) (ReplayFast.packedGroup 5 0x5400e81271462011c0fa820500ca006e01081cb0a62009400d40218f66004200ac021002a01c2010c7450caa005400b40138026000418e800d002b41dc010401380020c740068127143a004c5098c6b001e0042009c31d024e2874023820503ea000400680270112004c3d98127143a011c1028001001a01940158a15002a13d4281801b0396002200ac127143a000c0158015144e00e499c8c510ac61e640044027863a049c50e84371c4e4a32009c005023d003e9d38005004e004c00740278052009c038400f8d16009c00783af097a044c0258709216d009e0138003005a00a4093800f005e4cea013cb0f01ca00b4013800f269500a6007802d005100be2958132805b00bc0ad802c805f1da4347868108b100b605f80bd007e148c007800504e1003e954800f0002013a007c02f01d60ebc9ce8067001d00a69ac8027805a388a011d10b0a5214bc008401f8032001a00ec0010269006e99480f6802b0d84232801b002a093c39b80a907dd005639d801b002a00140c38bd9063a4eda00dc78d044e006c001801503a62b3c002815b00cd006e001801503a60f9a00ac595006a1e348fe878d06c22f7c00a878d06c200a437f8db5010a007c0188e850e72001478f801b07b61544002801d0036066c2458371046e08d4204951b000a0dc411b8235081a1024011803a803f0d8409f4015806200540a98036802b00f479d803300523a140e980891c621bfc37887190e721cdc00f874d11b222c441e854f28d210440139463068a005201ec0330f1a00f479986f123f900f674281d3005200c42d54033806600d60b4803c80671e3401e80350d2600ca01ec031006f00dc2a84035806a1abc7428f3b03a600a4018815308de022400f92ef0e9a2364458883d006e153c940850b05de10440204035806200dc2a88153006a00f2020c3371642198a01ece8503a600a40188f3b01121e340c5877f17fe007c1a2874d2502202417740358f1a0d8401a40378932004201ac3e30d6d00a601880290021005e00080168053001401a8013005100d6389878d0eb600b471085ed0ed900b600280138002004a013cc7f18f63e9463e4023822e06dc08a4021a152004200bc04d006a001a00ac78d0d6e16543bf400f8002001e00389d7007a0054007800713ae1f2c013400f80ba27bc01089e10b8227cc00b89f7002a001c4eb8005001e232400981e1137a12345fd800311de51444bc402180ba005c4f9800713ee27bc002800f004201a44a3807300b20b14036814500a1008602e8015000a004c0224017830e005c002800f002a1c5479989470f1a001c02e89ef13c200842bf8059058a)) (q (ReplayFast.packedGroup 2 0x44007800480030004003400980022eba002c0012641000e00f8001800a0004001831d001a00240098f9700150026001831d000200340098ca70011004e2b280128007000c00a801302f2049c9408003024e0054038801302b615ac5ee40158e8a195400b8065008e08140fa801302f2006a009c0030026) (ReplayFast.packedGroup 1 0x8c001800521520002002c001019a0042000c007000a00643d58000800f0024001815b000b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43995 : (runProg 6 (evenMask 217) (s43995,get4 s43995 0) p43995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h79 h84 h94 h96 h100
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s43995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7626,(R u1 Z4 1)⟩,⟨(R u84 Z904 84),Z4928,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1863 100),Z5476,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2632,Z6184,Z2632,Z2632⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3718,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1108,Z5030,Z1108,Z1108⟩,⟨(R Z2055 u36 36),Z5577,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2806 126),Z6480,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z515 u15 15),Z4193,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1358,Z5277,Z1358,Z1358⟩,⟨Z2252,Z5778,Z2252,Z2252⟩,⟨(R u121 Z2957 121),Z6817,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4818,Z657,Z657⟩,⟨(R u1 Z1669 1),Z5384,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2426 u15 15),Z5849,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3259,Z7188,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,Z7714,(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z4948,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1895,Z5492,Z1895,Z1895⟩,⟨Z2662,Z6252,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z341 7),Z3786,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5046,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z5719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2839,Z6592,Z2839,Z2839⟩⟩,⟨⟨(R u28 Z552 28),Z4743,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1410 28),Z5298,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2278,Z5794,Z2278,Z2278⟩,⟨(R u57 Z3022 57),Z6886,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4860,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1738 u36 36),Z5401,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u46 Z2458 46),Z5964,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3320,Z7247,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,Z7816,(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4971,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1931,Z5508,Z1931,Z1931⟩,⟨Z2697,Z6324,Z2697,Z2697⟩⟩,⟨⟨Z436,Z3826,Z436,Z436⟩,⟨Z1235,Z5203,Z1235,Z1235⟩,⟨Z2186,Z5740,Z2186,Z2186⟩,⟨Z2884,Z6684,Z2884,Z2884⟩⟩,⟨⟨Z583,Z4779,Z583,Z583⟩,⟨(R Z1497 u94 94),Z5323,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u46 Z2304 46),Z5817,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z3060 121),Z6912,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4876,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1758,Z5417,Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z6032,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3373,Z7289,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3647,Z7847,(R u84 Z181 84)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5011,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1981 7),Z5552,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z6404,Z2735,Z2735⟩⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,⟨(R u28 Z1290 28),Z5234,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2225,Z5762,Z2225,Z2225⟩,⟨Z2927,Z6752,Z2927,Z2927⟩⟩,⟨⟨(R Z623 u15 15),Z4797,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5368,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5833,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7036,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4892,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1847 100),Z5460,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6108,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3428,Z7486,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z7630,(R u1 Z12 1)⟩,⟨Z908,Z4934,Z908,Z908⟩,⟨(R u100 Z1867 100),Z5480,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2645,Z6204,Z2645,Z2645⟩⟩,⟨⟨(R Z298 u69 69),Z3735,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1123 u94 94),Z5034,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2073 100),Z5581,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2813 126),Z6500,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z523,Z4287,Z523,Z523⟩,⟨Z1384,Z5285,Z1384,Z1384⟩,⟨Z2261,Z5782,Z2261,Z2261⟩,⟨(R u121 Z2961 121),Z6857,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u46 Z670 46),Z4825,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1694 65),Z5389,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2431 79),Z5855,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u126 Z3292 126),Z7199,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,Z7728,(R u1 Z37 1)⟩,⟨(R u84 Z997 84),Z4955,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1905,Z5496,Z1905,Z1905⟩,⟨Z2666,Z6272,Z2666,Z2666⟩⟩,⟨⟨Z387,Z3795,Z387,Z387⟩,⟨Z1186,Z5051,Z1186,Z1186⟩,⟨Z2136,Z5727,Z2136,Z2136⟩,⟨Z2851,Z6628,Z2851,Z2851⟩⟩,⟨⟨(R u28 Z556 28),Z4747,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5307,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u100 Z2282 100),Z5798,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u57 Z3032 57),Z6890,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4864,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1743,Z5405,Z1743,Z1743⟩,⟨(R u46 Z2465 46),Z5980,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3325,Z7264,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3609,Z7828,(R u65 Z71 65)⟩,⟨Z1025,Z4976,Z1025,Z1025⟩,⟨Z1951,Z5537,Z1951,Z1951⟩,⟨(R u84 Z2701 84),Z6340,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z456,Z3830,Z456,Z456⟩,⟨(R u57 Z1254 57),Z5212,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2191,Z5745,Z2191,Z2191⟩,⟨(R (R Z2899 u54 54) u64 64),Z6708,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z594,Z4783,Z594,Z594⟩,⟨Z1566,Z5330,Z1566,Z1566⟩,⟨Z2332,Z5821,Z2332,Z2332⟩,⟨(R u28 Z3081 28),Z6955,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u96 Z800 96),Z4880,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1787 u36 36),Z5423,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2541 121),Z6048,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3380,Z7387,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3663,Z7852,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5015,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z5562,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6424,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z484,Z3880,Z484,Z484⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨Z2236,Z5766,Z2236,Z2236⟩,⟨(R u57 Z2939 57),Z6763,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u79 Z629 79),Z4803,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u96 Z1640 96),Z5372,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5837,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R u126 Z3201 126),Z7077,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z864,Z4896,Z864,Z864⟩,⟨(R u100 Z1851 100),Z5464,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2599,Z6124,Z2599,Z2599⟩,⟨Z3441,Z7518,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,Z7641,(R u1 Z16 1)⟩,⟨Z917,Z4938,Z917,Z917⟩,⟨Z1871,Z5484,Z1871,Z1871⟩,⟨Z2652,Z6220,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z3763,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),Z5038,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z5711,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2821,Z6524,Z2821,Z2821⟩⟩,⟨⟨Z535,Z4527,Z535,Z535⟩,⟨(R Z1389 u92 92),Z5289,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2270 100),Z5786,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6877,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z689,Z4852,Z689,Z689⟩,⟨(R u65 Z1701 65),Z5393,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2439,Z5862,Z2439,Z2439⟩,⟨(R u126 Z3302 126),Z7213,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7732,(R u1 Z42 1)⟩,⟨(R u84 Z1003 84),Z4960,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5500,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2677,Z6288,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z3803,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5055,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2149 46),Z5731,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2862,Z6648,Z2862,Z2862⟩⟩,⟨⟨(R u28 Z563 28),Z4768,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5313,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u100 Z2286 100),Z5802,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u121 Z3046 121),Z6895,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z758,Z4868,Z758,Z758⟩,⟨(R u100 Z1750 100),Z5409,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2498,Z6004,Z2498,Z2498⟩,⟨Z3337,Z7270,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,Z7839,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z5003,Z1044,Z1044⟩,⟨Z1960,Z5543,Z1960,Z1960⟩,⟨(R u100 Z2706 100),Z6356,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z469,Z3837,Z469,Z469⟩,⟨(R u121 Z1271 121),Z5218,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z5754,Z2207,Z2207⟩,⟨Z2910,Z6725,Z2910,Z2910⟩⟩,⟨⟨(R Z598 u92 92),Z4789,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5337,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2344 u110 110),Z5825,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3118,Z6988,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z817 1),Z4884,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5428,Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6068,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3386,Z7396,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z267,Z3689,Z267,Z267⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5566,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2764,Z6444,Z2764,Z2764⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨(R (R Z1340 u92 92) u94 94),Z5269,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2240,Z5770,Z2240,Z2240⟩,⟨(R u121 Z2949 121),Z6790,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4807,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5376,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨Z3231,Z7148,Z3231,Z3231⟩⟩,⟨⟨(R u84 Z891 84),Z4900,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1855 100),Z5468,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2608,Z6144,Z2608,Z2608⟩,⟨Z3469,Z7562,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,Z7685,(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z4944,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,Z5488,Z1885,Z1885⟩,⟨Z2658,Z6236,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z3780,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5042,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2829,Z6576,Z2829,Z2829⟩⟩,⟨⟨Z547,Z4737,Z547,Z547⟩,⟨Z1393,Z5294,Z1393,Z1393⟩,⟨Z2274,Z5790,Z2274,Z2274⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4856,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨(R Z2448 u103 103),Z5869,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7225,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3586,Z7794,(R u65 Z62 65)⟩,⟨(R u84 Z1012 84),Z4964,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1925,Z5504,Z1925,Z1925⟩,⟨Z2693,Z6304,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z424 65),Z3818,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5198,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2166,Z5735,Z2166,Z2166⟩,⟨(R (R Z2875 u87 87) u103 103),Z6664,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩⟩,⟨⟨Z568,Z4775,Z568,Z568⟩,⟨Z1484,Z5319,Z1484,Z1484⟩,⟨Z2295,Z5809,Z2295,Z2295⟩,⟨(R u121 Z3056 121),Z6899,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4872,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u100 Z1754 100),Z5413,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2504 u110 110),Z6020,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3355,Z7285,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3641,Z7843,(R Z163 u36 36)⟩,⟨Z1054,Z5007,Z1054,Z1054⟩,⟨(R Z1972 u110 110),Z5547,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u84 Z2710 84),Z6380,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z476,Z3859,Z476,Z476⟩,⟨(R u121 Z1279 121),Z5225,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2214,Z5758,Z2214,Z2214⟩,⟨Z2923,Z6744,Z2923,Z2923⟩⟩,⟨⟨Z609,Z4793,Z609,Z609⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5364,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5829,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R Z3123 u92 92),Z7031,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z845 65),Z4888,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5456,Z1805,Z1805⟩,⟨Z2560,Z6084,Z2560,Z2560⟩,⟨Z3413,Z7465,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z290,Z3708,Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),Z5023,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2044,Z5571,Z2044,Z2044⟩,⟨Z2770,Z6464,Z2770,Z2770⟩⟩,⟨⟨Z492,Z4077,Z492,Z492⟩,⟨(R u28 Z1346 28),Z5273,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z5774,Z2245,Z2245⟩,⟨(R u121 Z2953 121),Z6812,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,Z4811,Z652,Z652⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5380,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨Z2415,Z5845,Z2415,Z2415⟩,⟨(R (R Z3235 u61 61) u64 64),Z7167,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z899,Z4921,Z899,Z899⟩,⟨(R u100 Z1859 100),Z5472,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2613,Z6168,Z2613,Z2613⟩,⟨Z3473,Z7601,Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7627,(R u1 Z5 1)⟩,⟨(R u84 Z905 84),Z4929,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1864 100),Z5477,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2634,Z6188,Z2634,Z2634⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3719,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1114,Z5031,Z1114,Z1114⟩,⟨(R u100 Z2067 100),Z5578,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2807 126),Z6484,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z518 u15 15),Z4195,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1367,Z5278,Z1367,Z1367⟩,⟨Z2254,Z5779,Z2254,Z2254⟩,⟨(R u121 Z2958 121),Z6824,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u46 Z659 46),Z4819,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1672 1),Z5386,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2427 u15 15),Z5850,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3260,Z7189,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3550,Z7723,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z952 84),Z4949,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z5493,Z1897,Z1897⟩,⟨Z2663,Z6260,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z342 7),Z3787,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5048,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2840,Z6596,Z2840,Z2840⟩⟩,⟨⟨Z553,Z4744,Z553,Z553⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5299,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2279 100),Z5795,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u57 Z3029 57),Z6887,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4861,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u100 Z1739 100),Z5402,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2459,Z5968,Z2459,Z2459⟩,⟨Z3321,Z7261,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,Z7817,(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4972,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u46 Z1933 46),Z5532,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u100 Z2698 100),Z6328,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z440,Z3827,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5205,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u110 110),Z5741,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2885,Z6688,Z2885,Z2885⟩⟩,⟨⟨Z585,Z4780,Z585,Z585⟩,⟨(R Z1498 u94 94),Z5324,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2308,Z5818,Z2308,Z2308⟩,⟨Z3069,Z6913,Z3069,Z3069⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4877,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1763,Z5420,Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z6036,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3375,Z7290,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3649,Z7849,(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5012,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1984 7),Z5558,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6408,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z481,Z3866,Z481,Z481⟩,⟨(R u28 Z1291 28),Z5258,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2226,Z5763,Z2226,Z2226⟩,⟨Z2928,Z6760,Z2928,Z2928⟩⟩,⟨⟨(R Z625 u15 15),Z4798,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1592,Z5369,Z1592,Z1592⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5834,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R u126 Z3195 126),Z7038,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4893,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),Z5461,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6112,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3430,Z7488,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,Z7631,(R u1 Z13 1)⟩,⟨Z909,Z4935,Z909,Z909⟩,⟨(R u100 Z1868 100),Z5481,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2646,Z6208,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u94 94),Z5035,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5583,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u126 Z2815 126),Z6508,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u79 Z525 79),Z4305,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1386,Z5286,Z1386,Z1386⟩,⟨(R Z2264 u36 36),Z5783,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z2962 121),Z6858,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,Z4849,Z679,Z679⟩,⟨(R u65 Z1695 65),Z5390,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2433,Z5856,Z2433,Z2433⟩,⟨(R u126 Z3293 126),Z7200,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z7729,(R u1 Z38 1)⟩,⟨(R u84 Z999 84),Z4956,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1914,Z5497,Z1914,Z1914⟩,⟨Z2667,Z6276,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z389 1),Z3799,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5052,Z1198,Z1198⟩,⟨(R u46 Z2141 46),Z5728,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2852,Z6632,Z2852,Z2852⟩⟩,⟨⟨(R u28 Z558 28),Z4748,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1447,Z5308,Z1447,Z1447⟩,⟨(R u100 Z2283 100),Z5799,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u57 Z3033 57),Z6892,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4865,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1744,Z5406,Z1744,Z1744⟩,⟨Z2472,Z5984,Z2472,Z2472⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3610,Z7830,Z87⟩,⟨Z1027,Z4977,Z1027,Z1027⟩,⟨Z1953,Z5538,Z1953,Z1953⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6344,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z459,Z3832,Z459,Z459⟩,⟨(R u121 Z1265 121),Z5214,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z5746,Z2194,Z2194⟩,⟨(R (R Z2900 u54 54) u64 64),Z6712,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z595 u92 92),Z4784,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1568,Z5333,Z1568,Z1568⟩,⟨Z2336,Z5822,Z2336,Z2336⟩,⟨(R u28 Z3091 28),Z6957,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u96 Z803 96),Z4881,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1788 u36 36),Z5424,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2542 121),Z6052,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3382,Z7393,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3665,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5563,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2749,Z6428,Z2749,Z2749⟩⟩,⟨⟨Z485,Z3881,Z485,Z485⟩,⟨(R (R Z1336 u92 92) u94 94),Z5265,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2237,Z5767,Z2237,Z2237⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,Z4804,Z631,Z631⟩,⟨(R u96 Z1641 96),Z5373,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5838,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R u126 Z3204 126),Z7078,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z882,Z4897,Z882,Z882⟩,⟨(R u100 Z1852 100),Z5465,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2602,Z6128,Z2602,Z2602⟩,⟨Z3443,Z7520,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,Z7682,(R u1 Z17 1)⟩,⟨Z935,Z4941,Z935,Z935⟩,⟨Z1873,Z5485,Z1873,Z1873⟩,⟨Z2655,Z6224,Z2655,Z2655⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3775,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1132 7),Z5039,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z5712,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2825,Z6528,Z2825,Z2825⟩⟩,⟨⟨(R u79 Z538 79),Z4734,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1390 u92 92),Z5290,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,Z5787,Z2271,Z2271⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6878,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4853,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z5394,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u79 Z2440 79),Z5864,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7214,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,Z7790,(R u1 Z43 1)⟩,⟨(R u84 Z1006 84),Z4961,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1922 u69 69),Z5501,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6292,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z418 65),Z3805,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),Z5056,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨(R Z2872 u103 103),Z6652,(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z564,Z4769,Z564,Z564⟩,⟨(R (R Z1470 u30 30) u61 61),Z5316,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2287,Z5805,Z2287,Z2287⟩,⟨(R u121 Z3047 121),Z6896,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z771,Z4869,Z771,Z771⟩,⟨(R u100 Z1751 100),Z5410,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2501 u110 110),Z6008,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3351,Z7274,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,Z7840,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z5004,Z1046,Z1046⟩,⟨Z1963,Z5544,Z1963,Z1963⟩,⟨(R u84 Z2707 84),Z6360,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z470,Z3840,Z470,Z470⟩,⟨(R u121 Z1274 121),Z5219,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z5755,Z2210,Z2210⟩,⟨Z2911,Z6726,Z2911,Z2911⟩⟩,⟨⟨Z599,Z4790,Z599,Z599⟩,⟨(R (R Z1578 u15 15) u32 32),Z5338,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R Z2345 u110 110),Z5826,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3119 u92 92),Z6990,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u1 Z823 1),Z4885,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1793 100),Z5429,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2550 121),Z6072,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3388,Z7433,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z268,Z3690,Z268,Z268⟩,⟨Z1088,Z5020,Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z5567,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2766,Z6448,Z2766,Z2766⟩⟩,⟨⟨Z489,Z3885,Z489,Z489⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨Z2241,Z5771,Z2241,Z2241⟩,⟨(R u121 Z2950 121),Z6791,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4808,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5377,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2407,Z5842,Z2407,Z2407⟩,⟨(R (R Z3232 u61 61) u64 64),Z7158,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z892 84),Z4901,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1856 100),Z5469,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2610,Z6148,Z2610,Z2610⟩,⟨Z3470,Z7563,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,Z7686,(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z4945,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,Z5489,Z1888,Z1888⟩,⟨Z2659,Z6240,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z338 7),Z3782,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5043,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z5716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2830,Z6580,Z2830,Z2830⟩⟩,⟨⟨Z548,Z4740,Z548,Z548⟩,⟨(R u28 Z1397 28),Z5295,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2275,Z5791,Z2275,Z2275⟩,⟨(R u57 Z3019 57),Z6883,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4857,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1729,Z5398,Z1729,Z1729⟩,⟨Z2454,Z5871,Z2454,Z2454⟩,⟨Z3317,Z7226,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7795,(R u65 Z63 65)⟩,⟨(R u84 Z1015 84),Z4968,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u46 Z1926 46),Z5505,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2694,Z6308,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z427 65),Z3823,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),Z5199,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2177,Z5736,Z2177,Z2177⟩,⟨(R (R Z2876 u87 87) u103 103),Z6668,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩⟩,⟨⟨Z573,Z4776,Z573,Z573⟩,⟨Z1487,Z5320,Z1487,Z1487⟩,⟨(R u46 Z2296 46),Z5810,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u121 Z3057 121),Z6900,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4873,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1755,Z5414,Z1755,Z1755⟩,⟨(R Z2506 u110 110),Z6024,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3357,Z7286,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3642,Z7844,(R (R Z164 u20 20) u36 36)⟩,⟨Z1056,Z5008,Z1056,Z1056⟩,⟨(R Z1974 u110 110),Z5548,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6392,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨Z477,Z3860,Z477,Z477⟩,⟨(R u121 Z1280 121),Z5227,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z5759,Z2219,Z2219⟩,⟨Z2924,Z6749,Z2924,Z2924⟩⟩,⟨⟨Z618,Z4794,Z618,Z618⟩,⟨(R u96 Z1583 96),Z5365,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5830,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7032,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4889,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5457,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2570,Z6092,Z2570,Z2570⟩,⟨Z3422,Z7483,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z291,Z3712,Z291,Z291⟩,⟨(R (R Z1102 u30 30) u54 54),Z5027,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2050,Z5572,Z2050,Z2050⟩,⟨Z2771,Z6468,Z2771,Z2771⟩⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,⟨(R u28 Z1347 28),Z5274,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z5775,Z2246,Z2246⟩,⟨(R u121 Z2954 121),Z6814,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z653,Z4812,Z653,Z653⟩,⟨Z1659,Z5381,Z1659,Z1659⟩,⟨Z2418,Z5846,Z2418,Z2418⟩,⟨Z3255,Z7168,Z3255,Z3255⟩⟩,⟨⟨(R u84 Z901 84),Z4922,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1860 100),Z5473,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2619,Z6172,Z2619,Z2619⟩,⟨Z3489,Z7602,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7628,(R u1 Z6 1)⟩,⟨(R u84 Z906 84),Z4930,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1865 100),Z5478,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2635,Z6192,Z2635,Z2635⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3722,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1118,Z5032,Z1118,Z1118⟩,⟨(R u100 Z2068 100),Z5579,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2809 126),Z6488,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z519 u15 15),Z4221,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1379,Z5281,Z1379,Z1379⟩,⟨Z2255,Z5780,Z2255,Z2255⟩,⟨(R u121 Z2959 121),Z6825,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u46 Z661 46),Z4822,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1689 65),Z5387,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2428,Z5851,Z2428,Z2428⟩,⟨Z3261,Z7195,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z35,Z3551,Z7724,Z35⟩,⟨Z958,Z4950,Z958,Z958⟩,⟨Z1902,Z5494,Z1902,Z1902⟩,⟨Z2664,Z6264,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z343 7),Z3789,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z5049,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z5725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2848,Z6600,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z554 28),Z4745,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5303,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨Z2280,Z5796,Z2280,Z2280⟩,⟨(R u57 Z3030 57),Z6888,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4862,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u100 Z1740 100),Z5403,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2461,Z5972,Z2461,Z2461⟩,⟨Z3322,Z7262,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3606,Z7823,(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4973,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u46 Z1935 46),Z5534,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u84 Z2699 84),Z6332,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z452,Z3828,Z452,Z452⟩,⟨(R u57 Z1242 57),Z5206,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u110 110),Z5742,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2888,Z6692,Z2888,Z2888⟩⟩,⟨⟨Z590,Z4781,Z590,Z590⟩,⟨Z1553,Z5325,Z1553,Z1553⟩,⟨Z2310,Z5819,Z2310,Z2310⟩,⟨Z3071,Z6915,Z3071,Z3071⟩⟩,⟨⟨(R u96 Z796 96),Z4878,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1765,Z5421,Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6040,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3376,Z7291,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3651,Z7850,(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5013,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),Z5559,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6416,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z482,Z3868,Z482,Z482⟩,⟨(R u28 Z1302 28),Z5260,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2230,Z5764,Z2230,Z2230⟩,⟨Z2929,Z6761,Z2929,Z2929⟩⟩,⟨⟨(R u79 Z626 79),Z4799,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u79 Z1595 79),Z5370,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5835,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R u126 Z3197 126),Z7049,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4894,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1849 100),Z5462,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6116,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3432,Z7508,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,Z7632,(R u1 Z14 1)⟩,⟨Z910,Z4936,Z910,Z910⟩,⟨(R u100 Z1869 100),Z5482,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2649,Z6212,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1126 u94 94),Z5036,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨(R u126 Z2816 126),Z6512,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u79 Z526 79),Z4307,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1387,Z5287,Z1387,Z1387⟩,⟨(R Z2267 u36 36),Z5784,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z2963 121),Z6868,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,Z4850,Z680,Z680⟩,⟨(R u65 Z1698 65),Z5391,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2434 79),Z5859,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u126 (R u96 Z3294 96) 126),Z7204,(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,Z7730,(R u1 Z39 1)⟩,⟨(R u84 Z1000 84),Z4958,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5498,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2668,Z6280,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z392 1),Z3800,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5053,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u46 Z2143 46),Z5729,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2853,Z6636,Z2853,Z2853⟩⟩,⟨⟨(R u28 Z560 28),Z4749,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1461,Z5309,Z1461,Z1461⟩,⟨Z2284,Z5800,Z2284,Z2284⟩,⟨(R u57 Z3034 57),Z6893,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4866,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1746,Z5407,Z1746,Z1746⟩,⟨(R Z2479 u64 64),Z5988,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3328,Z7267,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3611,Z7832,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4978,Z1032,Z1032⟩,⟨Z1954,Z5539,Z1954,Z1954⟩,⟨(R u100 Z2704 100),Z6348,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z461,Z3833,Z461,Z461⟩,⟨(R u121 Z1268 121),Z5215,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z5750,Z2196,Z2196⟩,⟨(R (R Z2902 u54 54) u64 64),Z6713,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z596 u92 92),Z4785,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1571,Z5335,Z1571,Z1571⟩,⟨Z2339,Z5823,Z2339,Z2339⟩,⟨(R (R Z3092 u58 58) u64 64),Z6978,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z811,Z4882,Z811,Z811⟩,⟨(R Z1789 u36 36),Z5426,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2544 121),Z6056,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3384,Z7394,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3666,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5017,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5564,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2758,Z6432,Z2758,Z2758⟩⟩,⟨⟨Z486,Z3882,Z486,Z486⟩,⟨(R (R Z1337 u92 92) u94 94),Z5266,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2238,Z5768,Z2238,Z2238⟩,⟨(R u57 Z2946 57),Z6779,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,Z4805,Z632,Z632⟩,⟨(R u96 Z1642 96),Z5374,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2401,Z5839,Z2401,Z2401⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7079,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z883,Z4898,Z883,Z883⟩,⟨(R u100 Z1853 100),Z5466,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2605,Z6136,Z2605,Z2605⟩,⟨Z3445,Z7535,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7683,(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z4942,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1876,Z5486,Z1876,Z1876⟩,⟨Z2656,Z6228,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z335 7),Z3776,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5040,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z5713,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2826,Z6532,Z2826,Z2826⟩⟩,⟨⟨(R Z543 u67 67),Z4735,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1391 u92 92),Z5291,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,Z5788,Z2272,Z2272⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6879,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4854,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5395,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u79 Z2443 79),Z5866,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R u126 Z3304 126),Z7223,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3583,Z7792,(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),Z4962,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5502,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6296,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z421 65),Z3806,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5193,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u46 Z2154 46),Z5733,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z2873 u87 87),Z6656,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R u28 Z565 28),Z4773,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5317,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u100 Z2288 100),Z5806,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u121 Z3048 121),Z6897,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4870,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u100 Z1752 100),Z5411,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2502 u110 110),Z6012,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3352,Z7276,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7841,Z141⟩,⟨Z1047,Z5005,Z1047,Z1047⟩,⟨Z1966,Z5545,Z1966,Z1966⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6368,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,⟨(R u121 Z1276 121),Z5220,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z5756,Z2212,Z2212⟩,⟨Z2914,Z6731,Z2914,Z2914⟩⟩,⟨⟨Z605,Z4791,Z605,Z605⟩,⟨(R Z1579 u15 15),Z5339,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2346 u110 110),Z5827,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3120 u92 92),Z7015,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z840 65),Z4886,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1794 100),Z5430,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2551 121),Z6076,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3390,Z7463,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z269,Z3691,Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),Z5021,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z5569,Z2030,Z2030⟩,⟨Z2767,Z6452,Z2767,Z2767⟩⟩,⟨⟨Z490,Z3886,Z490,Z490⟩,⟨(R u28 Z1343 28),Z5271,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2242,Z5772,Z2242,Z2242⟩,⟨(R u121 Z2951 121),Z6806,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z644,Z4809,Z644,Z644⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5378,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2409,Z5843,Z2409,Z2409⟩,⟨(R (R Z3233 u61 61) u64 64),Z7163,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z894 84),Z4902,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1857 100),Z5470,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2611,Z6152,Z2611,Z2611⟩,⟨Z3471,Z7566,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,Z7687,(R u65 Z31 65)⟩,⟨Z943,Z4946,Z943,Z943⟩,⟨Z1893,Z5490,Z1893,Z1893⟩,⟨Z2660,Z6244,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z339 7),Z3783,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5044,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z5717,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2833,Z6584,Z2833,Z2833⟩⟩,⟨⟨(R u28 Z549 28),Z4741,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1398 28),Z5296,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2276 100),Z5792,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u57 Z3020 57),Z6884,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4858,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1734 u36 36),Z5399,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u46 Z2455 46),Z5872,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3318,Z7244,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7809,(R u65 Z64 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4969,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1928,Z5506,Z1928,Z1928⟩,⟨(R u100 Z2695 100),Z6316,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z428 65),Z3824,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1223 96),Z5200,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2183 u110 110),Z5737,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2877 u87 87) u103 103),Z6672,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩⟩,⟨⟨Z576,Z4777,Z576,Z576⟩,⟨(R Z1495 u94 94),Z5321,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u46 Z2297 46),Z5814,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z3058 121),Z6909,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u79 Z785 79),Z4874,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1756,Z5415,Z1756,Z1756⟩,⟨Z2507,Z6028,Z2507,Z2507⟩,⟨Z3359,Z7287,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3644,Z7845,(R (R Z165 u20 20) u36 36)⟩,⟨Z1058,Z5009,Z1058,Z1058⟩,⟨(R Z1975 u110 110),Z5549,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6396,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨Z1282,Z5228,Z1282,Z1282⟩,⟨Z2221,Z5760,Z2221,Z2221⟩,⟨Z2925,Z6750,Z2925,Z2925⟩⟩,⟨⟨(R Z620 u15 15),Z4795,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 (R u79 Z1585 79) 96),Z5366,(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5831,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7034,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4890,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1845 100),Z5458,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2576,Z6100,Z2576,Z2576⟩,⟨Z3425,Z7484,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z292,Z3713,Z292,Z292⟩,⟨Z1103,Z5028,Z1103,Z1103⟩,⟨(R Z2052 u36 36),Z5573,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2800 126),Z6472,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z503,Z4093,Z503,Z503⟩,⟨(R u28 Z1349 28),Z5275,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2248,Z5776,Z2248,Z2248⟩,⟨(R u121 Z2955 121),Z6815,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,Z4816,Z654,Z654⟩,⟨(R u1 Z1663 1),Z5382,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2423 u15 15),Z5847,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3257,Z7169,Z3257,Z3257⟩⟩,⟨⟨(R u84 Z902 84),Z4926,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1861 100),Z5474,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2620,Z6176,Z2620,Z2620⟩,⟨Z3498,Z7603,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7629,(R u1 Z7 1)⟩,⟨Z907,Z4931,Z907,Z907⟩,⟨(R u100 Z1866 100),Z5479,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2637,Z6200,Z2637,Z2637⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3732,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1121,Z5033,Z1121,Z1121⟩,⟨Z2070,Z5580,Z2070,Z2070⟩,⟨(R u126 Z2812 126),Z6492,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z522,Z4285,Z522,Z522⟩,⟨Z1381,Z5283,Z1381,Z1381⟩,⟨Z2258,Z5781,Z2258,Z2258⟩,⟨(R u121 Z2960 121),Z6852,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z663,Z4824,Z663,Z663⟩,⟨(R u65 Z1692 65),Z5388,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,Z5852,Z2430,Z2430⟩,⟨(R u126 Z3291 126),Z7198,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,Z7727,(R u1 Z36 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z4951,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1903,Z5495,Z1903,Z1903⟩,⟨Z2665,Z6268,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z3793,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5050,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5726,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2850,Z6620,Z2850,Z2850⟩⟩,⟨⟨Z555,Z4746,Z555,Z555⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5305,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2281,Z5797,Z2281,Z2281⟩,⟨(R u57 Z3031 57),Z6889,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4863,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u100 Z1741 100),Z5404,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2463,Z5976,Z2463,Z2463⟩,⟨Z3324,Z7263,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3608,Z7827,(R u65 Z70 65)⟩,⟨Z1023,Z4975,Z1023,Z1023⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨(R u100 Z2700 100),Z6336,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z453,Z3829,Z453,Z453⟩,⟨(R u57 Z1248 57),Z5207,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z5744,Z2189,Z2189⟩,⟨Z2897,Z6700,Z2897,Z2897⟩⟩,⟨⟨(R Z593 u92 92),Z4782,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1564,Z5326,Z1564,Z1564⟩,⟨(R Z2321 u61 61),Z5820,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u28 Z3080 28),Z6943,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z797,Z4879,Z797,Z797⟩,⟨Z1779,Z5422,Z1779,Z1779⟩,⟨(R u121 Z2538 121),Z6044,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3378,Z7292,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3661,Z7851,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u69 69),Z5014,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1987 7),Z5561,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6420,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z483,Z3875,Z483,Z483⟩,⟨(R (R Z1313 u30 30) u58 58),Z5261,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2232,Z5765,Z2232,Z2232⟩,⟨Z2930,Z6762,Z2930,Z2930⟩⟩,⟨⟨(R u79 Z628 79),Z4802,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u79 Z1598 79),Z5371,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5836,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R u126 Z3200 126),Z7051,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z859,Z4895,Z859,Z859⟩,⟨(R u100 Z1850 100),Z5463,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2593,Z6120,Z2593,Z2593⟩,⟨Z3437,Z7510,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,Z7639,(R u1 Z15 1)⟩,⟨Z915,Z4937,Z915,Z915⟩,⟨(R u100 Z1870 100),Z5483,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2651,Z6216,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z309 7),Z3760,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),Z5037,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),Z5710,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2818 126),Z6516,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z529,Z4525,Z529,Z529⟩,⟨(R Z1388 u92 92),Z5288,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,Z5785,Z2269,Z2269⟩,⟨(R u121 Z2964 121),Z6869,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z683,Z4851,Z683,Z683⟩,⟨(R u65 Z1700 65),Z5392,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2437 79),Z5860,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u126 Z3301 126),Z7211,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,Z7731,(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z4959,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5499,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2671,Z6284,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5054,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u46 Z2147 46),Z5730,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2856,Z6644,Z2856,Z2856⟩⟩,⟨⟨(R u28 Z562 28),Z4750,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1464,Z5312,Z1464,Z1464⟩,⟨(R u100 Z2285 100),Z5801,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u121 Z3045 121),Z6894,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u79 Z754 79),Z4867,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1749 100),Z5408,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2487,Z5996,Z2487,Z2487⟩,⟨Z3335,Z7269,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,Z7837,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z5002,Z1038,Z1038⟩,⟨Z1957,Z5541,Z1957,Z1957⟩,⟨(R u84 Z2705 84),Z6352,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z467,Z3835,Z467,Z467⟩,⟨(R u121 Z1270 121),Z5216,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z5753,Z2198,Z2198⟩,⟨(R (R Z2904 u54 54) u64 64),Z6723,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z597 u92 92),Z4788,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5336,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2342 u110 110),Z5824,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3114,Z6980,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z814 1),Z4883,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),Z5427,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),Z6060,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3385,Z7395,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,Z3670,Z247,Z247⟩,⟨Z1079,Z5018,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5565,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2761,Z6440,Z2761,Z2761⟩⟩,⟨⟨Z487,Z3883,Z487,Z487⟩,⟨(R Z1339 u94 94),Z5268,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2239,Z5769,Z2239,Z2239⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6789,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z635,Z4806,Z635,Z635⟩,⟨(R u96 Z1652 96),Z5375,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2402,Z5840,Z2402,Z2402⟩,⟨Z3211,Z7091,Z3211,Z3211⟩⟩,⟨⟨(R Z888 u20 20),Z4899,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1854 100),Z5467,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2607,Z6140,Z2607,Z2607⟩,⟨Z3446,Z7561,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7684,(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z4943,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,Z5487,Z1879,Z1879⟩,⟨Z2657,Z6232,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),Z3778,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5041,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z5714,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2827,Z6572,Z2827,Z2827⟩⟩,⟨⟨Z546,Z4736,Z546,Z546⟩,⟨(R Z1392 u92 92),Z5292,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2273 100),Z5789,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6880,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4855,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1706,Z5396,Z1706,Z1706⟩,⟨(R u79 Z2446 79),Z5868,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7224,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,Z7793,(R u1 Z45 1)⟩,⟨(R u84 Z1009 84),Z4963,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1924,Z5503,Z1924,Z1924⟩,⟨(R (R Z2691 u20 20) u36 36),Z6300,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z422 65),Z3809,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5197,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2160 u58 58),Z5734,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z2874 u87 87) u103 103),Z6660,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩⟩,⟨⟨(R u28 Z566 28),Z4774,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5318,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2291,Z5807,Z2291,Z2291⟩,⟨(R u121 Z3055 121),Z6898,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4871,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u100 Z1753 100),Z5412,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2503 u110 110),Z6016,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3353,Z7278,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3635,Z7842,(R Z162 u20 20)⟩,⟨Z1049,Z5006,Z1049,Z1049⟩,⟨(R Z1971 u110 110),Z5546,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u100 Z2709 100),Z6376,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z473,Z3858,Z473,Z473⟩,⟨(R u121 Z1277 121),Z5221,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,Z5757,Z2213,Z2213⟩,⟨Z2920,Z6733,Z2920,Z2920⟩⟩,⟨⟨Z606,Z4792,Z606,Z606⟩,⟨(R u96 Z1580 96),Z5363,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2347,Z5828,Z2347,Z2347⟩,⟨(R Z3121 u92 92),Z7027,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z843 65),Z4887,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1799 100),Z5454,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2556,Z6080,Z2556,Z2556⟩,⟨Z3412,Z7464,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z270,Z3696,Z270,Z270⟩,⟨(R (R Z1100 u30 30) u54 54),Z5022,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2038,Z5570,Z2038,Z2038⟩,⟨Z2769,Z6460,Z2769,Z2769⟩⟩,⟨⟨Z491,Z4005,Z491,Z491⟩,⟨(R u28 Z1344 28),Z5272,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2243,Z5773,Z2243,Z2243⟩,⟨(R u121 Z2952 121),Z6811,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z650 u69 69),Z4810,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5379,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2413,Z5844,Z2413,Z2413⟩,⟨(R (R Z3234 u61 61) u64 64),Z7164,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z897,Z4903,Z897,Z897⟩,⟨(R u100 Z1858 100),Z5471,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2612,Z6160,Z2612,Z2612⟩,⟨Z3472,Z7584,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,Z7710,(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z4947,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1894,Z5491,Z1894,Z1894⟩,⟨Z2661,Z6248,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z340 7),Z3784,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5045,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2121 121),Z5718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2836,Z6588,Z2836,Z2836⟩⟩,⟨⟨Z551,Z4742,Z551,Z551⟩,⟨(R u28 Z1404 28),Z5297,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2277 100),Z5793,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u57 Z3021 57),Z6885,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4859,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1735 u36 36),Z5400,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u46 Z2456 46),Z5956,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3319,Z7246,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,Z7812,(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4970,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u46 Z1929 46),Z5507,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u84 Z2696 84),Z6320,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u65 Z431 65),Z3825,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5201,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R Z2185 u110 110),Z5738,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2878,Z6680,Z2878,Z2878⟩⟩,⟨⟨Z579,Z4778,Z579,Z579⟩,⟨(R Z1496 u94 94),Z5322,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u46 Z2299 46),Z5815,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3059 121),Z6911,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4875,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1757,Z5416,Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6030,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3372,Z7288,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3645,Z7846,(R (R Z166 u20 20) u36 36)⟩,⟨Z1067,Z5010,Z1067,Z1067⟩,⟨(R Z1976 u110 110),Z5551,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2719,Z6400,Z2719,Z2719⟩⟩,⟨⟨Z479,Z3862,Z479,Z479⟩,⟨Z1288,Z5231,Z1288,Z1288⟩,⟨Z2222,Z5761,Z2222,Z2222⟩,⟨Z2926,Z6751,Z2926,Z2926⟩⟩,⟨⟨(R Z621 u15 15),Z4796,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1586 96),Z5367,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5832,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7035,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4891,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1846 100),Z5459,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6104,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3427,Z7485,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z293,Z3716,Z293,Z293⟩,⟨Z1105,Z5029,Z1105,Z1105⟩,⟨(R Z2053 u36 36),Z5574,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2803 126),Z6476,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z514 u15 15),Z4095,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u28 Z1351 28),Z5276,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2249,Z5777,Z2249,Z2249⟩,⟨(R u121 Z2956 121),Z6816,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4817,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1666 1),Z5383,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2425 u15 15),Z5848,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3258,Z7172,Z3258,Z3258⟩⟩,⟨⟨(R u84 Z903 84),Z4927,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1862 100),Z5475,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2623,Z6180,Z2623,Z2623⟩,⟨Z3500,Z7623,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43995 ok43995)
