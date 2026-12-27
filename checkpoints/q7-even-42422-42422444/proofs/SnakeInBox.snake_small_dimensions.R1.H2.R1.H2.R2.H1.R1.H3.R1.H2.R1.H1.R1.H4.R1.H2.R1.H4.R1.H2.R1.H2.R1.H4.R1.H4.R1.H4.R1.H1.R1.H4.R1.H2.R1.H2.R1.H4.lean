import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s37395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 8560009910810986151962) (lf 57349)) (node (lf 2886000675) (lf 1035953265466703883) (lf 2886000675) (lf 2886000675)) (node (lf 11732417495893935570990) (lf 9150539922645040398388) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 12691760790363645214744) (lf 1103486374658949176) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 95118293049477) (lf 3277113) (lf 882798991359115306) (lf 95118293049477)) (node (lf 12416491657) (lf 8486403077401597247512) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182403) (lf 8633941019886220738618) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041039229124) (lf 7674593206973476683784) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 6641530511650192507012) (lf 3514795) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 8412580074508629049372) (lf 7449600047) (lf 7449600047)) (node (lf 128107132035209) (lf 9150503904843137646664) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630361895557480490) (lf 6789122472035066576908) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10404224881745549475850) (lf 864785690750451723) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 135801968320663) (lf 8486403088396713525292) (lf 135801968320663) (lf 135801968320663)) (node (lf 1513254010252492816) (lf 1103458883646619656) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007221) (lf 720657310548230164) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597587) (lf 3408153) (lf 828750298272432160) (lf 1597587)) (node (lf 55528894341157) (lf 6641602569237720039448) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356162593) (lf 7527109351664846848054) (lf 35738356162593) (lf 35738356162593)) (node (lf 990912328639266970) (lf 1103509465208782916) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 2214731789) (lf 3260741) (lf 882806687940509752) (lf 2214731789)) (node (lf 58827831877675) (lf 9150566928849641881624) (lf 58827831877675) (lf 58827831877675)) (node (lf 1630279) (lf 8412697184591615311930) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 882780299661443080) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14429659287) (lf 3457387) (lf 14429659287) (lf 14429659287)) (node (lf 3557187603) (lf 7896161312436369653788) (lf 3557187603) (lf 3557187603)) (node (lf 119860459299010) (lf 8486529204579442917448) (lf 119860459299010) (lf 119860459299010)) (node (lf 1941709) (lf 7231889365801174908940) (lf 1941709) (lf 1941709))) (node (node (lf 10477894764999764770828) (lf 1053941275965161483) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 66524279119897) (lf 9150620983040286703660) (lf 66524279119897) (lf 66524279119897)) (node (lf 14295916691) (lf 1103512759717183496) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 7305739396888977145876) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 828752497295687716) (lf 10000375941)) (node (lf 15369412773) (lf 8043591147639215128600) (lf 15369412773) (lf 15369412773)) (node (lf 869298094524989600) (lf 7896107283534492270646) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 14832771233) (lf 6051162634893771505672) (lf 14832771233) (lf 14832771233))) (node (node (lf 12013707411) (lf 3440973) (lf 7674728344649111994430) (lf 12013707411)) (node (lf 24741897609229) (lf 9150359765465805717532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 8043699256020504772672) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 6789068428839538032652) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 31338296188949) (lf 3424633) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638579237) (lf 6715425585324827770924) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510062301387) (lf 9150611993433217990732) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040960177) (lf 7453340366678639755276) (lf 16040960177) (lf 16040960177))) (node (node (lf 121506572181645) (lf 1035930175722176523) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622809) (lf 7896044232040197341236) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 134700107235348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941725) (lf 1044916484390453268) (lf 1941725) (lf 1941725)))) (node (node (node (lf 9740205143286557491204) (lf 3522861) (lf 8781478932684030279718) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 8412553050711841521688) (lf 15503515811) (lf 15503515811)) (node (lf 55530236715075) (lf 8634040096878999814198) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363))) (node (node (lf 83418980840614172431630340) (lf 3408215) (lf 909835982688829510) (lf 83418980840614172431630340)) (node (lf 103915460010125) (lf 7822239228152575868956) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 8412697187890150195264) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 6789077436038792790028) (lf 16712016103) (lf 16712016103))) (node (node (lf 88520954929289) (lf 1026904284635267083) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857884217955877012) (lf 7379535393577343860780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8707854109071898132620) (lf 9150639019429028773972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 675621313871790100) (lf 679987) (lf 679987))) (node (node (lf 35736342732825) (lf 1035940071326973963) (lf 35736342732825) (lf 35736342732825)) (node (lf 846779546229620890) (lf 8043681235024925491252) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 135254360342726) (lf 1103509463061299236) (lf 135254360342726) (lf 135254360342726)) (node (lf 3326211) (lf 7305793441184017317910) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548869) (lf 3391763) (lf 7453313352777456877594) (lf 548869)) (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 9150548929844295155764) (lf 12953575611) (lf 12953575611)) (node (lf 1794139) (lf 134702523154488) (lf 1794139) (lf 1794139))) (node (node (lf 112160656171140) (lf 3440955) (lf 828759094365454384) (lf 112160656171140)) (node (lf 15637881009) (lf 8412634115505134338072) (lf 15637881009) (lf 15637881009)) (node (lf 117111478853765) (lf 7896107285733515526202) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 7231952413996934955016) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369121227842879504) (lf 7527172387765978988572) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1044945627757707400) (lf 8486457146985404858440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407411765419) (lf 7453205258689818394636) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14698127515) (lf 1035922479140667403) (lf 14698127515) (lf 14698127515)) (node (lf 9076626847213796245654) (lf 8486421102795223040044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1712329) (lf 1103472077786349576) (lf 1712329) (lf 1712329)) (node (lf 8121147447) (lf 6789140490831622602772) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 8560172043696106668064) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 7822194189957278826520) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362543153) (lf 9150422830154240180278) (lf 4362543153) (lf 4362543153)) (node (lf 14832853197) (lf 134703462727750) (lf 14832853197) (lf 14832853197))) (node (node (lf 3288473609) (lf 3211591) (lf 891813887195267128) (lf 3288473609)) (node (lf 90068884532267569981440010) (lf 9150620972045170425880) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687948871) (lf 9150620990736868098106) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288199) (lf 8560181037701221892104) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 8634031075386093895708) (lf 3959840787) (lf 3959840787)) (node (lf 128657491845314) (lf 9150620998433449492552) (lf 128657491845314) (lf 128657491845314)) (node (lf 15906480301) (lf 765688908372852748) (lf 15906480301) (lf 15906480301))) (node (node (lf 1279039888305586188) (lf 864791188308672523) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12416639157) (lf 7379517383576880857140) (lf 12416639157) (lf 12416639157)) (node (lf 14698569923) (lf 1103489670241091596) (lf 14698569923) (lf 14698569923)) (node (lf 8121032761) (lf 8560117993903508357140) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 882795692824231972) (lf 13221666949)) (node (lf 125905692565637) (lf 9150395792063801491480) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033746499) (lf 8633977046484216512566) (lf 5033746499) (lf 5033746499)) (node (lf 1704096) (lf 5534689829625983565832) (lf 1704096) (lf 1704096))) (node (node (lf 14161207443) (lf 3178833) (lf 909831584239665214) (lf 14161207443)) (node (lf 1351106279510409228) (lf 7527082315773431414812) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 40136939708425) (lf 9150503900445091135552) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 7453151215494289850380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 48932092846101) (lf 3539321) (lf 48932092846101) (lf 48932092846101)) (node (lf 11363446580124630417428) (lf 7896017206044386557996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 112713566560397) (lf 8043744303011894837332) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709713) (lf 882782498684698636) (lf 15906709713) (lf 15906709713))) (node (node (lf 8117414157133615939724) (lf 900825483422728203) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 32439015923739) (lf 7379562419573154644020) (lf 32439015923739) (lf 32439015923739)) (node (lf 1098999269653250196) (lf 1103489670912180246) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577847487) (lf 7231844335302459260950) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 109961364447364) (lf 3260721) (lf 7674737338654227218470) (lf 109961364447364)) (node (lf 12416508069) (lf 7822284261949826400280) (lf 12416508069) (lf 12416508069)) (node (lf 55530505183301) (lf 8486529194683838267446) (lf 55530505183301) (lf 55530505183301)) (node (lf 8634112179769926238370) (lf 8559964864919107715080) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 99516339626131) (lf 3277145) (lf 936859779476357194) (lf 99516339626131)) (node (lf 8707655931444491223180) (lf 8633895967397272535068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745161) (lf 8486529200181396406336) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908965) (lf 7674521151578461880332) (lf 1908965) (lf 1908965))) (node (node (lf 101715631349909) (lf 819740897712504843) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772796951) (lf 7822284272944942678060) (lf 31339772796951) (lf 31339772796951)) (node (lf 5436465223) (lf 8486529212276024311894) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 6789095454835348815892) (lf 2007251) (lf 2007251))) (node (node (lf 12953329821) (lf 963886874261880843) (lf 12953329821) (lf 12953329821)) (node (lf 12685107373) (lf 9150485879449511854132) (lf 12685107373) (lf 12685107373)) (node (lf 135254360244374) (lf 1103496269055787046) (lf 135254360244374) (lf 135254360244374)) (node (lf 3211529) (lf 7674737329858134196246) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 8560172040397571784730) (lf 286739)) (node (lf 12013887651) (lf 6715317487938654404632) (lf 12013887651) (lf 12013887651)) (node (lf 1581247) (lf 8486529193584326639668) (lf 1581247) (lf 1581247)) (node (lf 1558297154224275482) (lf 1103489673596534846) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 139275) (lf 3162431) (lf 7453367408067613327408) (lf 139275)) (node (lf 1044936280432230564) (lf 8043735262827291246616) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125907840311429) (lf 8633977048683239768122) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 828737104132898824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 47832447000599) (lf 3408231) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 8412616103305648078876) (lf 12953460909) (lf 12953460909)) (node (lf 50033081294923) (lf 8412679177889687191624) (lf 50033081294923) (lf 50033081294923)) (node (lf 1071986469458493610) (lf 6789140486433576091660) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14698373275) (lf 864790088797028363) (lf 14698373275) (lf 14698373275)) (node (lf 35737953558581) (lf 9150539918246993887276) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107619411) (lf 1103483072902791176) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 6494019607249497178132) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 1044923081460269088) (lf 2483134469)) (node (lf 15369281699) (lf 9150359763266782461976) (lf 15369281699) (lf 15369281699)) (node (lf 106115691421857) (lf 7896071254737473241142) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810589) (lf 1103509466014089296) (lf 1810589) (lf 1810589))) (node (node (lf 5436219409) (lf 3342663) (lf 909828285704781880) (lf 5436219409)) (node (lf 102266125508770) (lf 7084324429206577840156) (lf 102266125508770) (lf 102266125508770)) (node (lf 98531217821735768226848774) (lf 7896107289032050409536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 1044909887320686600) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 48929945346069) (lf 3391859) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170899) (lf 8486484144393913319452) (lf 12148170899) (lf 12148170899)) (node (lf 42336231399437) (lf 8634031101774372962380) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493358686254) (lf 792710506137124876) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 103914386186389) (lf 1035927976698888203) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416639129) (lf 8043600170231632674868) (lf 12416639129) (lf 12416639129)) (node (lf 48933972369429) (lf 1103509461450686476) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437736) (lf 882786896731209748) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 188423) (lf 3326247) (lf 7010591501604692099110) (lf 188423)) (node (lf 56628540137507) (lf 7822239225953552613400) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235326147) (lf 8486421108292781178934) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 7231790284410349322248) (lf 7181475939) (lf 7181475939))) (node (node (lf 1220629) (lf 3342673) (lf 8560181070686570725444) (lf 1220629)) (node (lf 103915460059301) (lf 8412526031313100505116) (lf 103915460059301) (lf 103915460059301)) (node (lf 57730333745223) (lf 8486457142587358347328) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257893) (lf 8559955859918876213260) (lf 15638257893) (lf 15638257893))) (node (node (lf 48932092846089) (lf 3383707) (lf 48932092846089) (lf 48932092846089)) (node (lf 103915996995733) (lf 9150395803058917769260) (lf 103915996995733) (lf 103915996995733)) (node (lf 114912724033677) (lf 9150548947436481200212) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723297968) (lf 8560181039900245147660) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1319063) (lf 981890277923356683) (lf 1319063) (lf 1319063)) (node (lf 1414162721943142426) (lf 8043645206227906461748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232775720983) (lf 1103483074513403936) (lf 52232775720983) (lf 52232775720983)) (node (lf 1949886) (lf 6493992586751244533782) (lf 1949886) (lf 1949886)))) (node (node (node (lf 614411) (lf 3424565) (lf 6789194546121779052586) (lf 614411)) (node (lf 11879637129) (lf 8486367048604578218008) (lf 11879637129) (lf 11879637129)) (node (lf 97926681079912863791333380) (lf 9150620988537844842550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339076) (lf 720650713075810312) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 117108525703317) (lf 3440987) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 8412553052910864777244) (lf 3288719403) (lf 3288719403)) (node (lf 128106595147973) (lf 9150620994035402981440) (lf 128106595147973) (lf 128106595147973)) (node (lf 2040041) (lf 6789095450437302304780) (lf 2040041) (lf 2040041))) (node (node (lf 720660063086346376) (lf 963856087935844363) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 8486367059599694495788) (lf 34638307581975) (lf 34638307581975)) (node (lf 6375989323) (lf 8486529214475047567450) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 693635712381304852) (lf 2023603) (lf 2023603))) (node (node (lf 1581217) (lf 1053958868151468043) (lf 1581217) (lf 1581217)) (node (lf 12953559197) (lf 8486421107193269551156) (lf 12953559197) (lf 12953559197)) (node (lf 48934106603545) (lf 1103483075184492586) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 1044917583902081046) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 6789167519026456641568) (lf 1204357)) (node (lf 29140078338083) (lf 7895909108658213191704) (lf 29140078338083) (lf 29140078338083)) (node (lf 1564855) (lf 9150620987438333214772) (lf 1564855) (lf 1564855)) (node (lf 120410684874907) (lf 1103492972534120516) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 385031) (lf 3547567) (lf 7453340390867895566392) (lf 385031)) (node (lf 1044936280432214152) (lf 8412679151501408124952) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412634141899923931268) (lf 9150503897146556252218) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 56631493189671) (lf 855758701897170952) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10256777044238822162438) (lf 3342697) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466419) (lf 8412634117704157593628) (lf 1466419) (lf 1466419)) (node (lf 99740291179273090748661770) (lf 8412697192288196706376) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726117) (lf 8560027917512914272268) (lf 15906726117) (lf 15906726117))) (node (node (lf 18143888236565) (lf 963869282075574283) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524816023607) (lf 9150566939844758159404) (lf 66524816023607) (lf 66524816023607)) (node (lf 6107586579) (lf 1103496267042521096) (lf 6107586579) (lf 6107586579)) (node (lf 2023655) (lf 6789194534027151147028) (lf 2023655) (lf 2023655)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 8560054952304818077732) (lf 9463472261)) (node (lf 12148121765) (lf 7379508360984463310872) (lf 12148121765) (lf 12148121765)) (node (lf 869299194305118384) (lf 8633941017687197483062) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 52232909938767) (lf 1103512766159634536) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1812127763) (lf 3162443) (lf 1044936275599753272) (lf 1812127763)) (node (lf 128655344099490) (lf 7895981168451274506268) (lf 128655344099490) (lf 128655344099490)) (node (lf 126457260597442) (lf 8633977051981774651456) (lf 126457260597442) (lf 126457260597442)) (node (lf 9076870068535266394278) (lf 6051198665889813790732) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 31337759301641) (lf 3539315) (lf 31337759301641) (lf 31337759301641)) (node (lf 12550824099) (lf 9150611967044938924060) (lf 12550824099) (lf 12550824099)) (node (lf 1495239061920104460) (lf 8412697194487219961932) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1958119) (lf 7453313345080875483148) (lf 1958119) (lf 1958119))) (node (node (lf 121506840682645) (lf 954865381221548043) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416622745) (lf 9150404814656219037748) (lf 12416622745) (lf 12416622745)) (node (lf 1531270608053633044) (lf 1103478675661520916) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905574121656) (lf 7674755343157132083220) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 40133852209157) (lf 3375405) (lf 7674674288259443916838) (lf 40133852209157)) (node (lf 10847144912192639614982) (lf 8633895965198249279512) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14161633475) (lf 8486457137089800208438) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 8559955857719852957704) (lf 15772459235) (lf 15772459235))) (node (node (lf 46732801155093) (lf 3473749) (lf 8560226106682844512324) (lf 46732801155093)) (node (lf 103915728511141) (lf 6863008536317934354460) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 8412679173491640680512) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 6051207673089068548108) (lf 16712016103) (lf 16712016103))) (node (node (lf 84628054252200188107194376) (lf 837753097467133963) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101716973625493) (lf 7896026213243641315372) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886822541) (lf 8634103163766457532500) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 1044912086343942156) (lf 974931) (lf 974931))) (node (node (lf 1564823) (lf 1026930672914726923) (lf 1564823) (lf 1564823)) (node (lf 105015911211163) (lf 9150449850652492824628) (lf 105015911211163) (lf 105015911211163)) (node (lf 103367511432038939215151174) (lf 1103483074781839396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 6494019608349008805910) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42334217805837) (lf 3359031) (lf 7453313361573549899818) (lf 42334217805837)) (node (lf 15637733513) (lf 7822320290746845429784) (lf 15637733513) (lf 15637733513)) (node (lf 117111478853827) (lf 7896071256936496496698) (lf 117111478853827) (lf 117111478853827)) (node (lf 1603338648727093284) (lf 738665111585325064) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 99516339626117) (lf 3211615) (lf 99516339626117) (lf 99516339626117)) (node (lf 3154468903) (lf 7527136358968959959068) (lf 3154468903) (lf 3154468903)) (node (lf 128106595147913) (lf 8043699260418551283784) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076604459) (lf 7453178237092054122508) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 828750302635262088) (lf 1116978477548142599) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 93696104730989123407757334) (lf 7822320301741961707564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7449862223) (lf 8634112179761805312100) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 7010483405318030360596) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12953329817) (lf 1117010363385823243) (lf 12953329817) (lf 12953329817)) (node (lf 7084401006900703232156) (lf 8043735278220454035508) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66526426865737) (lf 1103483075587145776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 7010483408616565243930) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 6789149501329412243482) (lf 90117)) (node (lf 11208532131) (lf 1053967664244621323) (lf 11208532131) (lf 11208532131)) (node (lf 1432179870104207406) (lf 8412679166894570913844) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 103972048106303450790821912) (lf 1103489673193881656) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 112711552835717) (lf 3309881) (lf 7674737340853250474026) (lf 112711552835717)) (node (lf 15637880997) (lf 8633977029991542095896) (lf 15637880997) (lf 15637880997)) (node (lf 117111747322053) (lf 9150449853951027707962) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041039229092) (lf 6494019600652427411464) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7822122132367603810436) (lf 3375461) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 8486367050803601473564) (lf 1450033) (lf 1450033)) (node (lf 1044949476249747652) (lf 7896161336625625464904) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13355938164155175485482) (lf 7010483400919983849484) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10404368996933625331722) (lf 900814488306286603) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 7010591510958326464662) (lf 8633977040986658373676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027432137) (lf 1103463281693196296) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 8560009907512451268628) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597603) (lf 3490073) (lf 8560118000500578123808) (lf 1597603)) (node (lf 55528357404677) (lf 6715389545532692463640) (lf 55528357404677) (lf 55528357404677)) (node (lf 4362592305) (lf 7822257256844736544822) (lf 4362592305) (lf 4362592305)) (node (lf 120410617757850) (lf 1103512763743715396) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 3288473613) (lf 3293509) (lf 8560172056890246201400) (lf 3288473613)) (node (lf 58827831894059) (lf 8486529178191163850776) (lf 58827831894059) (lf 58827831894059)) (node (lf 47833655337027) (lf 9150566947541339553850) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608643271) (lf 8560172030501967134728) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 118209782161559) (lf 3506539) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 8043735265026314502172) (lf 3959873587) (lf 3959873587)) (node (lf 128656552321218) (lf 8634103157169387765832) (lf 128656552321218) (lf 128656552321218)) (node (lf 1941677) (lf 7305676342096147333132) (lf 1941677) (lf 1941677))) (node (node (lf 1279039888305635348) (lf 1116991671687872523) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 66524816023577) (lf 9150638997438796218412) (lf 66524816023577) (lf 66524816023577)) (node (lf 14698602707) (lf 1103463281961631756) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7453313349478921994260) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3326241) (lf 8781478931584518651940) (lf 11074117765)) (node (lf 15369281669) (lf 8412526029114077249560) (lf 15369281669) (lf 15369281669)) (node (lf 1597507) (lf 8043681236124437119030) (lf 1597507) (lf 1597507)) (node (lf 1802448) (lf 6272523563778688778248) (lf 1802448) (lf 1802448))) (node (node (lf 14161191059) (lf 3457357) (lf 882809986475393086) (lf 14161191059)) (node (lf 26941055082509) (lf 6715425576528734748700) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453701) (lf 8412634137495366893632) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7010429357724455305228) (lf 1908841) (lf 1908841))) (node (node (lf 48930482233365) (lf 3449251) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082829) (lf 8634112166567665778764) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927441) (lf 8560145011103226118156) (lf 16040927441) (lf 16040927441))) (node (node (lf 6936696433977169445004) (lf 1053944574500093963) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9150449853405433594008) (lf 8412553066105004310580) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1098999269653364884) (lf 1103509461987557396) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941693) (lf 7305604289999667413014) (lf 1941693) (lf 1941693)))) (node (node (node (lf 9740205143287027277830) (lf 3178801) (lf 7305793449980110340134) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 9150422813661565763608) (lf 15503646887) (lf 15503646887)) (node (lf 46734412128323) (lf 9150548930943806783542) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331))) (node (node (lf 86321931657363) (lf 3490135) (lf 936857580050448454) (lf 86321931657363)) (node (lf 130303739076749) (lf 7896026204447548293148) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 8486484164185122619456) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257865) (lf 7231799293808627335180) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715631349911) (lf 1116976278524854279) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424645268) (lf 9150422824656682041388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8707854107422429315212) (lf 8412697199984778100822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666396739890462770) (lf 8559964871516177481748) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1297054836503805968) (lf 1053954470104891403) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 855786745484361882) (lf 8412616116499787612212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 118211594469526) (lf 1103483074916057126) (lf 118211594469526) (lf 118211594469526)) (node (lf 3514795) (lf 7453367393773962166294) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 8560117997202043240474) (lf 155659)) (node (lf 11476983971) (lf 1117021358502264843) (lf 11476983971) (lf 11476983971)) (node (lf 12953575611) (lf 8412697181293080428596) (lf 12953575611) (lf 12953575611)) (node (lf 52232909840411) (lf 134702523203640) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112161729912964) (lf 3473723) (lf 8560118009296671146032) (lf 112161729912964)) (node (lf 15637815433) (lf 8486421091800106762264) (lf 15637815433) (lf 15637815433)) (node (lf 125907571875973) (lf 8043681238323460374586) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 7305739390291907379208) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309060) (lf 3506533) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215908654132681342992) (lf 7822320292945868685340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1044949476249747592) (lf 8634031099575349706824) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 129207851638955) (lf 720652912099065868) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 120407060603027) (lf 1116987273641295883) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651826838) (lf 9150503889449974857772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 1103473177297993736) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 738671708655091732) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 891800693055733792) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 7895981166252251250712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543137) (lf 7379562420672666271798) (lf 4362543137) (lf 4362543137)) (node (lf 14832853149) (lf 1103509465343000646) (lf 14832853149) (lf 14832853149))) (node (node (lf 5435957257) (lf 3227975) (lf 8560181064089500958776) (lf 5435957257)) (node (lf 102815948431523) (lf 9150638986443679940632) (lf 102815948431523) (lf 102815948431523)) (node (lf 98530627489893313900199942) (lf 9150639005135377612858) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 8560199052099731406856) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 18143619768341) (lf 3309935) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 9150539909450900865052) (lf 12282405043) (lf 12282405043)) (node (lf 1679437) (lf 9150639012831959007304) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8560054939110678544396) (lf 1957999) (lf 1957999))) (node (node (lf 88521223397525) (lf 954863182198259723) (lf 88521223397525) (lf 88521223397525)) (node (lf 101717107974297) (lf 7527091336166825705524) (lf 101717107974297) (lf 101717107974297)) (node (lf 14698569875) (lf 1103490769752735756) (lf 14698569875) (lf 14698569875)) (node (lf 8120901689) (lf 7305793440084505690132) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 1044925280483475492) (lf 13221798021)) (node (lf 125906229436549) (lf 7084369463003828371480) (lf 125906229436549) (lf 125906229436549)) (node (lf 13356277955) (lf 9150485880549023481910) (lf 13356277955) (lf 13356277955)) (node (lf 14765654176) (lf 5682263782215928414216) (lf 14765654176) (lf 14765654176))) (node (node (lf 12013756563) (lf 3211601) (lf 7453376426261984362564) (lf 12013756563)) (node (lf 97318390292645) (lf 7822230220953321111580) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852103) (lf 7896161332227578953792) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 7674512144379207122956) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 31338296188937) (lf 3187075) (lf 31338296188937) (lf 31338296188937)) (node (lf 1387137825643986964) (lf 8412526040109193527340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121509793849485) (lf 8412679184486756958292) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906513073) (lf 8560172032700990390284) (lf 15906513073) (lf 15906513073))) (node (node (lf 8117414155484147122316) (lf 918839882200645643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1414164371814629418) (lf 7527136372163099492404) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1761367) (lf 1103490770423824406) (lf 1761367) (lf 1761367)) (node (lf 2015470) (lf 720658409657204758) (lf 2015470) (lf 2015470)))) (node (node (node (lf 106507) (lf 3309873) (lf 891803991590617126) (lf 106507)) (node (lf 11208532105) (lf 7896071238244798824472) (lf 11208532105) (lf 11208532105)) (node (lf 55531042054213) (lf 8634103147273783115830) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 5903651732698609958920) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3342681) (lf 1044946171204403274) (lf 117108525670547)) (node (lf 8707709976289488486540) (lf 9150404801462079504412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99135754527527676485877828) (lf 8634103152771341254720) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016101) (lf 8559964867118130970636) (lf 16712016101) (lf 16712016101))) (node (node (lf 101715094446217) (lf 837755296490422283) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930791) (lf 7896071249239915102252) (lf 34638441930791) (lf 34638441930791)) (node (lf 6376005711) (lf 9150611998930776129622) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7010456383720266088468) (lf 2007219) (lf 2007219))) (node (node (lf 1319069) (lf 981901273039798283) (lf 1319069) (lf 1319069)) (node (lf 12685107357) (lf 7822338320538517733428) (lf 12685107357) (lf 12685107357)) (node (lf 1108003719927611542) (lf 134701315194918) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227913) (lf 891795195497594902) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 891797394520850458) (lf 548883)) (node (lf 15235113123) (lf 7084252369413516525592) (lf 15235113123) (lf 15235113123)) (node (lf 12819325111) (lf 8634103146174271488052) (lf 12819325111) (lf 12819325111)) (node (lf 1558297154224209946) (lf 134702925807678) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 385041) (lf 3277119) (lf 7674728336952530599984) (lf 385041)) (node (lf 1044931881714614408) (lf 8412670144302153367576) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125908377182341) (lf 9150485882748046737466) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 8560117987306438590472) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10256632912558071889926) (lf 3457383) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1450157) (lf 8486403079600620503068) (lf 1450157) (lf 1450157)) (node (lf 58829979623499) (lf 8486466154184659615816) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062978719843958954) (lf 7231862344203410636812) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 120409073868947) (lf 900818886352863243) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813337) (lf 8412679162496524402732) (lf 31339772813337) (lf 31339772813337)) (node (lf 5839151171) (lf 1103489669972656136) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 6789167512429386874900) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 6789149506826970382372) (lf 4630618117)) (node (lf 99517413499043) (lf 6715425574329711493144) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691323553) (lf 8043645207327418089526) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 16442441816) (lf 14832804045) (lf 14832804045))) (node (node (lf 1204243) (lf 3408201) (lf 8560199078488010473528) (lf 1204243)) (node (lf 128654404575394) (lf 7379472334386467536924) (lf 128654404575394) (lf 128654404575394)) (node (lf 98531217821735768159698950) (lf 8043681241621995257920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941351) (lf 5534689831825006821388) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 18143619768329) (lf 3424627) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550856883) (lf 9150566931048665137180) (lf 12550856883) (lf 12550856883)) (node (lf 44535388872717) (lf 9150539935839179931724) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 8560081960708442816524) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 103914386186381) (lf 1116992771199516683) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622839) (lf 8412535051706494795828) (lf 16711622839) (lf 16711622839)) (node (lf 48933972254741) (lf 1103466581033435156) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521933496) (lf 8560172037099036901396) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 319495) (lf 3162411) (lf 7231952430489609371686) (lf 319495)) (node (lf 56628540203047) (lf 7896026202248525037592) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 8633995060882726027318) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 7453151213295266594824) (lf 6778806339) (lf 6778806339))) (node (node (lf 15944596496403) (lf 3375445) (lf 8781541999571487998020) (lf 15944596496403)) (node (lf 95119232770189) (lf 8486313007608072929308) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964745) (lf 8634031095177303195712) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835916005) (lf 8781316788803793485836) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 84628054144109948558278664) (lf 702645106632753163) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 99517816152213) (lf 7084369473998944649260) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510062301325) (lf 8412697198885266473044) (lf 121510062301325) (lf 121510062301325)) (node (lf 130857723101360) (lf 8560199054298754662412) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1564833) (lf 1026926274868150279) (lf 1564833) (lf 1564833)) (node (lf 105016045559987) (lf 8412580087702768582708) (lf 105016045559987) (lf 105016045559987)) (node (lf 48934106488855) (lf 134700912541728) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510730430) (lf 738672808166719510) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1155085) (lf 3473717) (lf 792726998811541546) (lf 1155085)) (node (lf 15637815463) (lf 8633941001194523066392) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115941660810297348) (lf 9150639002936354357302) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727339044) (lf 8560009900915381501960) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 99516071190661) (lf 3473755) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719399) (lf 8486340029205837201436) (lf 3288719399) (lf 3288719399)) (node (lf 110514274869385) (lf 9150639008433912496192) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908937) (lf 7010456379322219577356) (lf 1908937) (lf 1908937))) (node (node (lf 828750302635278484) (lf 981870486713761803) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93694038668630720082395158) (lf 8633941012189639344172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7449731147) (lf 9150612001129799385178) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795))) (node (node (lf 106113677893785) (lf 1117009263874179083) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685058221) (lf 8633995059783214399540) (lf 12685058221) (lf 12685058221)) (node (lf 66526426882121) (lf 1103489672254357546) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 6125039693076896153626) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 7453250305681208459296) (lf 1335429)) (node (lf 55528357404707) (lf 8412417942723020161048) (lf 55528357404707) (lf 55528357404707)) (node (lf 1581121) (lf 9150639001836842729524) (lf 1581121) (lf 1581121)) (node (lf 120960977617098) (lf 1103496271069052996) (lf 120960977617098) (lf 120960977617098))) (node (node (lf 647215) (lf 3178821) (lf 7305793459875714990136) (lf 647215)) (node (lf 1400875) (lf 8486466127796380549144) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 8486457139288823463994) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 8560145008904202862600) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 100615582834835) (lf 3359083) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 8486421093999130017820) (lf 3691421747) (lf 3691421747)) (node (lf 99740291233317385788735498) (lf 8486484168583169130568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 6789149493632830849036) (lf 15906726093) (lf 15906726093))) (node (node (lf 18143888236557) (lf 981883680853491723) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524279136281) (lf 8486529189186280128556) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430150867) (lf 134699301928968) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 792714904183635988) (lf 2023639) (lf 2023639)))) (node (node (node (lf 10000343173) (lf 3178785) (lf 792723700276658212) (lf 10000343173)) (node (lf 11611185285) (lf 7527082313574408159256) (lf 11611185285) (lf 11611185285)) (node (lf 869299194305118368) (lf 9150449851752004452406) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1576312102422495310) (lf 5460866824533992112136) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 82814444134824463330082835) (lf 3195211) (lf 1044936275599802424) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 8412490002516081475612) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 9150485886046581620800) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8781695141208057757862) (lf 6124985642184786214924) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 48929945346057) (lf 3252619) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824083) (lf 8634112140179386712092) (lf 12550824083) (lf 12550824083)) (node (lf 1495237412451287052) (lf 8486484170782192386124) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943847) (lf 7674674273965792755724) (lf 16040943847) (lf 16040943847))) (node (node (lf 103914654638221) (lf 963872580610506763) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 7084387492795500675124) (lf 16711622837) (lf 16711622837)) (node (lf 1531272257522401300) (lf 1103483073708097556) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007277) (lf 909808494495481876) (lf 2007277) (lf 2007277)))) (node (node (node (lf 9739988966106397196292) (lf 3440941) (lf 828753596807315494) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 9150404799263056248856) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235375299) (lf 8634031089679745056822) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 5903633718300100444168) (lf 15369789635) (lf 15369789635))) (node (node (lf 29139004465157) (lf 3490133) (lf 1044942872669519940) (lf 29139004465157)) (node (lf 97318390243469) (lf 7084369465202851627036) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 8486466149786613104704) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 6124994649384040972300) (lf 15638257865) (lf 15638257865))) (node (node (lf 88520954929301) (lf 864774695634010119) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759972) (lf 8412535047308448284716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707854109071898132676) (lf 9150611997831264501844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 5903633724897170210836) (lf 974899) (lf 974899))) (node (node (lf 104464343318678) (lf 1035937872303685643) (lf 104464343318678) (lf 104464343318678)) (node (lf 855787295844221098) (lf 7527172400960118521908) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103367511405016791359471638) (lf 1103489671851704356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 7453313350578433622038) (lf 3260675) (lf 3260675)))) (node (node (node (lf 80999653353768227677749252) (lf 3408183) (lf 8560118005998136262698) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 7896107267041817853976) (lf 12416589989) (lf 12416589989)) (node (lf 125907571876035) (lf 8043645209526441345082) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 6789149491433807593480) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 117108525670533) (lf 3277151) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228243499) (lf 7822284264148849655836) (lf 4228243499) (lf 4228243499)) (node (lf 128107132035269) (lf 8412634141893413404744) (lf 128107132035269) (lf 128107132035269)) (node (lf 1630363545429098570) (lf 693631314334793740) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269787) (lf 1116978477548142603) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 7896107278036934131756) (lf 101717107859607) (lf 101717107859607)) (node (lf 1712209) (lf 9150621013826612281444) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 7231844334202947633172) (lf 2040053) (lf 2040053))) (node (node (lf 1335331) (lf 1026940568519524363) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 8412670159695316156468) (lf 1564735) (lf 1564735)) (node (lf 48933972287513) (lf 1103489672657010736) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293453) (lf 7231844337501482516506) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3260687) (lf 7453250302382673575962) (lf 155653)) (node (lf 11476967587) (lf 1117018059967332363) (lf 11476967587) (lf 11476967587)) (node (lf 1432179320012849198) (lf 8486466143189543338036) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 12691900403601495359512) (lf 1103490772705525816) (lf 12691900403601495359512) (lf 12691900403601495359512))) (node (node (lf 112711552966797) (lf 3359035) (lf 8560199070791429079082) (lf 112711552966797)) (node (lf 15637717129) (lf 9150485864056349065240) (lf 15637717129) (lf 15637717129)) (node (lf 125907840344261) (lf 7527172404258653405242) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 7305676339897124077576) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7822230220957885309074) (lf 3391845) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681342992) (lf 8633941003393546321948) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 936859236700815496) (lf 8043735289215570313288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407546245291) (lf 7231844329804901122060) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 10404369013426299748362) (lf 918828887084204043) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9076653869361651925158) (lf 9150485875051465343020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027432137) (lf 1103464381204840456) (lf 14027432137) (lf 14027432137)) (node (lf 8121147495) (lf 6272631656766815633428) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 106663500726404) (lf 3522841) (lf 7453367399271520305184) (lf 106663500726404)) (node (lf 55528894275589) (lf 7084324427007554584600) (lf 55528894275589) (lf 55528894275589)) (node (lf 4362592289) (lf 8412553067204515938358) (lf 4362592289) (lf 4362592289)) (node (lf 1810651) (lf 1103496271203270726) (lf 1810651) (lf 1810651))) (node (node (lf 5435957261) (lf 3342661) (lf 7453376419664914595896) (lf 5435957261)) (node (lf 58827831861283) (lf 8634103130781108699160) (lf 58827831861283) (lf 58827831861283)) (node (lf 56630687899719) (lf 8486529196882861523002) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 7674737322161552801800) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14429905047) (lf 3539307) (lf 14429905047) (lf 14429905047)) (node (lf 3691405347) (lf 8412670146501176623132) (lf 3691405347) (lf 3691405347)) (node (lf 128657491853515) (lf 9150611991234194735176) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906676941) (lf 7453250294686092181516) (lf 15906676941) (lf 15906676941))) (node (node (lf 1279039888305635340) (lf 837769590141796363) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11511308769138242404376) (lf 6863008549512073887796) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14430134467) (lf 1103475376589717516) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 828743701202665492) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 99517413499013) (lf 8486313005409049673752) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294659) (lf 8412616117599299239990) (lf 4765294659) (lf 4765294659)) (node (lf 1802400) (lf 6493884492663606050824) (lf 1802400) (lf 1802400))) (node (node (lf 10403111059) (lf 3490125) (lf 891817185730150462) (lf 10403111059)) (node (lf 1351106279510458404) (lf 7084360458003596869660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933166964805) (lf 8486421113790339317824) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 7231790286609372577804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 31337759285257) (lf 3473785) (lf 31337759285257) (lf 31337759285257)) (node (lf 1387139475112869924) (lf 7379508371979579588652) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121509793849541) (lf 9150621000632472748108) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040927409) (lf 7305793435686459179020) (lf 16040927409) (lf 16040927409))) (node (node (lf 8117288054694580748428) (lf 1116994970222805003) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1531963) (lf 8486340042399976734772) (lf 1531963) (lf 1531963)) (node (lf 1098995421161226388) (lf 1103472078725873686) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1810621) (lf 6051252714582900473878) (lf 1810621) (lf 1810621)))) (node (node (node (lf 10268778629) (lf 3211569) (lf 7674728331454972461094) (lf 10268778629)) (node (lf 126456052375714) (lf 7379562404179991855128) (lf 126456052375714) (lf 126456052375714)) (node (lf 55530505150531) (lf 8412697182392592056374) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442819) (lf 7674521149379438624776) (lf 15772442819) (lf 15772442819))) (node (node (lf 99516071190675) (lf 3178841) (lf 8560226107782356140102) (lf 99516071190675)) (node (lf 6936768500368374268044) (lf 8412535038512355262492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852041) (lf 8634058116775067467840) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016101) (lf 7305586270103599759372) (lf 16712016101) (lf 16712016101))) (node (node (lf 101715094462601) (lf 774704900767711243) (lf 101715094462601) (lf 101715094462601)) (node (lf 1499191) (lf 7379562415175108132908) (lf 1499191) (lf 1499191)) (node (lf 8707854109071898083468) (lf 8486484176279750525014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 5903651739295679725588) (lf 2023669) (lf 2023669))) (node (node (lf 1297071879269580816) (lf 1117004865827602439) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12953559227) (lf 8486403092794760036404) (lf 12953559227) (lf 12953559227)) (node (lf 135254360342678) (lf 1103489671985922086) (lf 135254360342678) (lf 135254360342678)) (node (lf 3547567) (lf 7674728322658879438870) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 7305766421785276301338) (lf 286731)) (node (lf 12013854883) (lf 6346382606463792283672) (lf 12013854883) (lf 12013854883)) (node (lf 12953575607) (lf 8634058110177997701172) (lf 12953575607) (lf 12953575607)) (node (lf 50033349713947) (lf 1103509464403476536) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 112161730035853) (lf 3506491) (lf 8560145030894435418160) (lf 112161730035853)) (node (lf 15637880969) (lf 9150503878454858579992) (lf 15637880969) (lf 15637880969)) (node (lf 125908377247941) (lf 8412616119798322495546) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273482311) (lf 7453313342881852227592) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (node (lf 1369129474381430800) (lf 7896107269240841109532) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1044949476249731208) (lf 9150539933640156676168) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071986469458690250) (lf 8560009903114404757516) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 120409073885339) (lf 819754091852234763) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653868811560468630) (lf 8486457131592242069548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167571) (lf 1103475376321282056) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 6789149498030877360148) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630585349) (lf 3326235) (lf 8560199065293870940192) (lf 4630585349)) (node (lf 11611185315) (lf 8412490000317058220056) (lf 11611185315) (lf 11611185315)) (node (lf 4362477601) (lf 7527136373262611120182) (lf 4362477601) (lf 4362477601)) (node (lf 1810645) (lf 1103512763877933126) (lf 1810645) (lf 1810645))) (node (node (lf 3288604689) (lf 3260743) (lf 8781541992974418231352) (lf 3288604689)) (node (lf 129204227498147) (lf 6641602571436743295004) (lf 129204227498147) (lf 129204227498147)) (node (lf 98531217785703672605851654) (lf 7527172407557188288576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 936823495189987336) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 9150548916650155622428) (lf 12550840499) (lf 12550840499)) (node (lf 44535388921925) (lf 8412670172889455689804) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 8781415867995595816972) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 88521223397517) (lf 981884780365135883) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526455) (lf 7822239241346715402292) (lf 12953526455) (lf 12953526455)) (node (lf 8043744303020015894674) (lf 1103496267310956556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66527500640313) (lf 7453367392674450538516) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 6789167522324991524902) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 7379517368183718068248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 7822338321638029361206) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 5903624711100845686792) (lf 1859683) (lf 1859683))) (node (node (lf 14161240211) (lf 3244369) (lf 7674737355146901635140) (lf 14161240211)) (node (lf 103915728511147) (lf 7896017197248293535772) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729796874311) (lf 8043735284817523802176) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757368004680) (lf 666609716570521612) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 48930482233353) (lf 3219847) (lf 48930482233353) (lf 48930482233353)) (node (lf 1387139475112755220) (lf 8486313016404165951532) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510062301381) (lf 8486466160781729382484) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638077617) (lf 7453376395475658784780) (lf 15638077617) (lf 15638077617))) (node (node (lf 8117414157133615890572) (lf 954868679756480519) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1414164371814629402) (lf 7822284277342989189172) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232775721031) (lf 134700241453078) (lf 52232775721031) (lf 52232775721031)) (node (lf 16510730430) (lf 8560009908611962896406) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 221195) (lf 3375413) (lf 936839987864404006) (lf 221195)) (node (lf 15637733541) (lf 8043645190834743672856) (lf 15637733541) (lf 15637733541)) (node (lf 55531042086981) (lf 9150611981338590085174) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 8559982879317617229832) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 117110136283283) (lf 3359067) (lf 1044949469739286608) (lf 117110136283283)) (node (lf 8707709974640019669132) (lf 7084387479601361141788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135754527523827993837576) (lf 9150611986836148224064) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241481) (lf 6125012663782550487052) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715631349897) (lf 864776894657298443) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638441930775) (lf 8043645201829859950636) (lf 34638441930775) (lf 34638441930775)) (node (lf 7449747535) (lf 9150621006130030886998) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7231817312605183361044) (lf 2023651) (lf 2023651))) (node (node (lf 12953329817) (lf 1026937269984591883) (lf 12953329817) (lf 12953329817)) (node (lf 12953559221) (lf 7896125296833490157620) (lf 12953559221) (lf 12953559221)) (node (lf 48934106603593) (lf 1103509463195516966) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3162391) (lf 1044919782925336602) (lf 548899)) (node (lf 8338730055520019054755) (lf 7379400274593406222360) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 9150611980239078457396) (lf 12819325111) (lf 12819325111)) (node (lf 1558295504352788506) (lf 1103509464806129726) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 647185) (lf 3309887) (lf 882802289893998640) (lf 647185)) (node (lf 1044936279761125512) (lf 8486457120597125791768) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8412670172896167502018) (lf 8412634134196832010298) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273252903) (lf 7231979435594699227144) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10256777027746147745798) (lf 3506535) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953460909) (lf 8633977032190565351452) (lf 12953460909) (lf 12953460909)) (node (lf 58829979639883) (lf 8634040106774604464200) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071985919098699946) (lf 7453223273088327909388) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 981886983818403986) (lf 918833285130780683) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524279136309) (lf 8486466138791496826924) (lf 66524279136309) (lf 66524279136309)) (node (lf 5839151123) (lf 1103490769484300296) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 7453250299084138692628) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 6789167521225479897124) (lf 4630683653)) (node (lf 125905692565667) (lf 6862999526919656341528) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557171377) (lf 8412580088802280210486) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832803997) (lf 134705744511064) (lf 14832803997) (lf 14832803997))) (node (node (lf 1543675923) (lf 3457353) (lf 936849883469054008) (lf 1543675923)) (node (lf 128655344107691) (lf 7527046286976412385308) (lf 128655344107691) (lf 128655344107691)) (node (lf 127008023060679) (lf 8412616123096857378880) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143297191) (lf 5682263784414951669772) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 31338296188951) (lf 3473779) (lf 31338296188951) (lf 31338296188951)) (node (lf 12282388643) (lf 8486529180390187106332) (lf 12282388643) (lf 12282388643)) (node (lf 1495239061920104516) (lf 8486466156383682871372) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040943847) (lf 7231952416195958210572) (lf 16040943847) (lf 16040943847))) (node (node (lf 88521223348365) (lf 900822184887795719) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 8486322028001467220020) (lf 12953526453) (lf 12953526453)) (node (lf 1531272257522516036) (lf 1103472078591655956) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 891794095985967124) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 581639) (lf 3195179) (lf 7305739406784581795878) (lf 581639)) (node (lf 10846928735012479320070) (lf 8412535036313332006936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161600707) (lf 9150503894947532996662) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 666607517547266056) (lf 7181492323) (lf 7181492323))) (node (node (lf 29139004497941) (lf 3391829) (lf 8560199085085080240196) (lf 29139004497941)) (node (lf 130303739125925) (lf 8633886960198017777692) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 9150539929242110165056) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608659657) (lf 5682272791614206427148) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 84628054252200188107210772) (lf 774702701744422923) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447589) (lf 7379517379178834346028) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306155323533) (lf 9150566961834990714964) (lf 130306155323533) (lf 130306155323533)) (node (lf 130857454665904) (lf 8781559983183671934988) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1269911) (lf 1026926274868150283) (lf 1269911) (lf 1269911)) (node (lf 105016045559979) (lf 8486367063997741006900) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641372183) (lf 1103509462792863776) (lf 52232641372183) (lf 52232641372183)) (node (lf 991297) (lf 6789149499130388987926) (lf 991297) (lf 991297)))) (node (node (node (lf 42333143965709) (lf 3506485) (lf 8560081977201117233194) (lf 42333143965709)) (node (lf 12416508041) (lf 9150449835259330035736) (lf 12416508041) (lf 12416508041)) (node (lf 97926681115943859833552900) (lf 7379562422871689527354) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13134550210374361710628) (lf 6272631650169745866760) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 117108257235077) (lf 3490139) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228259887) (lf 9150422815860589019164) (lf 4228259887) (lf 4228259887)) (node (lf 128107132035271) (lf 7822338331533634011208) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016073) (lf 7231817308207136849932) (lf 16712016073) (lf 16712016073))) (node (node (lf 828746454143238280) (lf 1026906483658555403) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407855638) (lf 9150449846254446313516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6375989319) (lf 9150621008329054142554) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763))) (node (node (lf 10805813401) (lf 1026938369496236043) (lf 10805813401) (lf 10805813401)) (node (lf 12685058205) (lf 9150503893848021368884) (lf 12685058205) (lf 12685058205)) (node (lf 48934106505241) (lf 1103490771766001706) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 6493974574551758274586) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3293463) (lf 7305739403486046912544) (lf 1597573)) (node (lf 55528894275619) (lf 8486204919017992585240) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356228145) (lf 7084387493895012302902) (lf 35738356228145) (lf 35738356228145)) (node (lf 120960977617050) (lf 134703328460868) (lf 120960977617050) (lf 120960977617050))) (node (node (lf 9961593105863934033926) (lf 3195205) (lf 7453367412465659838520) (lf 9961593105863934033926)) (node (lf 58827026571307) (lf 9150548914451132366872) (lf 58827026571307) (lf 58827026571307)) (node (lf 8412670172895966150788) (lf 9150539925943575281722) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798918) (lf 7305793433487435923464) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 118207768879251) (lf 3391851) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 8633995046589074866204) (lf 3959857203) (lf 3959857203)) (node (lf 129206375243971) (lf 8634058121173113978952) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726061) (lf 7453232280287582666764) (lf 15906726061) (lf 15906726061))) (node (node (lf 15944730714125) (lf 1026919677798285323) (lf 15944730714125) (lf 15944730714125)) (node (lf 35737953542169) (lf 9150611975841031946284) (lf 35737953542169) (lf 35737953542169)) (node (lf 14698586323) (lf 134699301978120) (lf 14698586323) (lf 14698586323)) (node (lf 2023607) (lf 7010591491709087449108) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11074084997) (lf 3211553) (lf 8560081973902582349860) (lf 11074084997)) (node (lf 15369347237) (lf 7822230218754297856024) (lf 15369347237) (lf 15369347237)) (node (lf 869299194305052832) (lf 7527172402059630149686) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 192420910940238) (lf 5682227753418909384712) (lf 192420910940238) (lf 192420910940238))) (node (node (lf 10134659219) (lf 3375437) (lf 8781695115361749106744) (lf 10134659219)) (node (lf 26941055131685) (lf 8486276978811053899804) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200129735) (lf 7822338327135587500096) (lf 126458200129735) (lf 126458200129735)) (node (lf 9076843046387410583718) (lf 6272559594774731063308) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 48932092846103) (lf 3375481) (lf 48932092846103) (lf 48932092846103)) (node (lf 6863008549520194945170) (lf 9150620974244193681436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1495239061920055308) (lf 9150566957436944203852) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040960233) (lf 828739303156154380) (lf 16040960233) (lf 16040960233))) (node (node (lf 121506840682637) (lf 981886979388424203) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 7379535397975390371892) (lf 12953526425) (lf 12953526425)) (node (lf 117112149942421) (lf 1103486372243030036) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 936830092259754004) (lf 2007261) (lf 2007261)))) (node (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 828753597209968678) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 7084387477402337886232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8338874188302428700867) (lf 9150539923744552026166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 6051207670890045292552) (lf 15369789603) (lf 15369789603))) (node (node (lf 46732801187861) (lf 3539285) (lf 1044942872669569092) (lf 46732801187861)) (node (lf 130304007577765) (lf 7379517370382741323804) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 8634040102376557953088) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908967) (lf 6272568601973985820684) (lf 1908967) (lf 1908967))) (node (node (lf 84122774184073) (lf 864774695634010123) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 8486322023603420708908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117504253868195217548) (lf 8634112170965712289876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 6789077440436839301140) (lf 811091) (lf 811091))) (node (node (lf 1318945) (lf 1117002666804314123) (lf 1318945) (lf 1318945)) (node (lf 855787295844221082) (lf 7822320306140008218676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 103367511432038939215052822) (lf 1103490771363348516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293443) (lf 828744800714293270) (lf 3293443) (lf 3293443)))) (node (node (node (lf 81000833945388945089052676) (lf 3424567) (lf 8560145027595900534826) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 8043681219631762702360) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289283) (lf 8412580091001303466042) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 7231871349203642138632) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 7896071240443822080028) (lf 4228243495) (lf 4228243495)) (node (lf 114912455598217) (lf 8486421118188385828936) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545429098538) (lf 6125039685380314759180) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 32437539397651) (lf 810742494416699403) (lf 32437539397651) (lf 32437539397651)) (node (lf 100617327796375) (lf 8043681230626878980140) (lf 100617327796375) (lf 100617327796375)) (node (lf 12396576851988690042896) (lf 9150639028225121796196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 7305631310497920057364) (lf 2007269) (lf 2007269))) (node (node (lf 2617548835) (lf 1035947767908483083) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244535) (lf 8486457135990288580660) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865689) (lf 134701986283568) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326221) (lf 7305631313796454940698) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 7305739400187512029210) (lf 286725)) (node (lf 12013838499) (lf 1053968763756265483) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405495) (lf 8634040095779488186420) (lf 106115691405495) (lf 106115691405495)) (node (lf 12691900403601361141784) (lf 1103496270263746616) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 94568470126724) (lf 3391803) (lf 1044928579018358826) (lf 94568470126724)) (node (lf 12416589961) (lf 7822338305145354944536) (lf 12416589961) (lf 12416589961)) (node (lf 125908377215173) (lf 7822320309438543102010) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 7453250292487068925960) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7822230218758660702340) (lf 3424613) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369129474381430828) (lf 9150449837458353291292) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8560226109437932765320) (lf 8412670170690432434248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407411962059) (lf 7305631306099873546252) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12550643867) (lf 954857684640038923) (lf 12550643867) (lf 12550643867)) (node (lf 9076653869361651925142) (lf 7822338316140471222316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1712333) (lf 1103469878763061256) (lf 1712333) (lf 1712333)) (node (lf 8121147479) (lf 6493992585651732906004) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 872488965) (lf 3162395) (lf 882793493800976416) (lf 872488965)) (node (lf 10773132750418740527108) (lf 7379472332187444281368) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35737953509409) (lf 8486340043499488362550) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832853205) (lf 134703462678598) (lf 14832853205) (lf 14832853205))) (node (node (lf 2214731785) (lf 3162439) (lf 7674737348549831868472) (lf 2214731785)) (node (lf 90067113590792198824411146) (lf 9150611964845915668504) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687883331) (lf 9150611983537613340730) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 891787498916200456) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 963870386017198226) (lf 3162479) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 3691405331) (lf 8486457122796149047324) (lf 3691405331) (lf 3691405331)) (node (lf 1053962173263995074) (lf 8634112164368642523208) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906676909) (lf 7674611223571009454092) (lf 15906676909) (lf 15906676909))) (node (node (lf 1279038238836817932) (lf 864791188308672519) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288719541) (lf 7084369478396991160372) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134419) (lf 1103483073171226636) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 828743701605318676) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 125906229502117) (lf 8633886957998994522136) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033730115) (lf 8486403093894271664182) (lf 5033730115) (lf 5033730115)) (node (lf 14765654176) (lf 7231754255613330292744) (lf 14765654176) (lf 14765654176))) (node (node (lf 12013723795) (lf 3539277) (lf 8560181067388035842110) (lf 12013723795)) (node (lf 1351104630041640972) (lf 7379508363183486566428) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 57729259987013) (lf 8633995066380284166208) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 7305577262904345001996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 48929945329673) (lf 3506553) (lf 48929945329673) (lf 48929945329673)) (node (lf 1387139475112869908) (lf 7822230229749414133804) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 130305886871749) (lf 9150639015030982262860) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040730801) (lf 7674728317161321299980) (lf 16040730801) (lf 16040730801))) (node (node (lf 8117414157133615939732) (lf 900825483422728199) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576050203) (lf 9150422829054728552500) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002017000365523092) (lf 1103483073842315286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134156258083004) (lf 6789122477532624715798) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 13490135177) (lf 3244337) (lf 882796792335859750) (lf 13490135177)) (node (lf 11879637157) (lf 7527136356769936703512) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 9150566945342316298294) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772442787) (lf 675614716802023432) (lf 15772442787) (lf 15772442787))) (node (node (lf 117108257235091) (lf 3211609) (lf 1044943972181147718) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 8486322014807327686684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 9150566950839874437184) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 7453160222693544607756) (lf 15638241481) (lf 15638241481))) (node (node (lf 88520954912905) (lf 810733698323546123) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772796967) (lf 7527136367765052981292) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465227) (lf 9150566962934502342742) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 6125012668180596998164) (lf 2007267) (lf 2007267))) (node (node (lf 10805813401) (lf 1117004865827602443) (lf 10805813401) (lf 10805813401)) (node (lf 12685107381) (lf 8633977045384704884788) (lf 12685107381) (lf 12685107381)) (node (lf 1108003719927611542) (lf 1103490771497566246) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 882787996242837526) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 855768597501820954) (lf 548875)) (node (lf 15235080355) (lf 6641530511643681980440) (lf 15235080355) (lf 15235080355)) (node (lf 12953575607) (lf 9150566944242804670516) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224275530) (lf 1103512762938409016) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 918828892453707908) (lf 3522875) (lf 7305793455477668479024) (lf 918828892453707908)) (node (lf 828759099600830600) (lf 7896161310237346398232) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111747289221) (lf 8486403096093294919738) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391796839) (lf 7674674271766769500168) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 47830433718291) (lf 3359079) (lf 47830433718291) (lf 47830433718291)) (node (lf 1369129474381414416) (lf 8043681221830785957916) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1663051) (lf 8043744296414825070664) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 6272631652368769122316) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14698111123) (lf 837768490630152203) (lf 14698111123) (lf 14698111123)) (node (lf 1515577) (lf 8634031084182186917932) (lf 1515577) (lf 1515577)) (node (lf 6107603027) (lf 1103478674856214536) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 747678907909849108) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1044923081460219936) (lf 1409392645)) (node (lf 12148056227) (lf 8486276976612030644248) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421881) (lf 7822284278442500816950) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810637) (lf 134704133767248) (lf 1810637) (lf 1810637))) (node (node (lf 5436088337) (lf 3293511) (lf 7674755362948341383224) (lf 5436088337)) (node (lf 129205167038635) (lf 6715389547731715719196) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217821732469624815622) (lf 7822320312737077985344) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526567) (lf 8560226073697495678984) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 31337759301653) (lf 3359091) (lf 31337759301653) (lf 31337759301653)) (node (lf 12148170915) (lf 8412697168098940895260) (lf 12148170915) (lf 12148170915)) (node (lf 44535388921869) (lf 8486457149184428113996) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 7453277316283856453644) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 86322065875085) (lf 1026920777309929483) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288719513) (lf 7896026217641687826484) (lf 106115288719513) (lf 106115288719513)) (node (lf 1744981) (lf 134699570364428) (lf 1744981) (lf 1744981)) (node (lf 13872496543862660726840) (lf 7674728321559367811092) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 73735) (lf 3309863) (lf 6789194543922755797030) (lf 73735)) (node (lf 1368103) (lf 7527091320773662916632) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 8412634131997808754742) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 6789068426640514777096) (lf 6913040483) (lf 6913040483))) (node (node (lf 7748434236364146507923) (lf 3260753) (lf 891820484265033796) (lf 7748434236364146507923)) (node (lf 97318390292621) (lf 8043591149838238384156) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 8412670166292385923136) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598295112) (lf 666609716973174796) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 48932092911641) (lf 3416479) (lf 48932092911641) (lf 48932092911641)) (node (lf 101716973740181) (lf 8633886968994110799916) (lf 101716973740181) (lf 101716973740181)) (node (lf 130306155323589) (lf 8634040113371674230868) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857723298000) (lf 891789697939456012) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1319067) (lf 954868679756480523) (lf 1319067) (lf 1319067)) (node (lf 1414164371814563866) (lf 7896071253637961613364) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 65427317923927) (lf 134700241502230) (lf 65427317923927) (lf 65427317923927)) (node (lf 2015422) (lf 6272631657866327261206) (lf 2015422) (lf 2015422)))) (node (node (node (lf 352267) (lf 3391797) (lf 1044926379995103270) (lf 352267)) (node (lf 12416589991) (lf 8412580072309605793816) (lf 12416589991) (lf 12416589991)) (node (lf 97926090784102505085681668) (lf 8634112154473037873206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 6789122469836043321352) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 99516339658901) (lf 3391835) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488437388) (lf 7379535384781250838556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912455614661) (lf 8634112159970596012096) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016073) (lf 6272586616372495335436) (lf 16712016073) (lf 16712016073))) (node (node (lf 6789122479188201341064) (lf 954848888546885643) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772698647) (lf 8412580083304722071596) (lf 31339772698647) (lf 31339772698647)) (node (lf 5302214727) (lf 9150639020528540401750) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7305604288900155785236) (lf 2023635) (lf 2023635))) (node (node (lf 1319065) (lf 1035944469373550603) (lf 1319065) (lf 1319065)) (node (lf 12953559213) (lf 8043699249423435006004) (lf 12953559213) (lf 12953559213)) (node (lf 66526426882133) (lf 1103512761730449446) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293449) (lf 909809594007109654) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 6789149504627947126816) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7822122132363240767512) (lf 1351717) (lf 1351717)) (node (lf 1564859) (lf 8634112153373526245428) (lf 1564859) (lf 1564859)) (node (lf 121510733373595) (lf 1103490773510832196) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 385035) (lf 3350935) (lf 1044931877553242160) (lf 385035)) (node (lf 1044936280432230536) (lf 9150539907251877609496) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 7822338331541218279556) (lf 8486421110491804434490) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808365607) (lf 7305766411889671651336) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10256777044238889312262) (lf 3228009) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1581233) (lf 9150485866255372320796) (lf 1581233) (lf 1581233)) (node (lf 99739700883462732043010058) (lf 9150548940839411433544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941739) (lf 738667310608580620) (lf 1941739) (lf 1941739))) (node (node (lf 1286173) (lf 954862082686615563) (lf 1286173) (lf 1286173)) (node (lf 35737953558553) (lf 9150548925446248644652) (lf 35737953558553) (lf 35737953558553)) (node (lf 6107586627) (lf 1103492968507588616) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 765693306419363860) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 765702102512386084) (lf 4630814725)) (node (lf 125906229436579) (lf 7084360455804573614104) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171361) (lf 8486367065097252634678) (lf 106115557171361) (lf 106115557171361)) (node (lf 14832738461) (lf 134706147213400) (lf 14832738461) (lf 14832738461))) (node (node (lf 1812111379) (lf 3490121) (lf 8560226100085774745656) (lf 1812111379)) (node (lf 1053944578930204834) (lf 7822194192156302082076) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117661167575234) (lf 8486403099391829803072) (lf 117661167575234) (lf 117661167575234)) (node (lf 9076870068535266394310) (lf 5903624713299868942348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 48930482233367) (lf 3506547) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388627) (lf 8634103132980131954716) (lf 12282388627) (lf 12282388627)) (node (lf 12248998395249496195084) (lf 9150548943038434689100) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958123) (lf 7305739392490930634764) (lf 1958123) (lf 1958123))) (node (node (lf 103914654638229) (lf 900822184887795723) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288703129) (lf 8633895980591412068404) (lf 106115288703129) (lf 106115288703129)) (node (lf 1531272257522515988) (lf 1103475377126588436) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1121531563521933496) (lf 8560181044298291658772) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1122313) (lf 3309867) (lf 7453313359374526644262) (lf 1122313)) (node (lf 10847144907794593103878) (lf 8486322012608304431128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235342531) (lf 7896161326730020814902) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 666607517949919240) (lf 15504023779) (lf 15504023779))) (node (node (lf 46731190542357) (lf 3424597) (lf 936856480538820676) (lf 46731190542357)) (node (lf 103915460059277) (lf 9150395794262824747036) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933703852101) (lf 8043744292016778559552) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257893) (lf 5903633720499123699724) (lf 15638257893) (lf 15638257893))) (node (node (lf 84628054252200188107210760) (lf 819738698689216523) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916265447573) (lf 7527091331768779194412) (lf 103916265447573) (lf 103916265447573)) (node (lf 121509793800333) (lf 8486529211176512684116) (lf 121509793800333) (lf 121509793800333)) (node (lf 129757943038128) (lf 8560226075896518934540) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1564827) (lf 1035933474257109003) (lf 1564827) (lf 1564827)) (node (lf 105016045559963) (lf 8633941016587685855284) (lf 105016045559963) (lf 105016045559963)) (node (lf 65427317907479) (lf 1103473179177041956) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 747680007421476886) (lf 3195139) (lf 3195139)))) (node (node (node (lf 42333143932933) (lf 3522869) (lf 7305739408983605051434) (lf 42333143932933)) (node (lf 15637880999) (lf 7527172385566955733016) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115943860034904068) (lf 7822284280641524072506) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603336999258325028) (lf 6493992579054663139336) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 117110136316053) (lf 3539291) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 7379562406379015110684) (lf 7449485359) (lf 7449485359)) (node (lf 114912455614601) (lf 7896125307828606435400) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 7305604284502109274124) (lf 1925227) (lf 1925227))) (node (node (lf 828750302635278472) (lf 1035913683047514123) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93696104703966975552176150) (lf 7527172396562072010796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7449731143) (lf 9150639022727563657306) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 6789122476433113088020) (lf 1728691) (lf 1728691))) (node (node (lf 12953329821) (lf 1035945568885194763) (lf 12953329821) (lf 12953329821)) (node (lf 12684992669) (lf 7896161325630509187124) (lf 12684992669) (lf 12684992669)) (node (lf 66526426882073) (lf 1103509463463952426) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 6789122479731647971354) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3326231) (lf 7453313356075991760928) (lf 1335443)) (node (lf 29140078338053) (lf 9150287705672744402968) (lf 29140078338053) (lf 29140078338053)) (node (lf 35738356228129) (lf 7379535399074901999670) (lf 35738356228129) (lf 35738356228129)) (node (lf 120960977551514) (lf 134703328510020) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 1140957193) (lf 3227973) (lf 7674728341350577111096) (lf 1140957193)) (node (lf 58826892337187) (lf 8412697165899917639704) (lf 58826892337187) (lf 58826892337187)) (node (lf 8412670172896167501956) (lf 9150548933142830039098) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108203214782563847118798886) (lf 7674728314962298044424) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12282175639) (lf 3441003) (lf 12282175639) (lf 12282175639)) (node (lf 3557187619) (lf 9150503880653881835548) (lf 3557187619) (lf 3557187619)) (node (lf 129207314784459) (lf 9150566955237920948296) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941733) (lf 6789167508031340363788) (lf 1941733) (lf 1941733))) (node (node (lf 18143888187405) (lf 1035926877187244043) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524816023605) (lf 8634112148975479734316) (lf 66524816023605) (lf 66524816023605)) (node (lf 14295916739) (lf 1103509461182251016) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7231952420594004721684) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 3244321) (lf 7305739405685070168100) (lf 13221568645)) (node (lf 12148056197) (lf 7896017195049270280216) (lf 12148056197) (lf 12148056197)) (node (lf 869299194036617376) (lf 7822320307239519846454) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 192420910907470) (lf 5903588682303826657288) (lf 192420910907470) (lf 192420910907470))) (node (node (lf 10403094675) (lf 3391821) (lf 7305793463174249873470) (lf 10403094675)) (node (lf 26941055131661) (lf 8633850931400998748188) (lf 26941055131661) (lf 26941055131661)) (node (lf 126458200121538) (lf 7896125303430559924288) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266164902) (lf 6493920523659648335884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 18143619751945) (lf 3408249) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 9150638988642703196188) (lf 1482805) (lf 1482805)) (node (lf 114912724082885) (lf 8486529206778466173004) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960209) (lf 8560117989505461846028) (lf 16040960209) (lf 16040960209))) (node (node (lf 103914386137229) (lf 1026922976333217803) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 7527109350565335220276) (lf 16711688377) (lf 16711688377)) (node (lf 121510330671253) (lf 1103489670777962516) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007229) (lf 81370169409556) (lf 2007229) (lf 2007229)))) (node (node (node (lf 9740205138888510980100) (lf 3506477) (lf 8560118003799113007142) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 7379535382582227583000) (lf 12282290339) (lf 12282290339)) (node (lf 1613893) (lf 8486466144289054965814) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 6789077433839769534472) (lf 15772475619) (lf 15772475619))) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 7674755370644922777670) (lf 83418980732527781374738436)) (node (lf 130304007577741) (lf 7527091322972686172188) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166948361) (lf 9150548936441364922432) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915977) (lf 6493929530858903093260) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 101715094462613) (lf 954846689523597323) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002839869819446395028) (lf 9150404810258172526636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707800064226900869260) (lf 9150621005030519259220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 7231799298206673846292) (lf 811059) (lf 811059))) (node (node (lf 18143888220177) (lf 1026932871938015243) (lf 18143888220177) (lf 18143888220177)) (node (lf 855787295844155546) (lf 7896107282434980642868) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 118211661586583) (lf 134701180977188) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 8560117995003019984918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017446539126980612) (lf 3522871) (lf 7305793452179133595690) (lf 81000834017446539126980612)) (node (lf 15637815461) (lf 8412616101106624823320) (lf 15637815461) (lf 15637815461)) (node (lf 125907840311491) (lf 8486367067296275890234) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 7305658325498614562824) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 117110136283269) (lf 3342687) (lf 117110136283269) (lf 117110136283269)) (node (lf 7449468967) (lf 8043645193033766928412) (lf 7449468967) (lf 7449468967)) (node (lf 128106595131529) (lf 8633995070778330677320) (lf 128106595131529) (lf 128106595131529)) (node (lf 1630363545428901930) (lf 6493974566855176880140) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 50031738724379) (lf 819749693805658123) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 8412616112101741101100) (lf 105015642742935) (lf 105015642742935)) (node (lf 12396576851988690042896) (lf 9150639029324633423974) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007253) (lf 720657310145576980) (lf 2007253) (lf 2007253))) (node (node (lf 2885984291) (lf 1117012562409111563) (lf 2885984291) (lf 2885984291)) (node (lf 35738356211759) (lf 8634031088580233429044) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426767385) (lf 134701986332720) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 720660608680460314) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p37395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243a44bc897123123fe44b88fe91d7225c47548d1912e2342452c897114923f647e892a910723f444148fb925223ea474c92911d122064948880908324a442047d7929a1f5a44ec94d11391d8e49c8762925f24dc3b14809926a1d8a3f0c92f0ec502ee40480ba802f1f8400b47dd8fba005a3edc7db002d1f663ec80168faf1f5c00b52238172044e02881128dbf1e4c36f517587ce45d28a1c04722851a0e3be868286bf1e041af43618f020d823d8c77b0f61170e3bf85c28d031df434046898efa1a22342c77d0d091a1e3be86868b931dfc2e445c58efe17122e0c77f0b81171e3bf85c686bb1e041ae43638f020d8a1adc78106b51ede3bd87b68db31e4c36c42098f020822910c453096d487e0a681e2a43b1994012489192962244201521b8e361f1a90cc2c7242f21cc42ec92d10b9485632c8712838b0fbc17341c3838a1f140e152138f2a1ec2185c2f5015a0c2a908c7290ab54766029837123b10c2e210830aa41f1cdc3e8520da35a225647e8894a32f02a409c9196a4171f1421c518d8b0a156a413c94b104d213e17980a3231a0afc427520980421272885c0230939201601f910a84af014c12b409d900a02728d2c05306e24692903c04f234148162c492038de61d5a900c8a70fcd47fe1d88384a3fb13d435584bca34b469404e51fb915222ee4a688ba8fff013c04e87ff12961f9c02f8007231d469e04e91a7022947e626d857ca3eb01b48fa51f786e2465a8fac0b906e247028f9c02700fd47c604e87ff12961f9c02f51ef809e04cc08a51ed8fd623328f5c2bd060947a63ff809ca3a70c5c21e518fa31e095a498c94f12621d8a427c07b23a6213a8f2c04f23c9479e3f5886680c7013c03151e58056016a8f1c133014e0bcc8cb51e188420c328cbc04f235a23f442782550022001c8cb51ad809e1fbc40e91aca34b469412d48939252224a8efc8191055200600b809d10021f5a44fc93b113d22c644b88b0a2fb45f48e3511b813a160488d87fea3bb1f5463e51db8fd61fda8ecc0b902250a9e1e382a6910f253c44351d787f646fa8eac8d1112e1ff242bc85723a723f43fd51bb85b646ea477c94f11dd25064a18940900f201c04e48d5929e23528e8c31d068d473e18e83cca39b0eb421c51cb83ee10f28e4c5870ea5471e18e8344a38b05fc8dfc31d237d214e4a58852909724ec42551c3907e1fae49d87eaa383014404e91a7023146fe1a29177079922164a88884a25f00ec89747f5929a1fd28c4d189061146f633991638ec6458c48151bb8086021a42ac94d10a946968d2884aa37307dc22051af80a646ba3f9c09d00fa1ffc4a587f2a36f028c1618308a36b00e404351b3807200ec0e5480390060272455c93b115546c642788fd115d46be1008256a35b016c0028112a35701ec18288658fea253443251a9a34e0272435c86b0139206649d8818a31702b4213918aa34f20648d2c93b100521ae402912b02251f7e3ef886aa34706d48c24815929620528d0c05b230f02748c387e6a32713bc24c4847a326211a8cfc427060946764a5884690532534414519b840a0ae2453c94b114d20064a68800a33320ec0f1481b903624a442651978226016c8cac8152327252c3f3480d929a20328b1c951125d43d687a9163123d46463ef884e923b253c48e518f909e02743ef8806a31b080412a518b860a462604e8863230f252c3ff51858082021a89ec2412279460e39c87cc90ff1dfc24186330b811f963f2887ea2ef45dc44246df8ef61b7c3d8518182fe068a8bfc34722fb24fc437c94f10dd45ee3c0832b06b945e6103802490f3254443c517792a221b28bac77f065a03dc1ae51738b1e16da8b8c11106e9459e3bd879122cd24ce499876291db20cc46bc94311ad208e4768951105d1ece3bd86f10f651f8e3f18822877f0efc3da516f91ea2404446516d91a645ae4a888ec8db31dec36c51698ef6459e37887b08ddf1dec37787b0a2cb1d8c4789163928624ca8b0c8d311bf254446f46d98db21ec28afc3dd07be0ce4159515d868e456e4198871928621c28acc01f004219a28abc3f10f8d45562f691538b1a16d28a8c0190042125a8a7cf49058642528a6c3e1229708141595149840a0b44158514788160f728a2c1d30871450e1a980c1020100062b48000a283114c290513f88a614a289ec781076a0fb41ad513ba2763ab42668ea6a27744cc75784d11d4944e61f483e0a26f252c448513587de1f1a899c4e309963aa2898c4b90f3e12da897c16700d144b6456912b9252206a354c4b90d471a8c354877884130f9c196835a840f081c10487788bc71e7c25c85e2a2531ec43c98795097d449e06185aca24b18bc2b040098eda1dcc2f240018012000426684ab223b44742bf5123972e0fa464f512182b602f4081511f8c5e15923dcc77b0f711ed63bd87910f694476453911b9296232288cc233004917a62f4876f0bc5445e32087c6a22b1e041208688a22717942f1879f222144262269108a22313bc887c44b0971443627b84b8a21713f403451098a7e1482883c4f7096d08de12582370049441631b83f70f8d440e31b87c6a2031c1415a50ff84160ac287ec93f120b253c48250fb8c5e1f1a87cc5130c2943de35a90eea1eb19443b150f38b3e168401250f186460ff41e550ef84160992275c4a509d5) (ReplayFast.packedGroup 6 0x127e38f8756892b125400e849ea617113424b53098f621db4341530786364c1643b8344a60723cc461853aa603189c2ce85c2a5ff147c90a52fd91aa2414338875d0b694bee2ce85c6848f091c1b052f98dce1a0297bc24106bd4bd618b8750a5e7166c2e252f1890e1722977c5890c954bb63b986830d02012c2278496a5d7166c2e152e987da1f1a973c32b06bd4b961f6835ca5c7246442c52df891a1a1a3d1d17723a1048e3d18123070d4b5e2bd8642a5ab196438652cd83ee10ea964c6290a3e186a95bc62b140d2826033850c940f063430e4a018cba00924fec06d00e24abc2c788f111ae16da4fbc317088127be44e88ca93c303ec2e349518cba25424edc59d0c3514de4ed853711ee223c3e587d10f22280450449db8a6e23cc48d92b693830fa43e3453780da01c429b858b138218544fe49c18a6e1dbc3e587370f9e4b542d489890c3e148c2c381d30c8d26263b7899e92ef062430e453792ee27bc96a807100d64b5c4fe861d131215ec2c4858713b6278423385371182235c8aa89f713631e6c4cfc1d70f9d262696a92d713fa18740e7864692ef25dc3e792d503ae187496b89fc92ef1e44504879d13621dc496a898912ee270495b87d10c86267c45e888514031f5496649c1a5aa248c462899f124a20e4036806b25b6191a4cfc07100d615ec2c3853913c126263bf806b00de4b7c4e087c70e3e1c8c5038a011312249443082c7042e08844cf89d781fa0d824e0c3f107d64b244eb83fd13814b7e3bf92dea5c303c42e152df9116246c50387c707e21f544eb52dd81ba069a96dc1dd03494b6643082c6a5af4b540368071255e18544f7858b0b2227dc3cd85e10c8644442e052d580da01c4312862d13fa4abc4f752d3862a10f2966d2cd13ad4b46442882ea59f0abc38752cd80da01bc1fd83cf08162702965c2af07b54b26036806f07d60f3c4e052c7918623ca962c3150ea54b0e39b87caa5830c741e852bf80e201bc95c52bd9282247a95dc31108714ade038806f256d281e038806f0e3e1c5c5008a072573194438052b78e561bfc39b8a06a56b077432552b38e4644d2958c0fd0b854abe2c78614915f014c45788ab2322200c0068256a55b011404452ab8a4a14a4226911ea5531fd445452a788921354256920100bd4a9601680a909c2017a951c65f0e194a8617a8421100e2254200529f8c62073294ecf550d363d3294dc03901114a663948562a52f0db408952958e8a0a52931c07b24c6078a90ec371022548562d186250c3543a638c9214a1c3174408c50df8cce4872358c6b10ad615d486f46b1a1d215a487046ad8042030406184bf0d5a1ac43bc52938f861d3a948c6350f8d115e22b84550ef14a3e1fa835aa51b18bc2ad528b908e095a8ecc37123b2206c12a52898aa606f40445271837a06ec938528791f618fa942d1e1092d4a0e2cd85c0a4630b7c918528183fa47944238254a36346c412c527f86560d6a93ec4f1097110d621a87c6a4f71e6c3e75267a4ce1fc293cc71b0e25466640a9198a4ef196434052758e2e1cdc388527389ee01a2938c74b0f8d49be04f802700b549b63048184a4d7040c08580c106b549a622284aaa4cf23442c0526583c601f4931c7f5107949868f0849aa4bf0dbc91151b1a36212c292ec80f0fed496e0319259a3da15f292bd1c303c5495618e83caa4a714cc03e52519e9a1a547a947db822a44ac3ed524f8e921f1a33fc67f0f8d49362258496a497008c24c52498ef61f1a923c7c30ead491640a880aa487223c3b15241803e093291fc5b301bd48f61428756a3bf04548ef8182a477112c25f52398c661f1a91bc207049948d63f5805ea4671f8443652318aaa022a174c5890ead0b9617487c305c948be061887ea45b16143ab42e180860b84915c1bb010d48a639087c6a44f15ec3ab52258fd6018a909c7e50ec547e62a8808aa3eb112c24d51f38ff61f7c18451e9837606f43e351e188a2113c3bc51ab80b64654911518f8ada15fa89dc79b0f9544ce43c886c9297028c01882c3129544a62c784670b69254632d8024929f04cc911438b8fbe0c321c1c3830ee20e2a4a6d1b1095922464488862874b1eb41d2494b80d646aa427c06b109d250e029918e8bc7178c2f242a780de0a9a49dc0ab23f124e62b58580926f0bd48f0493585fa47d2000c0b1000124ce3bd9128925b1b0c89d492b80d647ca494c4e52265017e027805e80b7013c02d4061809e018202ec04f00b90606036818084ab014c12a407f80d601fa0c1c06d030506160368184895f015425744ad80aa12b203dc06b00f5146603885188957015425544b380aa12ca258c05509610966029825884bb014c12e425b80a6096a08cc051023104560288114822f014408b451780e2145a03ec06b00f90aa603782a88a3701c428d49278ef6484a490c943126521f64a1887c920f250c48340bb929e02ea45fc94f117d20c64a788308fb324ec3ec49179276245a422c93b1089203e49d880e9203252c8f448b99296249a44cc94b1171223e44c888e90ef226443b48619132218241cc8991071209644c882491eb240447a48e39202238a46dc90111b5231648088c4916f240445b4837920220da48dc92d1241244e4968912918724b446148b5925a22d2484c92d12111f864a887e09233254448d490f92a2)) (q (ReplayFast.packedGroup 6 0x524e2708e16a923029c02d548f833e028403e548d805e067406f548b901e20aaa44c76f0b853bde01780a11ded521e34094858ee6171a732c4c31cc951462669450a3c70dc48f15483858601fa7afcf5f02663deaa40c1fd04a951fe15090f0a8fb237443b834c9d133a2474584df21353a2626984c51d1151ee05482f31202469c3f3800500b551e626884dd1d3951de26790b4a8eb13948535473a8e6433c27490d0a8e7137c27090e6a8e3132426a84d321b551be71284db1c2d51b626984cf09aa43b2a35c201128551a6110834d28cf4e1433c51af85f246baa32c73b2545518e75484c51d45518639187c6a8bf366c2688d94a8bb1e443d8545b826e0792a2cc7390d81515ea2b84e509ce439aa2bd0e309d24392a2ac7af0fc224f2a29c8ad115644ac401800b022951462638e9ea4bb1dcc3b685e6a2071e0488146bf85fa47da35dc6bf0eda1aea7fec63325d53c1e39491349def067c92e475b8eb63ff40ce8f068eb7067c0cc8ef68bb31d843ad85d8a71f1df49c7544f82663d82a26c37105fa46a2a25c729010a1592a0fc1fd283d145e22485169cd70a243a94e3d9c7a393471d819b1c9538f671e8e3f033a39aa71ec19f033238f292ec07d24ba037aa24c7210e2e148aa1fd43f1d151e5e1d98796a85b0faca165447805a01742389445913a1fa2a21c64f0ce151061f78315088150fe26784db21354aa6954807ca87b1c9c3e3543ba4660d12a1cd305264d50de44e846ea86b0f043da54339cb604f47375431826a3922a17c12b1cbd1ede3db814b026604fc7ae47b78f6e3ddc09c8f5a8f6f04b40a28fc68233097440d81188f2f1e5c3db542d8c5606340e3542b90de0d1aa14c3e70f8d440e1fa9102a84f102c1f2843ca84b18ac3e3542381b2474443a88db26e950869b591d08e171c2438586b6a83f0bcc4a1541d8666506e1f483dca833111426284aaa82f07f4a0ac2ff04ad504e08381010c6a170291ac57d246a2332a08c03900d1171600e802321e61712a07ca1f14260e7c507540d8a92502e2268520a8131e743e65407883a0c32a02c3eb220510161808404a80702e408c540180a2201a9ffc45b0ef14ff616793fb84160aca383c70727f3116c29153a18c8a07449d053f783d64f4a9fac91b0df54fce48d88f2a7e32464436532d87ca4cb29f7c50f0df519b643688770fc2252433687aea7db4fb49f78a1b01b22c929f7c0d501ba2a4a9f6ca4315a2035c5fd4a23944601e450853eb94ae1b1452a53e991ea18429f3c6510caa34fa9f2c82303494ed603c93b4a7c70f943e353e18e724f7e3cc87caa7bb12fc28453db8b3e12623d9c79707661eca1a4c46b0b76236446e890910ee19dc3af8348a7b311ac9ebc6510ce14f563ac875b26dd4f4e318864687570eac99753d18f3a103c3e753cf88d21b2c33853cd8b3a073c30e51cb8f86472a9e5c46b25f94f263e187c10392071c020808aa78f147c2b153c58d8e193c338853527872314485530b8d061a04025930aa783230c29e53118ca24c4437d53bf8ca24ef648189190df54eee1fb8729010a0baa9dcc47b091600929dbc3b900ce05d29dac1a911da16e2904c01924114ece022808ea76339ec82984c920a94ebe82690570df241829d6c6510ce64c16982890ca5174a2c02f53ab80ce0a629d4c0d726e94e9e32f873b0e294e961fd91838f32460a774c90711113b8e9d28ee90a5a3b8a9d2c52f0a623f929d1c44910014e862cd879b0bc94e7e0fc8440a73b160c325539b8e561f429ccc51320f14e5e2369395925e4e4e46d85b4a723236c497538f8e3e1f1a9c6c6370ac14e2e39a8750a7133ddc7b4819b1d814e1e3399385921221ca9c1c31b01aa0d1a9c0c31b068d4dfe31692eaa6fb1cc447e8806a6f70fec21e53798ca219ca9bbc2a10df9183e289860ea2e31e3c8b853758b1a17c42db5161a2c216da9b9c65105424dc62898700a6df16dc9b6c34726d721dc46e536985420f4437e93679236222a9b2c9090ce14d8648d86fca54f15bc9534f0383f20ef49b24ef39de64d847bc819d1e054ba6443887a9ff307e43224ef39de63fe2899c78125d10dd63c48323072a0d1c8998374a6cb44ec32486450e8e4d8e3e284409ed71cdc3a94ef39ed6067c77953618332066c761535f833a3c2a9aec04501154d6e10882130ef14d663bc821307c1146e04583f7011112ce2b78449096647ec28d527d889649f29abc0b9234d4d5629185290c52042a9a9c0710ae224029a8c2fd1005089e0fe8226a69f03cc1b1534d859e022a9a5c62f0a8e1f1a9a4c20505614d1e79f802f1f514d1601e8068a56318c42cd92b0a687194433b53418a5e14b47624c6b8c9e1954635533f9d9a04ec75943798c0a23ac3f8437386e61d6c1bc533d8d6a099299dc6f90a314ce605c8180a3e7029401891f2a66f1c7c340523f806a48fa99ac0b501723ad2999c5550e46022a8d3c051234d4cc60258024a3e714bc16191f300fd46a68d48116a65f0cac1fa835c85bf0b7c045532d880e0ccc1ed532b83f24ca63168644a64f193c33951bd8c9e46f2992c6310c894c8e07b83b706b94c8631687c6a63f18b42e0410b8b461872082c10b0032041298ec8ed034d4c6e3b98680a633167443f53178b3a170298ac7170f8d4c4e22984b8a62319c4987c907123d4c361a5875f0ced) (q (ReplayFast.packedGroup 6 0x4b5c29a55558e56554e1fd87d0aaa30a64aa7d29b05dd55362268522aa97195c3688682aa9318944e046178816501c3e786172a8f1dc43c95545882a550e3ce87ceaa830c4c3ab553f88da454aa9ec4530a4553a6a7487ce88270ccc20983daa5a70fbc969553b8e861f2a411c823255d54e6319853f0b82167c2ce8528aa6f07442f455358f361de2a99d1d1068e0c6c612553186261d4aa8cc3ef2a3154be1668752aa5b03ac0124983804a04044c1552b889a17024f0c633091e2782a94c91f120e4f5aa93c1cf0c8945be8b783d0a95f18bca5747958f2a45a2a92c4170f9d548e3ea8bd6aa43008400e8106aa3f246c95c551d873e0e5461a551b81a20d1aa8cc31105dd545e2d28024aa2b16e4a89c8db121554463cc86c0aa1f116c2268680aa1b0ae410982050d05542e15c80230a5154263b9876d0bc1541e22f8680aa0b07541c3530f927e21bc46a83470ec216da893d1270ef1169e2d38778925b194498793d8925324b4494516d8b1e4abc8b685b4aa07037406c8a12aa0321c4478482390464b72a7fc7650f8d45de9609177238d4c3e9878700a9fb19543c587e0a9f7248448f8700a9ef11ac8aa54f587224e02a77c3952701533e490891ea95f161c32151a980a246a2a4ec88f07a1523e1ca8c38a91b51f42dd4f798dd21a227bacf75083a3de2a41c7910f9d51ce05f8108a8e31ba434154578de60bea9bdc1dd26f551463be87c6a897073c21e54078f8e1d943e75235815648d2931c0a124c5213e029884ea2c31e1c8b053cd85ea501a9e2c46927894d460299350a43f029c90f463f8ad618fa8cfc0ad233d476617e91d8a32f0bcc8cb53c78f0e533a991c57b28ad4b5638e94aea4a702dca46522d8062520a880c4d528a14016a3894729f2b18a49e34f558c5a4f327a6c0a524a50bee390922c854f0bec1534939815e24e249bc0ad126d3d06017948e9e4f18dca254f0987da4c8a495c09f12551e4e1f2914687b31c6496a43ab81de0eaa0c4c7170f2606241ec44058ede1f3a1ecc07100d61c8c0378f2507b2008c15943d980d601c47848f4d0e4601bc79289a11e4e01ac03780711e4a1c8c9fd949d00da3be41ec8f551e5a3d4c3499417056a07540eb884d078a3b9c7a0889306e21012796c6dd0de612e2784c06b00de01c4792872327f626847848f27a2963c52784c4a1293a01c403583d9253a14dc36e86ba87b31c7c391806d00d601c477c806f1e4a1f0c3a0910107b2073c78449858a4a148c2ce8983889a171a0c4c79300de01ac03687c11342261429587231306281c77781890a493c86a7689be940f1494291802308b2281c15b49838f2626844c2852b0f861f043dd806b00de3e544c1873f249e3cb4795852308a63c8c34893df0a6d260e4d089850a5653d43c989a10e46261429589829e1f0a1c1468754930701ac0378f2700da3bbc38f89a10f8214942918619004600842268453049a3c847918f0f0986260ca7786f300ce3cac080866f1d7a171c9f6498393b208844c14f9593421c8c4c2852b0566008c2914e8787b218723c9c9a129ee1c8c4c2852b0116010401c808d032e0244001806d00e201bc3c990051d0e3e540d6901b027e495c02d54f99082078aa7bc9a1130a14ac391808b29eb007429154f3831a53c630e877707c153be3798506a9db01b403792c0a9d71f043214f2f8086022a784c07100d63d047978f09087a1084a7589808f2714ac045801b05651b4e3c986d2a9d708844ea54e98ee20f6a971c221058d4b660fb93d28da71b4c3d849858e3e261439089de930b1c844c249e3a57e088496c8924930b1c8c035806f130a1c5c11089e3058e4b8c95f54e787821ee29bac0d926e91b8637087b893431c5c4d0871f133a4afc49188c500e201ac39089950a761c8c4be806f124a2184a73866f058d539e38f899d0e2e268495f891f120e194439089950ce2248c47a87c100da01c422f846d132e17042c5859d0c2a266aa72c40f2811538e1fd9408a9c3126c7fe8498a9bf0dbca4054dd8cb21c6434154dba32a0172a6cc32d07ce0f72257c445095d535e15e830aa9ab1e6c2d185e0a9a7011c08451618b1a533c2f79160a9a311b49a154cf8bde16342ed535f81ba28e42fc8a489fff285c50a85f9143d3bee77d935f1ffd533631685c2a99705247245457899e525a496d45712595326a648bc907422992a64c39f074628e2494d4571d5e24a4758546d97c6341c06e8b10a8af51b4a2b54c79abe11b46a254c58d2a0964426912b022d530e0fe82fd04a9530601d80bd02ba040aa5fc59d0c39198e3318024a97b112c25b54bb8d4a12e2a5cc70926a952460a59490a96f00dc26c866f08e152d638d86650a3a1c32a59c63128c30fdca3054b184060992a57c2af05cd52b67cc8e4f04fa3e2288ec045010d3d8672a81391ec127be26b8533014a15a422289ef223a5062a55c8cd0af927be26b8533006602942f8846f13de15f2a54c03f09fe01a2a0ac69b2829529e31985c6a94b06b404454a38b1e16d2a50c2170cf152561449494a2930f548a4549f815a469aa4ec06b00e23c7277dc19f03323beaa4dc5d50229526629f910912974c0424b4227858607f4179894b2932106c3fb88451096089c12a833f06ca0f0aa4cc2c300f5525ea4b84db09c24392a4bd0cd09ce4342a4ac27b0d05) (ReplayFast.packedGroup 6 0x113429343d3ab5e1494ad7952b07a5571639189c0aa5718cc29484592a55570e03c915ca62f189c98b55c1891a1702adfcb9919ce2ae463355bd8caa35eaaddc59f0a5156e615983e0ab6f0e541d08a54ab6b1dfc390863327c556ce27184dd09a24332ad8c77507b556be1e995ad8b3a189c0c8861cab3f21c4483834b2b3e19daad0c4691a51457618d80d5072645740d34925924a248c41c88c52b4143f687e87aeab57189c2ce85c126021134ad4c0490931569e32e82310d05569638f86570da21a02ad1c39116bd2d665ac9342ab4301e429d81a72b3f117c06885c6ab3b189c2ce804b008e171aac7c7d519a5558e38f9562a58b1c8c962557b86660f8aab7c31305dd0f4e1e9958f2af655ba9c9d39327ad566e2c6959988d64f649c9d3931215565e23693c2ab2b163cac9c58d1acd56461ce8a30ab1f0f4c292558b88da45b2ac4c0d90b6d5616025849aa5fb11b497e558380ce142aabdc5870a4955be3178642aad701e40d455578eca1d9c35b55498faa2da46678cd1185e0884362831b072a50e2a6ac5d51d9d0f4e1e987c1244d4f9e2c48648a6db4db42dd53c381ba55649a153bdaa92242a9c3c317077a11021e9c3d3260b18a4913c191082e101430e46e58dca5172743c27b0ead3566327878d1a630c6c91994f498b71954627c31b0f1a1f825c7c785176928063448683092228025c3c31b06892d6e18b843896b34e141a64b258dd21d5a3cbc6e50f2d285606c8a1495f30c5c17d4abfa6da4dd255ac5870c8d2ac608888dd104a0552503c5870e9d185e36593d887af161436d874e87a73a1c28793e12a8a185c503956b07ae0f4c55b8b29164e2b8457d8b251596088432a8b1d10e6242448d86730df61b143958b2b155f1e443e543d39d0e185cab583d72a8a4f842878aaf07a62e3c6988d5d18b63564669822100f2193c58e8873121221744618673059214e4361922687a7185caa2850f07a6333c5b48cbd185e088403c831b15f221cc1a2838f072a1ed466a43d3aa8a143c3ea8ab1156a2afc110807915f221cc58e83d318b92c7618d839106892be632889091186246c33993e70a712afe1e98b9095730c6c1c8822106892ad63288b87189a313c6994ab187a6356a557c6172ad60f5c5e687d507a630021ebce87140e185caa293e107ae2d645578b1d157e2cec5748b37160a11b4110864f06360e449828676955f281c30b95450a1e2d6c5578b01160e2ac457c86510f2208843e594d10e564ef2557c50f2a8a185c50393e116b654f49c38651156a11b4aab8aaf0442534448189190df61cac3e587830f221e6c5758b2d063616344044aaf957a2abc3c6831b101253542c68ab8a70f281c1e98b38956b194455a8adf163e313e110831b07221e44ac2834496b71f545808ab115f255ec56d4b59940e185c56287d507a62b5a503c62b140e53ca1ebc61727c23a1c287958316b20f5c6638b7319d633bc236822100f2193c463c53b278619da1ebc50f0c2e2d6c06e8c4f07ae11b49c380790c4a231a9c3c3d317450f5eaa293e118a6350c6a3831b29ea1e3432794830c4a21dc3b192490b160f5a627c3d31af92d6e5ad87d5198e2dcc312846d00f2231a5adc7d519d52d66743958301ba185caa2953d0a1e4e1c5ad8b59189e11b4aab887311b216e43b0858d29aa0d2c1108b6a989f19446648c2d16ce1e4418d82210f960d2c39593f510e52d66aa2953d0a1e313c236955710e623642dc87610b1a53541a3834b072208845ac55578ca22424461891b27ae14d49f3d5570df5313e328954527c2143c627822127ce1dec3c885230f96116422d872b0ef21bec18c891f10e20d2a9f3cc551a8a0c6c1c8878d068a21cc436891b0fc21bec2c6872b227634da627c3d317150f5e1eb861c96b7143c9f095450c2e3a1cac180dd270e313c5ad807927ce105ca4153e781ba55b46bd8c6d0caa1e3418d93810c4a55ba5adcb9d17362d6c3c886552b09313e9f38d41189e1e44ac2d58510e5561e1c787b88ddf1e443774b5b96b653d45b74c4f989e53d4661538781ba4f843ea86252b0e19449c3846d118e01e45b88b530d8a53bc9c293d6a70f33146168b670d8a53bc1109386ab0f037461a8b6f198633a418d878929de01e432a956f90da21d43f088372add560e30b93e10a1e560cac3461787ca185aac3cbf3169e304c60b846d00f2193c29d88c1120e19c436186c528ba306aac1d3e10a1e560cac386512b1211b4ac580790a7622f448c86fb0e56563620b87d0ab170f4c5a8558987a62fd2ac3cc1507a71dec3c894830a46189422c845b24920f4c3bc558592361f2c39586faab071f545e58bd316862f5403c846d0d8a560629d93c327ad55fe2bd872b0ea555f6021808eaaf7088418d9579872a4c14a68557786360e541a254f38c560faca7955758b1a16da9ffc45927fd55ce368954b0d76099c3aa55718b12190a463c0dd0a76230446388d7107216e4ab7d2dd0b1605ec30e556d98da0e44676556baac6148aab4c6e90e9d559e03c853aaacb16243a752278606489aab1c45b089a55863748680aabf1a1c34186e7092d557602180889d0f0fa4743841729d1556e9c2834aaab3242c486887711b655641a5548f873e523aaacc7610b71555e395857b0d861d3aaa4c8db0b753a1e1f486252a92501c3b48e86a5af)))) (q (q (ReplayFast.packedGroup 6 0x399ab64c2a122ed457e6b3915f1add5b162268024aabf006c011955ea89f5b147bf944f1ca95b1e05a8114ad8b5b0c733813f1f955b0e095812d1ce11ac62b886b0ad835aec5a8445988b21482b5fc38903b20e12b5ec4c71d4d062e31585ab03165a02ac9d66d2b263552b5dcbc70542306ab5cc6830eea0d6ab5bc2b10e255ad634187750cb619741b080e900495ace197833100495a7e19a969ea3f301148fc569f866e0092a3dc05328f51d663ac85b4ad1f5a3cb4f56b18c6a43cc01280eb0b854e36042938cad5f03bc1b156ad8eee0e12259c60b096549263189248ab9703040618778a53318dc94c54f187ee0abcae5818d0c5653c2ae5d5cb0cb21c7415787130a42113411e8686ad571c741fb96a98c621f1ab53c5910c295a7eb4f8cd4ad1f5a3c2f7968f0bfa29aab52c5a90a455a8e31881f715695a3e66585f714d1519eb4794670bf617c468b56a1a5564492b4fccdf0be229d2b38c6310b0e59c2af7d5ef0f4a0e54af4569d947a17fc5ee569bad3617e42fe8a26ad372de42ff8a28ad3317e42ff8a8ead2f1f546585695ad2a17e42f78d14ad2b342c2f98d4ead2732bc2f98cca9a9335242fc85ef1a1d35266a485f31a095a463cf86b8ad1f354454b85f51a19519e54285ed15393f96a3383449fc304445af4e619fca39842678fe0ad1b32c4615811114c95a2e292968982223f6ab43c6f30a055a1661c8a7302223372b41c651279d28ce3d28a3307460e6c5d3566b853659aab40c5230c4159ae28787008cdb2e841108c18867319b43bf863107d61f1c20b81870eee1dc419c85c30f9a0acc39f966b07bd59fe321873f0f9559f6327963eacf7112c25d5659abae5962b3bc6510df5597614b9345052159665198bd9072e2ee2b2bd0f32999457e2898d368cdb457c3365579927e1eba8b4c3b513ed19b68b481870eee0cb419995790faa334c95b866caaf3061c199832d0ed60c648b486512cb21f54a0296772cf655e42c7965716a630b4110965caaf32db46198cc1044255e2b3dcbd1174e2f2c2c78789272d59de3bb92b6ace704447ee5659830e0ccc19691690faa2f34aa484172305592e0fa93d28cdb2f5c6728b7318720884a47831b0b1e1e241a288750cda592ab2bc6512cb159060338178ab7f59841ad4cd78b1e163466b51698c620fac0c3876b0ee245a43e395bf03ee5902b23c46d2ce55906205843d0e821f32adfc6310ed60fac3e3940506660cb418c87770c624adcb20967b2c8e56fc89d873f0c85591e5d18d471aee31cc679846d2ced56fe32895bf0b1e591c5cb8b8b2cae2d7ab23c58f0ca20884b23846d18aa3324b1f8d36acf72fd460d8bb9181e11b4328858f272a1e349f08c18ac833004b209679882e49eaadfcd670b1a56fab20cd511722358462e8cd51aaa1644b2051698ee245a2b2bc46d2cad59de55c936b2945591eb2394a2aceb453c82456438ca2088418d9642830f0fac20b818707b959ce2358d00acdf11b4b3756418ca258fe3c7963f157156fe63396412b7d59c60f5864aacdf11ac67c566d8b1e16446a8566b8356192ab24c631244d4fce9f990f8ab6f56dc5d9839b1485556eb2483448cc70884aad93428cc31e7c3bc86610cc546363908483231959663c49658acd311f42e35667875a2d6ab32cce70722319ab31d0f30b855986117823f0049597e3629163264d597623694d12a26528aa94d5292c65596e48e96330e561f4ab2cc31b072a1f849ca866d127a0d1433787aea8770c6c1ca943aacaf1e3c9ca5635920a23549bc96350b6d50163909404acab143c95c5653a6d616e2b28d2330695593e18d8393157d5936a8994d0ac97236ca515649a70a4d0ab23d51326854b1e9638534a7234e442dc564584420c6c2c8878f24662c72b21c7e112064de2b20c78f2c7f0c6c919563d88d64e52b1dc31b072658e606c8346ac6f0c6c3c78920ac6b034410b8360a50718d494156338ca21bf2b18c221058e485c1a65359a6b256e2b17cb1d270a4de2b16c221275958ae328865519d158a643788208deb1bd43dc5627a7fe14a2b12c5b92a264f5ab11c6c7264d58861108b86802f23fc00b561f87761ed2b0ec457097d586e23693929d0f3a1c3dc536f8636163c9b7561988ce4db2b0bc0d926d958563c5858d2729584e0648126ac231694a9a560f84821a12b06c17b2bf1582e40688a8849703e412583608917122c3424abf81b22afab04c46722a9581e39587caac0b1c7c97c515f87d6457a8b2d16521f1580e38f954aac031c7c34455e7abce18528afc18722bd57fe3f0892110da22f448f83450a760b0438055fd8f365742afdc8c311b1072e04581caabf3163c87c55f78036008c24b55f59966119c66055f38dd257c61218688abdf0e7c61755ed8f121e1462c55eba9922fa4542839d197528ceaeb8a33146e0e6452455e998022f341cc8bacabaf5754aec95d6abcf05ecaa355e5887609ec21e55e38b3654d2af0c3eb2bbf061cae455dd8f121e1c6185547aa8e5742aecc39f2bb1576e205843aabb30e441ce8a5aabaf30ec1c98a74abab0e541d0839f1495574e2948562a2bf102c8af55d188161f3aab0c71f2ac1573e3d082630cae1b5c35c551b8b161d84a8d85c6ab9b12dc35e55cb8efa1c94a0255c9866610541ee55c7a36a141aad7c45b0d011bae37587b8aa57) (ReplayFast.packedGroup 6 0x5d9e31a9766afaf00e404557cfa6fe18b481dc0490b81183e2c8860e9fef197c81d494daf9e25340ce8ff6afab1c9434457d38c6a171abe8c3a924fd4a362c3928caf9f067c4a657cd9426287c1cc8a109ddb067c0cc8eecaf970dac61d57c98f021de297cc71925f15ab66b68aa90be2357a7fdc2fd04b53f763b796ac9fa71c241594f7d853605ec1e383df19393dce37494dc9ee318cc2e44f6f88d219c27b6c7610bb53bd677a819d03323c1277acef5033e3fea778cef11d8d39e673c8eba9ecf3b347b8819b1efd3c067b6819b1ef53bc67be819b1edd39e67b3819b1ee5253678081991de115de2bb894c9ccf39e47338137026a3a42733ce791cbe053c7334e79829a052c0998fdc9cbb39740a68fd29cbb39e409b8e5caf8f007c08057c581720452be1c62d25dd5f061f881c8af7f0afc1788304af7b114424c57bba6b60ac28f3d1e706095ee60ee8644af6f13bca5e57b5804e0172bd9c7890f0e3102bd8c1dd26515ebe3918721170a01e468057ad80f228c2bd1c0192f4550c619183cc828305040ee87b7286239babd5c37f06f610fabd4c82910795e9e69b811118a95e967f08b96af47008424c412b825604d476057a185e20c32bcfc55125355e7618b83bd2f37104421f5799900a192abcbc8a50ff95e560e881c6af2700ec0835791824e0064034494388a612fa457c8af095a003c00a8942aec31c7cbb057438e325d0a399c5790e655e3e1f792baaf1b1b14350578ba8220a3a0e2c72303895e261f79787877a2d6abc2c6250c39057e0af9783817a049aa15c0d928555e06bc08c2d073e2eaabc0c399072a2f2abbfc0dd27015df618d8395157d442e025910b04995dee0f983f1270d5de6025824caedb0ee4bb6577787ce0d82bbac62d2ae15dce06894ccaee3035c2dd576f83f245a2bb6c71f0482569c88a868306be114402480e500494fe63b993f90c415dae3bb87710bc923e631d8183105223e2bb4c6330ac95d9e87985c0aecb0a6c92a57638f8a170a206c1ed081a10fabb0c3170dd21d42a25c3e528960f7abafc3a722f55c96328890912365c94339575d80965b12badc60b20055d6634d869321555d5e6388cf107223062058c0b10afd47c602791f0aeab00a405b8199014e060cb72805caea714b4a5b57518ba25b1aa0cc57528315d3e2b485d328315d362b7844909555d2e05b8182ae930ad415882130e195d1e22284c50b6611baba2c5430112007429057438cb21c3aba0c7370ea15cfe39b870ea97f189ca5f4fd382663f4ab9ec3fb0f9d5cee0bd91cea2b7456c0d1573984a61a7ab9bc57703fa2532b9ac50f0e195cce26490d8ae6318d48ab572f890e5812b96c12d025639cab95c31d0fc15ca605580af02ad5c9e18c87e0ae4b58cc10b829b05cd5c8e39b83d8ae431c8c18a8750ae3f022417752cb87d24b2aad8d2cf055e56c2967c71d259d465e1b79196ae3b04acb63503b8e2e40ea94cc08525315abe1fa96aea2d30fb48b4539d8c5e4e72970c63525c12be63798af8a31b18cc8c6424b87ea092aa85c7092a154b7e39292dea5ab0fa496a522d814648b27cac71b1f295b76312810aad971c9cb6e54c587ce5b2a9d0c62d2741089e04f8226a8a7174ca62544d80a65132435c05110d54d7e06b935e8abf0144a29455d8abe1f042ae571b86d6530aa0ac2f5100e4f363ef93cc929b1a6c4a69414ae1b136c016805cae0721343f6805b000e095a9abc06d26ad5bee2c387350a455be61898239053131be316864a98c301248a8810287830f04b8148ed83c223b21e0c3c1227649ec3cd8743082230e43d896f8878331842c48c492df61d0c39c8c6f097a1294a2e83c118c231242fa8c732e1a439ab8bc03b00d15bf611c82eeadf7459c63996fd0fa129661f9823906b50f06b8b8c392df25bec1e08a58ae3316440bf8610ae2f29641de96faae2b104493d570f8e8e1f42b7dd6fb2e1e5c4e208843b2e231f14322570f8f6a5bd4639570d8d924f84637570b8d02569c9dc570981ba4742b83c3f30f8d5c160248496ae075bec3245701a302456c8e856fbadf65bfe0e987ceadfb1044b7a54718e3e51c2b7dc79118e607c4b7a56f98faa31ca476c58f01ae16dc4769180adef10443e755db87ca576ab7ac7d518715bce7b08fa51d2204b47ee56f18e1e43fc36056bda00a3a84b5e8eb0addf12e42f355f3870e09a41c64bb1976257cc5e8411b82360e22af9c39518652ec61cf83991761033e3b78771019d124638f84912be55bb632d84810d015bae1f881f713ed5ba61cc8ba8acb31a24341865b092d575eb2c95d7146557beaf795e8adcf1c7c24995f2842b097c10a56e590521fa2b71c6b30ef15b861f881f7253d5b7e2c785b8adbb197411a8682a8a30fdc38f863728a15b6e0248106a06b197481a56d985720bb2b6bc1f50c894dde32a9376ad270a84162542fad2617bc2fc8cb09cdf1edc737942f1c9d5b569f886fcaabf0facb54507390ee25243d750718902167c2e3503b8e6a1c3a2d3c79f0b4d40de87f86baa06b1c7caaf4f31a0e240d41618f1e9e2f3c5c8398f31058240ea78bcf17057a0b0c7944f179e2e0afc81b56918a46196c98546bb8d765a449105563aac6148ab69c2a107955b460258680ad9f30ac1cd8a649e9b00cc7a656cd840a0adab65c32d06b93d867b08145025e)) (q (ReplayFast.packedGroup 6 0x379ac1eccb530771f5469251d5a3aa15fac04c04530110e261c484cd09ce3652c1cc44d093560de00984aab06b44e40eb83daacc307bc3244a1d943a2c9c06c8ad29ef73bd47bd513384422f42737d13307e204123dbd66106bd05063db8e6f028239340978e5ab067133c2618ea2b0631364871582fa6161252c16c72b0af655a2c15d60304ca0a4ac14c65128771e24a1d58278c6207d4977582180f203740d4580d8b1a17bc2db4f678b1e035c2db4efb9df63d9a978c62d25e1525e2c287210e9d0f5e39083d69f0f0b0415f8f86a20b1ca488253a38b22313a7fac6c309aa525a77fceff033a3fd277ec56f27453bc60be88009cef067477e4e45a09a1a5483b4e438a263ce23adc75b1de139067218e771c820af47224e77857e0b0473b4e839d7219bc7624e758336078a721ce431cea0b0c74146b78f32197c35b58018b46188a500c7251401480e3e18313240554be3e187372a5e5cfa19ec02300420cf2bf9c2392d5d52162c885132c6e247c37d51db8c6a384e1f8938e9b8b18cc246948525bd24ae15783e901120bb211ac65d046a4b7a487c3f304720b9a34fc6430f821d3a1c4cd9f1c2638c2091c1230f7a192a127d1db1255048ec0281230ef61dfc3c08d511b8a30220f3d8211801048e0918781304e1f54c008bce82470e7c1ca824f304e0e3c3b5877f03ce332c0918c2e83cf0e7c127982701ba1a7c1c481e72fe51a7e1cf839503ce2b6a1c4c24f071e1dac091c1d30245093ec138389301a1e043bf824f07420e8c5e680d703d62b12127c7812992093c33ac7d5146d093ec14982b0f021decaeb838f0eca1dac3bf87bb06860e7c534846b0eae1d4c36e872b14e21e1432786751206243c34f824f03a60e12c15c77d0f0260ac537839f148560ae3be878107420e8c5e958298f761b0c3ab58278f7e0e241c79144b0471eec3ab580d8f76480a709c4cf1c5528661c88c4a8867182c6074389b0021dec3c08a1918120e3c06d87650ed60e2451f814507460e6c5e78baf08660e141388d9a871328641c4838f0f021dec604877d1806036c0688e350d962f7c0338dd783a205d250cc77b0efe28646a88dc5b01a03640fa8a9c94330e8450c8317304528661a1838f01b61dfcc1381d30eca1dac1c282671bbd0e26c008e13086660a4c15834314320e3c3b2876b0ef61dfc13f82731b8a0e246eb982706de318ac15c38f0eca1dac3bd878118122f3c1cc827307122ebac14ce130866600450c8129071e036c3bd878102c238bc6cd80ab305230245e7839904fe09cc6ef8deb25020bfc94a8e36b053036cc144e13b002036c7099829868609fc6ef4e139c260e3c3b2876b0f0260a45d78273070960a61b582731bd5609e1ca839f18ae30c406e81f315c5608e3bd8781147e2a741cf8a6a943307441c780db0eca1dac3bd878103a60e1caeb81e9143204bc6e6582188da2fd2bfec28b1b115fee3ea8cd8a6bf1d7c1a24dd5914e239206dc0db0f7a07ac3224b218eca285e0ec87ce8b634804ba644b58de60c4c17d414983ee191206dd8111642036c20c927a81b7604459087810efe1df49f697fb0ef6036c2d985b10292285c06e8a1f1ffe28443c4831b096a28746e8c64f1b0f458c3384a1782921e043bd8a0f2ff24d7a0a4c77b0f0217f406c80d715ad036ec088b210efe1e04bfd8a1701b6052451e4a178efe285c0a4c1490262050c0a38d871b8e07446e84d879baa0a345438d869bab3754543c1d324f5036ec0897fd0efe1e043be93ed2ff60354528839506366084c1180db14f22a1c6cf84df09ca3884718969b8b0e1252543c28305121b743bf8a950c9e2a1cb4d822128712a1e3bf8a790efa1efc3dd82ef00e652bc24a8a8708d23dbc6c9890b09ca231429e40dbaff660443c0877f0efa4fb406a80db30461bcc2608d9f00c260963f688e90c01608e3bf87bf0f760a3414382811bc2088451482ef28220bec94d5821b0221dfc06a8a512ffa0e543c0877d27da5fec3df87bb1c1a60846c88285051637641108a2905de1bcca0858219c1a1bcc706877f14f2134c26f8e051c06112c7964b218efe1e0450c980d0bfa2c8406a8bf6b03f137c2728e1ab03b154424a581ba4020182c0cc8a71135605e2a892acb02b193c62752a9814a5d3429792a8ae1b02acb86580d8ef61e04c0655ef8a5e48d29c3c1f9270d57a6af795e918ba0e4466a581381ba2c5ac08c7bd301f07bc322580d98121dec3bf8d5101ba2cb2c05c03f23e960263be877f23e9601e3de8644aff75fecc02c7650ed21794c01c1d924f560063b2876903a21792bffca4904422a9abfec77b0efe1e046008a9701aa2caa2f0cb2b01b22b5a25ac7650ed212d42f057fb8ef61dfc3c087a71812354406c80dd153a2cb43de96d6aff31ef4ab857f78bfa2a62bfac77b0f022aa406c8c1894331dfc3c08a3f143203745475747806a5d1abf9c77f0f02332c5e780dd15f95fc618e97ef85420f42bf6c3b516b55fae0e79546a5231dfc1fb9290a5770fbc20792baafd3102c21c46b78e761ada925c01b24955f9e020808eafcb08f43938682ab8318ccae055698e3e55a2bf1c2910526019c1e157e18f321cec35c57df8b461162beecb7119de0a8463f45598efa47a42ac872726b92f165a68bc50542305abedc7c10f8607228f3d1e723c95f663bf86270f8d) (q (ReplayFast.packedGroup 6 0x1a9c37b8ecf0e663b4a187c261102a0494870826b1d6e3ae41c08ed3061e3af410590f71d8e01542538ec306160aec15987091d9201c42b79200894f07640eb8eb3266a526c7674261824a1f9c43182191c76438413a827104d63adc7608ebf1d7209848778ebd061f0bc415e919e84c309e41388ebf04ea3b048708eb7084e02b41c08ed30d16098435a86b31d8e24dc18797a11d860aec75e81d903ae0acc3858eb31d6a3b3c37b8ec90baa12ca1c0c2f70619086610c8ed104e609b475f8eb9043f02a48f2421984323afc133826f1d723b0401584012922018475b84d503a23b1c75986b501223b4a10cc0a9240e018a092c263024a38ec10c826704da3afc76880a9043e1f9c95280631d8a139c26a83811d95087e09282191c76099c75f82691d820d9489b881506fa3b0c17a978c8433049471d826306ca3ae4015821f1d7e09cc76884010fce20541be82188803016c03080ab09c213547658ec50703444476342199d86049475c821f1d7e09cc768826f1d8238ec0158365102a0dec75b841f29221fb4440821886f707440e78eb324463ad210fc1251c7600ac1b280a900b61f9c89b881506fa3b0c10f8ec104ee0dec7688eb3235605bc9c48eb486fb074c0ec81d71d6e253c759421f8152107417a91e708020aec15e837c824b0d94870827504f209c40928eb302e6087a1becebd078a43fa10fcec121c23adc75f84271da20df42e5821f022d0df676090e11d6e3afc213837d1d6a075c21f8ecf30be29aa1bed0e11d6e109c911821f903a220c10cc3a51d990496135827525ce098c1b28ec121c23adc1388ebf084e02b475c8da303b20754bd5837d0702049408f8ec31d6a070c4ad8a3714d6284cb0e895d14e20bd476384a9094e462c9508219043e3bc2398cecd06da38ec8708eb7026e053c7598ec103aa09d41438eb51d763afc0368053071702b49008863126d0db6766933f029a074475b40918122074c0eb8eb71d6a3b3c8d6806d02660e2c71d40919d860c0404890e104e209d475b8ebf1d821084056836d11220c32048cec31c761cc403680030016024475a81cf1d6e04cc0b7805b1da21f9c13b8815252e3b02398ce3b1d860c0443581391d8209bc13b82691d7e3b4475c8ecf015200ac2bc940123e223f426a84e109ce1cc47638ec51d961a2c888486b9c763b0c18088951d6e073c75a8ecf0af248340158eb904ce21ac0548ebea41b3b3c2bc81cf266a0c0402891a101523afc139826f1da23b0494b912b0fda0184903c4e91d9946b60eb8eb51d9e01b48d6838b8af209c413a8ebf1d820bdc0568427071650028d6cecf0af2075c75a8e3b014e618c9ab416f82de3b0c8d68e3b014e481c75c802b00b61f9c40a8ecf30be61324a7c94f1d6905be44a8ed31c763b0c75f82f502de0d94906416f9c763b0c21082f5014e05bc75c802b23ce0aec15e8ebd041643dc87782b31d8e1a2c38492a71d91225671d80a71d86618c44a8ebf241a24dc1b2886702de1fac8f28eb8912b38ecc318ec3112a46b61b693cc912b3b0c05391ad112a100c20f93cd84de3b02906c0a708424834201520782de0d9471d80a71d86099c1348ebf1d824f348d6416f83ba0434761826704d23afc21f8ec102de10841b68a4a90d702e4036886b240e0db40159850b0c738ec049830105ee3b0c75f81d303b2075c75b8eb3266a3b3c09982671d7200ac02d87e7102a6186c2f91eea6af4d5cc2fc5d11d995356c2f86b529a9617e2e58023097e5356a6a8ec6b0bb1ad425f585b8ace111c28c58599d7e0a2c768546b86da07f417e8255109a212c89588030016044a8e0c36d1d6543860e88ecf1d66438440e88830f5a074c761946b1da209d41388ec11d7e0db420e8ecd027a0e92870c7ad03a63b0c0e7933521c20db413a8ec08f5b470475d46cd89ba1eb4366546ba38251aac2bc457097161562239752a383074c76181d105fa073c7598ecf06e24cd4870881d112a4644a408eb905023b0413e978d1d7d0c1e15d8306a1c34384766425da602126a08cc1d31d8500360288371001a200c8e0884b00220972006c00b001a046288dc56b2235614676082691d716106426912b022e04541b8933503ae3b0a900c2f5120112b626a84ad2402018ac1ac457220d4cc68f09330af1b1074201546b84f23aeaa19c0ab00bd4e260e78eb6a51709f475c51f780de51aa7e8c53f2a993f2e3499841000600349454fc79d664cfc8fb4d398f46473a696c4f12975325664a8ea1099e435a64ac4c309923ab258cca89163234e46968cc311da32527add8511eb60e841ce8cc89eb72f2c1d18bf4921f1c8c189890e929b25349c44e719eb639c481081391f953d6ea19813b02a23f1a76fc64f2f193b6609d8147029a3d6a5a3c3e930692ade55b82c1057a3b7a55bced9057e3f42556ccd5160e03745ec4a29824205d2506ca0d14522adc06c8aac9453035406b8b46941b28a450680dd144125de31589769eef25347bb5853883e10844a68f98b0a32a3451d839f14cd613e9a08fae9f73613c7dc85311d95613e299852d1d910aa61e382a8b09b04cc08b584b8ba6045ac24c56909961602423d1e5108e505ac23c04b093961160208108b0870124084584185fe1ffac1fc0ab09ca38b62c091ed00b937be2e985cd1b9d379e6f386930d2a38b26f3cdef0d22) (ReplayFast.packedGroup 6 0x38ec8708eb7001e3aec0e18805050e04a4760836b083e0e920e1c0071c76017c75f827d112e00447688ec51d061b340b2c2871d8104960088ed1000e38ec0078ebb098213dc27e8ecd1d8e3b1434a84af0b9a3b3a02fc0111da2001c71d90e11d6e003c75d82f3015a017c26084f71d8e1a5409288ae82331a2c34a820a80bf001c71d90e11d6e02b40078ebb05e60044768805302323ae402f81fd02ca20140348e832c0200744ec8a7f0386219c431884b1202095c092868b0417443476341c39d6e02b40078ebb05e624dc1868ec303c2075c0e18b1082cb003c75d80071c76004476881191d7207f4181829121c23adc05682f300a604a40b28ecd1d66082c43389371d86075c75a8ecf00da17444019841024a15c412b8ec71d921a2c989420b801e3aec17988191096095412b83710d161a547618ec703ae12f499a85cb022904668708eb7015a003c75d82f305024d147608129084e0c34089c8691082079202fc0111da2001c71d805f0226580c766911109a23b1a089c03f1d9a134476394bd0896538202fc0111da23b1426e8ecc8023001c71d90e11d6e003c75d828b1d7e0bcc05680071c760a1475c850121c23adc0078ebb00220a340958eb303b207540898ec31d6a3b3c425806d04164d42008c0071c7614040078ebb1d9e082c008806d00163ad40ea81d71d663b0c02f837110360462105c57504d23b1a08ccec3001e3aec0038e3b050a530c75c4011800e38ec1428eb9001e3aec029809d100e44ac8c8811300223aca089c00f1d760764761828d1d820daca404011800e38ec1428eb9001e3aec029805f266a075c761946b0021017e0038e3b001e3aec089836f00230a347604007801e3aec02980071da2017c76181d303b2075c10c8eb71d663ad499a8ecf014e01b408c820b1d8e09a4008912b24be47bc76085cb051252f475f8ec505e600b48d04011800e3b4402f8ec31d9e08640ec8eb303ae4cd40e98eb7014e04641058ec704d23ad4036800f1d76014c3f691e51d72004404e42698af215c476982691d9100460078ebb05e60042105c05f1d86075c75a806d03a63adc0538ecf03b23acc99a8219000e3b440078ebb0aea1754a4d947b22563afc3f691e50551046626084fb09ea3b14763802d29b6526a02fc0071da2003c75d82fd00be3acc0ea81d11d6a3b3c75b806d014e0db408c8ebf04160bfc41d81e485ff003c75d805326a6240476485790aea3b4c76384f504d3114ca5d420b883e0a24760411986da017c75981d11d6e029c21081e506da017c75981d11d6e029c0ea8eb500da3b3c0078ebb05fa014c41e883b108221544809703041615d43458ed302323b1a02fc36d001e3aec1b882fd000e3b44134837b1d6e029c8f1928100bd0aa613f8eb884d320748c8800f1d760dc40038ed10d7e530c054805f9d72004613f8ebe800f003c75d8011014e3adc0e881cf03a63acc75a8ec306e20db41bd91d9103a44ac00391910fda10043458ffa802300440078ebb00be3b1c34a84d5115e0bf47618219094e09868ca806280bf0db402f421983a6076475b81331d65017e02f8ec900e200447668095801e3aec76784e900c61f9c3f5881526a23b0c0ec81d71d66174499a811480bf003c75d801100be13042778ec5005a0254769816f05e61d1c75f416f86da003c75d8053234201b475a81d503ae05ba04ac2ff1f95017e229800f1d761b0c6d19313244244c434580951d8a00b4270805f0fce46748d78ebd043244fc9aa85a30322096e9ad82b88433197c38486b8812b488498984530a7e54f49bf94490cbe60ba008c20b1da63b3c2ba85711d8e3b24229801109825bec989401184163b4c04a8ecf0aea3b1c00887e706da018a105c5791d9d05be7e38ec2824b15d4767409b86e23b0a008d19d104e205404d800f1d76049434591af04ae096c75e81fb002205bc75983711d86074c75b98611d9d05be0ea8eb51d9e15c476484530e120ae429483c524d9049640a8853024a3b0c08c8ece824b074c0ec81d71d6e3acc99a8ecf23de15c42e589431d91046604a809b001e3aec2b88ec908a6250c7e381d51d6a4d54a5c86f71d7a0804154400f801e046475b90e103a24cfc71d4119801e046471d82751d82053c766411986da003e1308815001e3afc138826f1c760c3c76082191d861fb442081191d6e029c20f81e4823307448e0837a801f003c05680a901233adc8708e3a801f09840078ec104ea09a471d8eb9009e08643f78ecf0fbe0c3c76182f526a63b240488eb303a23adc21094d706160e0475e82bb1da6082c7e94091801e3b0413a830f1d860bd471d82190fde1f7c13b8ed11d9e1fac027812504d23ae41308827102a02440b78ed31d6e073c08c9335060a526c15e8ec721ee3af2187c261102a04940ec81d7094e3acc99a8ec70122045476994d5267904660e881cf03a60dec7598eb5266a3b0c1ff83fd022a01b40c286391005003e0078427083a046475b400f801e219c43487eb1082086471d90e103ca3ada007c38f06060494187800f1d8e12b475c82990d5643bc75e82f123d512b6101933d07023b4a007c30f1c7608643f5804f04c2205409284a71d860bd418284b304da52c4768868b1d9e15d4401800f095912ce15d82f5071e0c0c13088b9024a3ae414c82bd1d7a082c87782b30d16))))) (q (q (q (ReplayFast.packedGroup 6 0x55e028804f02ad2ff622f80d10cc52fe63a087c69647050c91f4a45827e5d5250ec0d501b22bea509c64f0f161d8a169c31d1fc9095632c82550e4a04647ca804305a6021a4ecc4852fa9275e362943892b7186c0ca414f8ae6053a4a7cee31fc524de0398ab71f9e0b0c7ec445788ae12da49ac01b003e040a480c01f004657dc500849a91ff2f8c5ed846d17b923f650e88fd01ae037452248fd952a03545fe48fb8e6e539245cc5750b9a12ac6ea8600915f600c0af44738cde0184a228472912f137c90f91c3000d22560e48041038d224e0388efc9123030ca8b4883877218b407b85c30f6f1ddc2cf85a10f6d220637e9367079521ae1f787232fb121a678685312051218e020808890ab03541c981552c524e02429c4570975214695e87ae909b1f0418b8b24903b32ec625839117d1206e3b28f06901f008c15845538aa6493a403c71d055e0fa417648038e4243ea357c0f90d5d1ffe391823b2add1eb639b87cc8e675c2cad38951277257c2398c723062a1d5a385c46d0ce11b5624794a68917195c36a848a87af1cd41eb46cd85360f2a35fc3f7038d1ace1f982392fa115962b28561089a14a2357c2450255103e207927a8d571f5467146a78042007408042bd857a2c8c06a8bf8857b035c06c8ace82df05bc7998f19057a3caa31fc7c3087118ee2c1911e828f5bcc09e863b1eba051c72f463b827604c472744b38ede1ddc1c344af8efa50f2256c2a11e61129e1f892cc883f325426d8ea685e301ac17882bf2311100e28992c70c1d100638b83d92f7a1c321d2c2f923ed0e067338e7086fb0c7411097f105424b8c0ce834a86f71ba4bb6424781ba50842dd40e987e60cc4074824686db1e04b83436b89063dc2187c7732c090c36393868686170ee4b7c42ff87ea275a17ec80f01bd0aa605c91de84d317bca9f42618d9619e212cc71d055e1c4a12bc0ff2b3a04aa12ac51f24f1094e394938c84331dd43b6838484171c9c11e954a827b3d8409e81512995070e1f8843c82df05bc83a82c1207905be16182bf207105961f6975e829f111c99d412b865a5dda092c02d09b650ca090c4e524ce50ca08cc6590d0d026e2258d2c812f1c7417740958e1214a2048c2610229018e29485230c521872008c6af2dc5003ea0d93fb07c500363e5876d0e19002e27a84b6800f029c0a6805c80073b3c0068e3b000613040038ecb01220044763800f1d7615ac0318129268a01a475c801d007e12e4762868b09b2002ca0f985880c7001c765800d1c76438475b856b0122003c75d805300c63acc0ec81d51d863ad417e806d013a210404b81e480c7001c765856b0006130404880111d8e003c75d809503ae3b0c17e837100c61a2c25e93130b963b2403891a8812b003471d800f1d7602541798ebf02ca003c75d80030982003471d809505e63afc13e8eb903fa3ad40038ecb0ad60044763836f24be207440f919111fe096434584bd2626172c764860b0c75025675a80071d9615ac0489356801b000c0038ecb09ca3b32001c0071d96000c2b58ece8007001c765809b1d6e000c76181d903ae3acc99a8ecf001a3b342e881150232207a001c0071d96024404a80031c76002c04d8eb7001e3aec02982fd013a210404b873103c9025e210841f02ca3afa031c00f1d76001c765809100160bf48d2400d826e3b32005c0071d9602440078ebb00da025c75a81d503ae3acc7618ecf30be0032001c09b1d6e001c7658091001e3aec031806d0006002c75a81d503ae3acc761813329b64872031c09b1d6e001c7658091012a003c75d87ff1d9e0bf4761821900c61fc408cc8d11271026e0038ecb012202540078ebb0f5a073c0e98e3b1d6a3b0c03682fd0ffd024605580af0121025634580111d8e003c75d80951c76046427c84f31da23b143498ed30136004476380071d96003c75d80530242250c2e58125013a240447d88c90afa14ac8a086090c763b3a092c0111d8e114c0078ebb05fa0be47618ebd03ae52e2090c0071d96003c75d80531d923ee4223857d119a232c464889f11762404ba9851905f20bcc75c86f71d7a3afc10282cb056504660088ec7000e3b2c0078ebb097212f4989801d089611542e58ec90aba01a4038934102520484759944d1d86075c75a86231d9e182c67c4095812a003c75d82fd04a63b0c10c826106f9025634580111d8e3b341b681191d8a49f47688095000605ba08cc02d02dd026e038806d1d923ad44d8894280bf130c9344011800e3b2c2b480111d66075475a806d001e3aec02981d11d6e02bc0ec8ec305fa027447d8ecf1d9a173431f40119d9a001c7658569001e3aec2e980111d6e1eb40e781d31c763ad476180ab126900460038ecb015e026c40f88d13091001e02f8ebf000e38ec1438010813704dc0078ebb3096129c04d4011824a017c75f80071c76003c75d8ec100223acc0ec8ec32e364a2a008cecd000e38ec8708eb71d82053c092805f1d7e0044768800f1d7604341b7817304fa3ae40fe825928a60464763801d24e5049602f8ebf000e38ec8708eb7001e3aec426912b1126049475982871d8204ac92f836f1d6a075c76182fd083e100a092c851116204940088ed1000e38ec0078ebb03b23b0c76681c30d161a5408c8ec7003a12f4090806883872134440885100be3afc0088ed1000e) (ReplayFast.packedGroup 6 0xfecaa14335910a16742eb421996660e441fe860e841f117c1fb8225163e0fcc56b83e915ea0c741f78b0724022cb459f8335041e2bac1c883fd04322ccc2ce94cd01a2183e8e8886d110a175e8e785cf82f65e1210cc78f0b220862107c3f7167e0cd41128b1f08be0fcc56b83e915ea0c749008b2d0f8a083c010859f08a21134225895b166616443ce82190f162cf41319458841f0fdc59f8335044a0fcc1f48af507de4804596820f23ca2cfc22f8b1f15ae0c743e287bf0f3a1e84a6680d1009204048e880bf2b9602f443693f922d62ccca95860f0b22144c10c85cf0bae3fba3d0cb3f08be2c7c3e2858b0b3a2ccca9585130432190c2bd84030b9e175c9038fee866b194432a8b3904162cf210cc5130f8a1f8445e92d6841f0fdc1128b1f08be0fcc56b83e915ea0c749008b2d0f8a1efc1d883350f422cf43c58655041e162c2ce87e1166622f428992d6841f1e7419a94cd0ef203d41078419043125e60e8864a866b1ddc19a91a88f431e84131841923fd08961f783f707e608948f287c50b0e07bc325422587ee4a3459c83f315ae0fa457a831d12f225ec1f78b0724022cb43e18313096a161c3ab8753162e1b743958b3d0f16193c2528ecb122221bc4438931068a16442c98595043a08943ec92811056060c8e752a58ede1f2a950c4570d814a5e2d08100a51b08f4945d5c10ee64b7a940caf507f60ff4aa18aea884b05fc8e8886d10ea221441b91cf084a46028add15b23a13afe189823d1ee63afa93ed43514d149de9b59172a4e705fc8f540cd832a075406680212ddd15963e287c30ac93afe1fb87c3047a1ba47bc8b252d963afa936c6dd271541ce83991d090cb48b443291b6a4cf121408c525f8f861cdca9791090e19497611e83132c025b2ca6e8b251d7f605c75f4e49826e3922124c2490d01488e010801d0211487625c925ca41b1efcb0186570902572c7a8520783a21912900c7c522a32a1c3224f69abae0f0c7b44c2390e25c22124c95104921a225d2cba515b203746114a9195860e7c5754305845a08ec0124113815a044c1824a41a2a2610a15ec2bd15220374520459b8b364c7a889c59b22264c7a8fbc7cf03a619128f8c7d5166547bea1091728bc347bc2f080d701aa30028f7ca97143e037452451eb87fa50c28f3cf832e5a3f328f2d40f23ca2b5c1d18ac4a3cb503c1d0839d160d478e2c38756a3bf0ae417251d9af46171a8e1d78117ea33241c88c548bc7168c08581d50bc53de611e8f788e0f1c1c30d51c1a6d60d2a4d8c9b1021546be2338246a35b1cdc89d51ab8ee21dac3bb825aa35303d4a66495b92b6188207ac0e701ea009238ac65f0e29225e0168896964b1c7c59251a5826e612a8d0c0af3091467e2669832a33b028cbdf4edf8f0a3b7a058c56d01610ce633583388a2f15bc28b51958a5a616a429c76710a5206e317881a80bf15a402f51938c6659a28c8c3b92fe5462e390928ca2f30eb495d51378cbe5f82894c65925f143de04f97b4838b0c540e250e382625d42870c5cd283143360cc974a881b1c5cb9f43af875e1032853c7232a31276e31389daa07b06d443147198e3249da81cc71728c940a62cd97ce9ff718b42e44fe587ea5ad27f1c7172d6d3f6639196d89fa718c4b6b4fcfaa3a55b27e5c1312d8529ee53d9466946757545194fc78e3e55ca7cac44b08aa171a7b0cbb12cca303a7a8c04722f139d60508e7483db07b421f444f807e13f4402979f0aa247e411e8499092a113c9704c958e12452a20fc41f192a134c26584c51d3d107e20f8f5109be135c7524f51a19a139474e441f883e433a78cd43f214d3c36316864290a71db43ba88529d9b193c36285ef1d993bf622591929de31c8c9484edd872e3b4e1fe8c0693c31c9424696ed266e1dcc32e97d313c254b2766cecd22a5306e42e82c8982f143491d850a981b05ec3104c07864645c2399c6ed0e650e1623c85c0801f0ccc20a8385070e07540074bff8f3a572419984152a090526318814897e717e48944be78e5227025ebc5f72ce5291e523916718352ede0e9864895ab07bc7674a47aa46304c5238ad507e21f1c5a7c7652ded291e5eb94af17e62f9c9f08c170d921e149e88bb70f8a18b43128bff181a17e423394a311b6251c3d7839b270e291a56acbd7295e2f9c9f08c170d9207c456a8bf327c2305c5eb8be70c8e104493d87d125a6301c25e8743169e023425280791ea1304e5eb8be70e3e304c365872117e611a43e093e1182e193c9e7890b116e190cb3f857b0f36301c2f984ea97af1624a7586f30dde306c17487d5062e2f5a768c77f26413b3e3178ab49d9b4d9446c4ecb8c9e1b1c34e4ec988da163406b93b49d8f1b1c25290d0883f107c8714ec581ba16ea761c0dd034519ce33993851d651f4e761861f0c36075c3b787d29d871f0400647158e764a8c38a871d21fd3b063ce96be9d7f0bbc17283e905713af61f78b5b1d77074c4fb4eb98dd25f9275bc51f0c3616ac081804900823e5253dca7b0be65a6253dca7b0bee17f46814a7b94f217bc53d4ab78c66170249bc937156e3b7275ac11106ed3ace18e834a9d071c7c3414e7184ca0a3a733c17f03c20ff48c092d12861397e28993f30df5046638c81189c9f0f94bf44e3b864624c26d1c03308de5e5c03e4d2d84422414437935f0ce5)) (q (ReplayFast.packedGroup 6 0x23ec61f8d0d1a12193caf68e3b127e437439b913b14f651ee0fc979ca1bb1b143d7839b072a29e4bb78bdca19723ec38b873708da163c86e8d291896193c191878d2196361a86ec8fb0e2e1cdc865858f08da4b4462383230f12361c326870d2276143c68982690bde2364ac588c302fe14d486e8b12a5a311b432787851d9a361c191913b18813b8e68c8d070d3e348c771928da7c23482771c5130b1e349432a8785251a1caca7294d7188a0c8c71d880912421f8449f891b11e2234c38090f90b6e0a840bd817f01a22dfc5888ee30d865c82771c7af07363b8c53f528d8a261bec48f93d112420c8c62250cb8d864bd234fc411241d100e2018d1f08b71f546594403a99660f422d94f327c2163c2368495080632ec65c8cb7251a1b14a17947b29f9100e23695050d861f546958d292a2244ec68b878b07921a7c289857b0a4a12f420185cd21950f2632885130b1e11b4968953f272a23641e4951eaa231944289858f08da1cac72f967702fe248c58b88c527ee15ec29a55058b1e11b4a8285130ca24f5ca7e890312121cac3e5916b12321e0cafc870107922022a82c7d51a5553f6289931088b7116ca79cd0d29c31f54657445b88b61c5636e871488b760f4236873708b632ec65b8ecd227632c222dd4cb29c21b0c9ef800d0a42008c22d840d06260ac2006c7170e6e0032a75c76d0f5953862c7846d0e6e1f54694913b0c9e510c68b89030f161f8419194db1895535ea6b8d24a9b71e743e554d78bde44ec68854cb991a321c6458c9308da532c64894c308da3b343628c8929ab1e6ca4354cb990e1cdc89d8c891d9a530e9f08c8ea94f1f5463a549192420c8c9e88c3ea90f144c2369607262151ee395913a8e2b1adc89b91410e2943762bd92d8a1ab1e2c3279242a023437486a860b202123fe5f48bdd17ca23fc5f18ecd17bd51ae3058d0ea8cf1f5457b43d58c4e1dfc1ea9314a8b3023c9d980430231514e1dc8208a89b3434b238d24a88b2b1c1108b108d5f604c68642ab8d5e0aaaa1fc6650a414f7e38b974083230644aa34e6f8f8639ba917c0f726010aaea7992b7055616a281ec73b27bd2ade390911e90af11f455b42a7a07a06d4080922f020901ee01882c103fe01ec42b82a6a87b50f45428397189550f61cc83a3149950e6b748be8a0cb132483254338e4248e28dcc3f123714f369e6836085ff03f417f87770b855086a078360859301e4164541f8b121b9ca0dc317093d50662f89152a81f1ddca6652fb8c4a4c5278bc62725f539067208f17027624daa00c7b127f31dbca6653cd8eee171a9c8c0fd26a54e361fb82e6a7170fdc042872905dd4e2606c94f4a70b03f41fa97d30eee0d729b5c0d13019410e2e9905aa07f40fc34d9042a6cb1c8c1b6535f88da3b329adc48722514c8e32f873b2a21482e06885c890c30f9c401437d92062434442886110ee0df2784c78f1a2d3aa67548eaf2e6643921dbc0f71e121ddc2e183b7233f0c5c9054ea9a646467c75453578e4a12343199486a6a718d42e4535181ae6032101c65d04061a0a9a0c4150f5916b6312862d0b594cfe3df8440a6775f7c910533580f2000a997c03f00d14be626398309eef436c87384c321d91076779841d30a63dda970d42f19be17b466a414f9176053a968c5132b154b3639182e89fdb43cc2e345ab8b2233322d4c5ab0b513b8e0fa86310d7d16a62d48024929f3b8c4a78ee70a663fb2963c5892d0d4af6a6998430d0d155e2ab92ac844b19641124f75a19a5b948fd4eff8e3a199c156870e812304ec048441db0a60fec20e8eff1ee94aee2e897c4a54f33f4697846b1a7d482e3e2920b03a611028bed17d0f5d4a363629392a4731dfc91c528188160f941ed525f87a6276a0c7c18f0215481e01f849c86ff0dfc13250bd8b4617927cdd0bd2eb2417a7cbc0031f2e0afc7cd4c5798ae481c52d85ef14a5481e2f885fd18c5315e5288c570bee31727c3cf87000547fe5af8b51072628c28fdc029014e04fc02d5091899242428b1c3f304720d8a848d269005a606a7f7c51723f65d32765c62f0b0e1e82124c7270dce0924b6593b89d730ea499748bd876a5baa3d0c561223a156a307c0dd0b1a11b49c8430d8d4e261210cc59102fe397a107c3f7041e4f8459e420f87ee3afc59c8219163e4804596820f165616341f98ad707d22bd418e878b0c9e1f8446984b529ee2c5a112c23d061908661fb82191d7e2ce210cc3f724022cb49f08b3d0f16083c595858d07e62b5c1f48af5063a10a43078b16841f1f1410785c9041e1f142e080d107ee083c3078b17044a2c7c1f98ad707d22bd418e83ef160e480459687c30b1616742cf8f7906262ce423482190f422cf43c58429866a193c8b14219963e2ccc18e8b3f0a4a0864289886d212210a48e847a18a4240e2307c589240508662c893e129fa2cf2107c3f7044a2c7c3e1820f04321824a0587a112060c4c81c8b3d240a2c5c30783351d722ce23d0c3f724022cb410c8591041e0fcc56b83e915ea0c743d0864d0cbe1f843c58b3c8f430864304925f041d08661fb87c51666167410c85c28c1f196432f8b39167a0cd6363864f1edd08661fb8b330b3a083c1f48af507de2c1c1f98ad70f8a0344024821915d6175c19a886d23a23acc8f2821701ce256c22696c52d3e0ab433382148baf) (q (ReplayFast.packedGroup 6 0x103e366840eade750f461553dba4ea100c3bf83f510064f6ab61d6c318555bc69e88c44addf4f4456e56e982f605fca5f8d1eadcb51943cc8ee2adc72ea41d08a4cadb3297c1d08bbcad9f297c1cd93d1183d5b2e2c89814ad871f5462555278c5a1674a9354c9871e2994a64839b07ce2ffc61556b7a87a5b3c65d53cd85424ae288cc3f30b8e4f342d0859f048a4462b5acc9319760ff4625543983a61f4240ed43910395a5eb4b8d169fdf182c7f74f3b9e765ad4297852d1e695ad684e85331e713cee79d90af0a62427ab52d6e126ba5f4ab50c0fd1d715a7e5f48a390bee2f7a9edc63501fa0bfc9a994cd00964f6ab4ccd2514fe17dc68852b79a3e29f42fb8d0ea417167495b4a139426361c43b845f24164742b43c79123ed59fe1fe91eb25d2301aa1cd43918560e545e45439873e50e250aca1517d10bb61fb82ecace701a414a566f83aa5e52950c7730eee4a8250ac22117091abeaf68a148807100c35791d388160f94bf591d2ac8f24d41b055e183d2070aaedc1f9077a576aa79c40b29b20ed40e795da8d5f459c35794f2ab3b0abc20755058e6e4b3ca77c76d0f95514e2c39505156d1abe8b384030d5e32d465d959d15ee514c4308bc901ba59e4658980d11ba21dca779545185521863c08860ab3b32ecb329453995a11b4b3c8cb11d9a35669f08cb68d5f100cc1d964728a61f545f486af2cf2345c2c693e12a8a34a46ac8c4aa8a7591caf0983b08061e041f3967910061f5458b944d1a2e1634a2985b901a20ee4a62545387ce1e044018d0111b2230ca2986251a3e56745c280790a76143c289800d1a5559a613f8752a8a724241f38781262a34ac9a1821728a5591e7e995e0ac5318c41f594b3262a0ce2af0d6472bc204143ea8a85162e17840f094af2bd6100c24a944d1f3e58a41e19649882a49eaaf0d6473076100c9f096492cca1f545428be91a52347ca2680d90c9e163c2dc88d3189e5784625566587d6200c3b58186ac8f100c3c083e710061254b0887d5150a513458b81e12cf258a65428d1714f6409c0e88fe7022255146255611865a061aa3ed375073a51f2af6c0dd01ae28e2aeac6652c21567619683b914b154ae394836c8fa75e14b52861e8807459c201460f91b6603228fc7370a3e1f4a201d4af2a56100c3078d0729e618949f093d10c86342461f864f06461044b7b869f0fa21dbc3b28d0b0e561cfcbc2913502f64da45bc460f8c1e100cab7c6252dee1dbca93d5272f091b0691086c0a3970c8c9ca4e5f87e218ac96c95ed0f8e1d2c20891ca9363567465648ff8e6e483c3e5876f03ae1872307d52b080618944d8860f26ca397cc1e460f880655bc31293e1136254acc1e88ff063a183c3ea95d51959183e6808d171a522c5c3c5864f0c1d397e9f0956d0c4a397c3ce91f6aadf55bca95840327c260f4af694b32af2397caf8c79d08321f3aaf6c76912ed397eab98e5f195a32ecaeaccb126be32da72fc7d51a2e312c695858d07fa397aacec269196155e62d18976aae72d943ea8b84aadf100cab6c7370f96483c3b7954783ae5e12440c2a11101397e32882a11cbd54fe97e9578aa5f221cb9d81c6aa5754ac20187912a5b18948fb552ba95e32348658c85190e11b464993e1191e3b34b8a8c88a487193c191878d248647aaa91c8771425547e06e839523dd5466326829b0819545e3ba832f2a230ac4206550580e606a40ee8ecea9af4f8458954cf83f23b3a2a0c3150e421cdca488753226a150420894eb0e19532e1d08395149952463b292c2a8cf0fcc9b287810e421cdca3383130ea6154cb7e54678e6e1c8400685410e9d1e8631785870e425a843d09467010d521e401922b8c5e161c390864b2d4248ac3d09467803a14a298ecf6701ae4c72972c62f0b0e191c0e9920e880752bc20152d19a561f5465c5275a8ce2c5a89bcbe921bb1f545e450cba94e324a784c0d9072647ba771d2212de1397e19183cb11022224395892122763c22176c729010a0bb2681c263226d1b36ba484592f75100e8b38402881f49d4a1f840c8807100c67c8c8519ea103c65693e11cbe163c67d8d0119fa193c36287850d9a33fc49787e11a06236c49e872b29ca30f43e587710f3633dc2f7980d0f5e03441c7839525ca2f6a72fc32327a230f2681c9210fc2247c481963326f20a6c1508217038a2dda366cd0119fa1e1467d864f0b1e23ec61e83231242222447d8c3d06461cdc90787cb07f61db4366840c881f1f546804403a996100c2078a818822460a347c3230f122482207cee3081e341468f966f1a363b34b8a8d0e881f3b8c865840f1a16343468486c50f0a1a3ca728c3f0646535c32885131242202448f89090e024dcc993829b16f2085c0e2468f9a161944289872b2cee247ca4885912e2a340a207c58f081e34ac694865115021b0c72f872b0d1e5394b908c4b170a0c8ca6793729cbf19442899677123e4f4462583230f1a2482540c6510b1e11b49eb948712061e0c3ce87e10646312a207c58f08da103c3628d270ca22a0439594e5188e0c8c3c487a727292a0632885130b1e11b472f967702fe247c58988d72ef6528c2fe8a80881f163c236840f29fa586ca43872b0bde1e743cd92d11a25103e2368d270c9e1e147668d871a2a0c8c2078c48a1971cdc86590dd29af164489d8d02a1bb) (ReplayFast.packedGroup 6 0x29f495b839b191a346c8c183fb22e24ba41e54c8d87da1b143d7893f110e0f2c1fd97ec95074e843bf862d27a25ecc1f6931510062a0c68e8cff0bee0e6c2ce978500f24f840bd8d270d8a1ebc49f8831034a07748b44c8b962a2c3c513c2a1136b1674bc289db02f6143c1e893672571249631696ef187a3124621857785421674bc289db02f6143c49292b886e74e84bd98a2716fa2dec5c18b550bee0e6c2ce978527c2276c0bd8b810a1e1b143d7893f110e2474a1895552ced0a7e3bf92b327a25ecc14f83730aee2c3467b8d1502fe4dcc89b85130b1624922bbc3230b2215dc0bf93e1136a297e32882a11da526d65418d270bee0e6c347c64f0d8a51522ecc93d0f5d15de5848d19162914e615094fa86e75bbc6208c3d18920c960bf8591226d0a7e5598b7b16ee2e0c5aa817f0b2243e4328868f11e1077e60984030efe095c31692b314fe2d8457781df177a08849f093d12656323c60f96d9053b0c6c4eb41df88061dfc31692b316c24e846448787136a26dc1f683b727a2200c98a96cf14be307c6428c910bee044403c8651064a322c2ce978527c2276c0bd8c8f0a1e249436292b92cee1ebc14f829d0e5624fc49e87d1120a20c445f887911be0fec33881a50a720dcc8b8846503be446c2bb85d8864b04444da89b7064a530a609c4030efe095c31692b3274229fcb518e5f1fa60fc45098b11262a4f446468c13063a33ec5be8a7d1a1e310c11083a12c42275c4368d1b10f2348a67dc31d2f6633ec1108d21072a58844eb887310da246c43c90f50ca24dcca1d859119ed43d65418d151a4e348e9d291709a43310461e8c490b22346687a937299f70c74bd98a2716f62ddc5c18b550742164432885132c6e38eca7d88f110f618541e3917098272f7c5a28bdb17c2304c5d4859126e61944347891e991b32245b08c8b177a324460f8591044260a2588c77f2e6129fe8ad8be3191a095c201916f16224cac53f4b7f877a10fa53fc4030efe095c31692b316fe4e84688878714fe5a641d080d523a241cc439886d0d86246c4428cfb0f864f84690831725ea4f7c39593771a4533ee20193a11a2218b418e877f10064c5467d8d2305425fc46ac817b0fa634628b7c403274234443c3862d191a456c5f1831d04ae1dfcb518e5f1de20fc467d8d1916fe4c542c88d230542144ca7d86552519456e12b8c8d2de20c8c1f684030efe18b49d08803262a4d946888cfb1a462dfc1508a131622356468c859d2f0a4f844ed817b1a42143c32a89250e013566289859102fe45bc30a4a138c5a4d943bf83ed100607dc07e96a51312071a12bc40304ae284c4e48a8494271f5412b8a6508062726316980e938f1e1c18e864f0d8a284a4a4c58b2ee51b369d28d12872f55b492f4327acaa276a12bc403274218b41cb81290efe60f412b95eb064e57143668cbb170a28545f481e101aa0d344398875121220dc0d497af00f234042c3945308be51a49a186c31a56214639b874e8d9b1f546588b65179217dc3c3822101aa0d3443b894927b50c9e09482572bd60e5c201832719762fa464981e101aa5ba48ad432784ae04a4af5983d08064e841cb87d5196231d45e485f70f0e035493a907284af60f420193a10c5a0e5c3bf93650d9a0f9c4308ed1262a095c65d97af03c2489c6958d011a2e0f9c0cb8d1f0b22144c2b6817b2b920c9c0888c4a8adb4f9430a4327865a0f9ca6c95b903b2008c293808d1dcd095e09482570746532212bd3a10c5a4d940cb88612ae61dfc1f3931502521f546568cb900f20c9c2ce978504ae4f84aa289db02f607540478cb72d1a143c91089251dca3b8436296770d363bac13b8eda864f55ccaa28cb9196632b465889c7139204a4615968d1ab20c962c885130ca21e1c2fb86c50f5e24fc4a38905117e247449887e326f2510c29c87012cee0c94193822308ca5ca42b6829d10011b36c1e812910a232ec36695f128791b36201839719265ba49d08d17170a1b34ab6859d2f0a59fc625879d133d1b36201839719265ba49d08d17170a1b34b3f95f118951b3620193a11a2e347c2c88c9319761dfc97286cd0e2a1e746949243189521460948851073657c4b7950cb933e5e12428c403274260f4ab987d5196231d42fb8787219655b465c93e113b619441508cb70a1e1b144288700a197100c9d08397307a1f5465887870bee31d4ab98cb302fe432cb7b8cb92d860a843ce920b127e4f6e3d792758d8a3562905c8872cb60fec1e75137a7e64dca865c403274232c4659859118ea1dfc39b871725ca1b3438a876d0f3a32dc3878c2b0c9e0a6c1918ed3a93a1d8a1cbd5df27b649d420193a10efe60f4865877f29660e5c9d081292d3e0c6cb4b85f719762e1455c886d10f23b4c8b88c9307f6482c8c192b72d9634a2865d4b3072e58a48659697226e55ccb10822110da21e47698c0719760fec8c196fc872f0e6c1cb8cbaadef55ccb3fd67f064632e432882a126d20f44395888910fa1f441fd8c06abbf4f6c93a840327421dfcc1e96f707d658a4aef8c4b0bee3102b7bd6c3307a100c3bf94b30f3a1b34b7c918321965bdc09495eb2ae644dc11091c710e62174b7e8cbb1a56108cb4956fd863a1f544eb8cb6adf30fecb7bd0cb025257acab99137063a08848e3886d110a0f2c15092d08d9b1cdc38b956d25ca)))) (q (q (ReplayFast.packedGroup 6 0x1b2c6528aa31cbe3c246b84c278c621b2436593e12be231a43be871f22ae1f5461b4b8da7c2309c36486cb0d8634d45c68c9b164e597c6ae831705420ad45138d2f011a3fd269ac3950faa34d467483f9160631fc3be871f21f64e3c123951f0c4a57d269ac31b072a0c5c51391af0e3e5a44b0c8d35163610442338a1311fa4db269ac395048e183ca8f84671a76485469a561995e6325c06e9618a35f2cd465291af1a7d309e36495f10d86309c62c8ae7063a03743ea8c37062e289c62884670f524db2b2fd3e12cb71f5466842ff8c6a03f483882ff0b86168411b55eba0524c0291cd37f0d4e343a880c72924713fd603c8f289d4b134474b4e9d9fea440474e84d91d49577e1e194110531572e0c9830c9e4b0a8403c8f24ab932dbc67582a118f956c61cc839b14dd560e3ea8bd2861b18b42ce830d0c4155ce06b8002aa9f1df439290faaa5f0a8478f552b820a000aa8cc0dd0005541e312895a8c1f5c2406e860f10e953ee22b833d096d352e2f985f91a95536e0f492d2a9930e54a6454d983e61102549c5ff0bf22a4aa6bd51d176653261cc8bd2870f040c05e83868e0f1dcc38387ca895f0fdc25754c3aa9e0a4aa4ec7870f0a52363ea8cda971b2de43648b8c870f10641c354698086011c0e654558b424fbaa29c3a101b217f4a4654458c62455aa1ec7c30e6550ee3269506a7e70904be851b9862246e29f7c243046200929f2d0f32351249606196da8d0b1a14344877312494f6e32d865d19194dde21787c6a56f0fd4b5444938032124c67d92b6a6cf0fe47684cfb8d865bb43be86810ee61db467d53618d864ee44a88680a63702f40808047256d4b56aae82eaa56f1b0c344868309262542810ce911f4a04fc81052a3891a4c6cae0528d88fe4cda93ac65d01e9487632d921ca4bf33a46678b0114de33645b78ceb18fa4d4432a82a126c22362921d1592b9548ee3618cf70d8a48242c48a7119b633bc9198f0d19a148ce3288b7116064d4446c891b1e6e3314764920b83ba19228e0c51319c53cde503872123823b2a6a6c4bd011a3cda19bc3372fee352a54ad20b1a9a17dc54a520b8bfa17bc54d52098b12560c91d8a08a3c71f548ebcce90d9232d28e0c72b27dd46fe39b94daa2df0c4c96a515b88f25ac289bd2093085446e31287c6a1eb0f942039666a07707e463750298b3a189c4ad80bf0c413b8eb6d97930a193b4e0f886469a471c5c39a874e9a4300ec2e34d1d8e423b2a646c0ff191911f63198d1d0b86170423e80f49a3b18cc2cf90f301ea123c2e44d1b9a2217bc6834a078e42281a68cd03b0b8528e62fe85f91471343e81484990b3533ee7a885c6947b33ec51e85f717ed33ee2f785fd147d33de18992cc992318c40f592ee991f02fc0ca4c8d81da009219bc5f70bde2a4a08dc3370235322e3ea8ce8871b0ccc1f595c9082a0e322dbc58d01ba47042db4c1387d256c2606c5872716094c793804b307124963e085c08cc32494b7145a58b4a19825fcc0bf02052dfe623839517c92a0e1de939e94ff163cb2991d094fb1cd497a4a5f862e289e39091e2942b5ec40d143ed87da5fb2509c1f916fd0dd6191811122e20dd443d80d12a5d271e14d81c4936b0fdc042863703911b3639091028d8318bca95468f8d824a8a186c30d0a45173e191840f854235621c6c1d50719100e0f08854864f1cdc38b840e83bf459c20182570aee077c6498d2504ae100c3bf862d27424f449598d1718962e1419185cf162e5ba419383ed17d2285420891831a52193c3478d1f0b3a567c90788892fe234aa347c3230f1e164452f920f1a550c9eb7493a11a2e18b43bf8803262a340469582a11ab20f4468f888b12360c9a2e7c1df1926095c9e88c4b0646100c9d08d170f1e1dfc31692b31a4a397c7e983f11426347c542931517d228542c883931a56471c328923283bf095c0ef84030aef1dfc316840b07ca5fac3e88bf908790edebf592d286e7143c606429f87de4e1a0efca7f04ae304c0ef829f06e64f4420183b70aee1a3c19186cd136a0c8c1108395068a275c436888527c2349c68d97f10b3a173a4daca47144e2f82366c77f0c5a4acc9d089c7136a1b345ef49b5864608841ca89d7136a346a4e3c7170e6e1e6432f8ee3207126d62ce9785241e05ec8eb46cd8c5a1dfc98a92b317c21674bc2851f2656483c0ea808d17b628e4217807907360444770468faa4e310a2bbcac7288a2b7418e839513ae535a1dbc77f0c5a4acca938b7c86e7095c9e88a7f1826077c14f84030efe095c31692b327425ecc1b983b70aee1a3c0bf86cd0b222f7c68a8221072a5b22366c17f06464f8452f8a471a4e08841ca89d68d1f2b1c5869445162a1644c14457783be29fc20193a118260a7c316877f04ae4acc1b983b706465ecc2bb817f0d1e16445ef8221072a275c36691be8d1f05fc20193a104ae4f84a3d868f124b0e6c1ca8a388d1f0c8c3478221287654648bb468fad3e1a3c5f245778e2e1cdc5638b0d288a0e542c8943b13ae1934b728b12876f5ecc5d48c41063a08842c893e1188e193cb2f4373968a2dec5aa8591072a4f844e38b80853f100c3bf82570c5a4acc9d083ed076e4f444019315053e0dcc4928323191626d46878cf70aee34524dac3230efe18b495993d107da4c541b993a12f662a0c15089b50646) (q (ReplayFast.packedGroup 6 0x5bb49f08fd327420f0c25d87d516ca32e465b8c752b4e0a8415b82651c89023e361808f187e2782047c37513c223f41868395031657c43ea808f17062c5467f8cb900f22932047c8fd031627841ba830d0faa0c6c3d386550cc228bc0478b6527425d845bd872b290a558c4ed8b7c945f27841ba830d06361e9c32a86610faa23f40c58af727425d84586872b290a558c4ed8b0e811f27841ba830d06361b0c47e818b0c5a1e9c32a86610faa1c7c249808f072a5bb4af887a500f2569c87991a9145e149c52683c31c8632ca526c71f0c5a124c36195a721e65bb48d48a8a945f1c7c31684930d86569c87996ed23520094ae597d915160fe2330c7d511fa062c5848b77195a1024bb08c850e564da4ab1817f13b633e2186c18b06ea23f44f086c30e3e5bb43bf95f10f4a31245aa8add187a5b9cad38079011e0094879862d2352198452680d5000602fc1868c430a4e144c77c8f3902fe1f1c1e183e5183d27860c581de8f4f062c9f08b1317020dd467e80792be2349c0ef8c470faa2b9a1bac8fd0316077c38f86c32545062e47e93e10d961b240c58c1106ea476c5c643758d961b2460886c3187e1b2456986cb18225b9c1ba808f0f4e1b245a68bf100f21b2c60886c30e3e569c3ea8bd508122f1415b8f2886eb1b243658c1103b71b0c643418b91fa1dfc0ed863528c223f40ed86350efe57c43d286c31fa60dd438f96ed09262784aaf91db14660f0c38f86c927c21b0cad382b7004a062c29387d519de3314bee939919c50dd60ed88fd1fa61b2c9f095f12b6e34bc36486cb1fa62a8caf88c690c6a07dc1f8831703860fec9d085771ad20dd465248558faa33120edc8fd0d86076c61f862d0e461b2c3bf93e10faa44d48eb41db8f4e4f8447e8c4503b60e543618c870e3e18b424996ed0d9257c4ad390f3235221545cf8b3b1a8601e43ea8a8b19dd215647e871f0d86569cb768c8727c2215455e8b1b05661f54581840915e607c4150852313b62cc428997b12035215647e871f0c5a124c36195a721e65bb48d48395190e4f843ea93a114ae2b9c03c8a2f172a0444bd8885495cf23f4316871f0efe1f1c24986c32b4e43ccb7691a9072a321c04793e12be21e9454583f907860e5c29191c11e712a2e38f86c32b4e0c5c24f84110af601a43e7982b0eda085c99b8b8708be4f044394a578e3e1b0c31684932b4e43ccb7691a91712331454584092706325c4368523110a276cbf8817f1a75076e38f862d09261b0c643808f2dda1b24af88ae716ba569c87980252352295c06a8c5100f2000c3ea931b017e30dc20881f103b5321e38f8587091a289c88f91bb2c0131169f086cb0d922cd4af88c691af22e6c18d88fd274235a46138d3f0faa01e48eb8577194a0a846ac8d7126560c34551817b22b9309e3618a27062e34ba5a2c11d243923f65a288fd188a0fdc6134c45968a23f436181df187f1c8c92e4b7f8c4a1c1a5bcd2d505cd2d1647e93e1168a0fdc318938f0d964f8418987d523ae1044af04b458e461b243658b7f168a2de46ab4b7f8e461b243658b7918212d163918b4516f33afc1898f79047a2c94c0b82ee968b17e436486cb2be231a41ca831b0faa2de247ec7a7168a23f49f08b7f17ca1b145f187d508122f225bfcb4511fa2dfc1f58c278c62308e9c781de96ff2d1447e93e12be22dfc3628c231a0e1024a704c23abe24f8447e8b4516fe1b143d28c23072a077c3ea840915ee4b44bbf865510da313c2c78cb30c4a489a611d5f1188a1f542048c2a96ff311c5bf8d09162603743ea977f196e21d446d95fd032260348b98d64968b1e9c36486cb11fa4f845a28c1108122e363ea8bd4968b1b2436588fd27c22d1431883eb271e05246454b45968a1b2436588fd27c2355c204965a968b1b2436588fd27c257c43618b45072a0c6c3ea8b7908122c0c67780dd2efe4db4439845f08ce246c99b8cc50c9a3cda204c71f0efa1b0c18b83e5093e445c204843c96f31b2436586c3166a475c06e831726da289c5b0c467254d2d165738b5d18d203743ea877d0e3e30dc9f195db0c5e04146288aef811a4cd2559c2b3289523f63d388fd2be2077c9f086c31566291c5f28bdd168a2ea45de82a10caa1f5438f878d06462f2497a83170e56289c37e936925da247c0bd89212f0a163c5f04ab3956618c4af887a511fa077c3be871f22ae2074a7095f103be1c7c36196710efa18c48ab8aef06361f5463a8b6101b25b5c5324b61a6da47bc22f8cb3266e1c1e3b6870695df1f546154ab391fa077c9f086c30e3e2e3418d8ab31a122de46438b0b1a1619543ea8caf062e5d84513872b25da4da40bd817f2f0a3412559c8fd171a077c55983f9294e1f5457b938f2a3e18946594ab391fa2e341ca86c303be1c7cad382b7062e289c0468aef16c22acc307971516f52d8618b8411142604143578f9695df2d845778c8501ba01e42088003142604125c6d5f103be4f8461f8c4916aa2b7460f8c4705421f5432a8c2b2ec21cac37e87a91846247a47ec7a7171a1b2436593e10d8630445a6871f0faa569c5ea82b7062e289c20895e11426023408288fd1f2d2e365c68c270c621b2436593e11936355c709965e99370c6c1ca86310d924f8464d87d52ce23314233936d01b25b5c5384d2f8d964f848f14c9b8c625dec1f8938f0d92) (ReplayFast.packedGroup 6 0x58845b84763928a244c49f8887127a349c3b18d3b894a34ec34e4d59a63e167c25f92c697771bcc85c4a578de6295a5a1ca47146e2d0c5dd811105423f7c684907a95e719546934685890e2bcc342828121711cb65358bcf194a2bf2254c6550e5a12a434e4d3f8caa1cbcb9c4d3b8e56237c43c8a372aa62e5232ed4712dce1ba432e82652ce534d67ca84ba9a5f0b9c17790ef2f151e9e3d287a72f99349e49f886f127a546c6274d0ba5be4f6c6e24d09824e007c1594d07956e462c2c387211e6e1d4c682d41124420a2478c4cffa346192267dccc510c2462cbee965499f31c8c1f98ed096bb1bb45ae4cf78dd230fa65bc6572439280664d8a0097cb1dc45f243858dce0e12492c5bd124932ce3798cf6994b0e4c9c14ab78b0e2ada64dc65b2519325e2cf919299171ba4c154227804e089a239c6291d6d00ae01584729127015444942f181460bc2643c03f2d6104860558120990b0fec7be490180362402495c71d12552a5654a96ac98ff23f4bab4c6999a650ac5394653af0659ba176c2ed2cd64a62230c4610ca619c262fc6dd217131263ea8bca988f023c52383c10f120c6c8bf87ae988724fc621893c988b31142fe85f914c9311653485ff195d310e328858d2e4e58d25e0c5ff178130f63b792a0984f1c8c7684c23a4f60764bb54c1f8a4640a25f2c77721952f8e8f08be1809212725ebd16314b203fc3bb88572d651b5631985c723261b5422f94a106bd2f162c6961a978317cc5354bbd883e077a5dbc22f047e0d64b314b9f8f4a533453d46d5865e323436a96b2972b04447b691708b5716ac6654b8f804a07bc1d14489891211e46469656971308f4188829897070a6c89c4b8199b260346674b7d877259025bbc3232fdd2d761208b5d07720d7c1ad80e528792d763ba832f06624ee4b0742db85b6022a5aac45f2ee12d361cd8bd69693049cbc185a129992cee98b93192bd611e42914b3183b205da58dc1670c95122e121848a962b07e49ce4b138816460a587c0dd30192c36b87843c96131dbc8fb4af3a7ba167c98f43a382f202f40bb4385890e580207ac5c3070a03d2047c3a30d862bcc2c4808e95e71c8caa04ae78822536a545c7890f0a31a252bd7e321de0b9a440c4110fca08b496997eb05712156189872307e6243c8778239298508b600d822d2e3d1f961f7872325aa07121d1c3a32eea023a3b1ca47179e2f045a4947f175d1d063628a98838710440f481c30e821f421d1d3e1011e1b0c1d1871f0b122b741748733241200649fb8643182e19243e2827d050e074c0e881cf24d6033e06787ce88c709f428643d39cf23bb473b8ff287474f8404783d3304e2b742c492d92ce20e8c23195f10faa29bc6678cd9186a5df4b088bd288c71b1454a83388747215419b83a32be2102404784c10faa29bc6748ccf2b92336461a8cc318fa33ac5b781110b1a0c8c32a939510121d8c497853908c6217448d87e511c614c416386fd06ee5cdc9e348558d8a2a5442a86c52be210243ea8cdb186e31fc677888119a10f4e9f0808f15ba2a2c1e9808d14ae1b0c9048ae70faa57c46618a6f19b230d46678ce916de2c0403c811101ae45840018695126a5e0c1328eda95cf4f840478add0b121b0c36287d514e2336c677923319a10f4e3908ecb10c20f4a545d3e1011e295caf88a8b15ba1f545738a6f19b230d46678ce91602497c08880d70d224582573c08f27c2295c91d8add8b122b4e5db927a95171624b304a578b121b0c18b82e90f823b4a1d1d5f11516295c9f586c5074630d255ec789171d10263c2840895471dd4197833127725812545ca570d8a56c252bd5f103164fac1d18c36949b250cae34a2f86760f9c12095b9017e04aa4f0d48f148d23f647e839507322f5247ecc37073e2ed21f6d16903a60fb245ec317052f0a64a588296910316343288323272d1ea60ec85e88f4f0e6c1d18ada8e0f15e49be44939bae05e21dac32f2c8d076e3ae8676811f076c9f0808f076a57c4361849304823a0c32687750eda44f43ea8c2b16ca32e43e587cf0e560fec20b8c750646220229cc3230a71124e0ef81dba7c2023c1da86c303b6124c330c71f049709047f28e830eea092a249c6cb27c2023c1da81db117a478a1dad5f10d860dd61f98723121e08e418990ef05de0a4c14883b92821076e1ba81db0d92023c9f095f10d8618b41da871f2dda124cb59913d0482569c7418c8d02564dfc42a87d5186e2c0c6778c7f2fba336c38383231ab2338a204c7870f12317a1dac37503b61b24365808f27c257c459a8b9b18d235e469f888300f22a8c3ea839b23ae0ed4a79808d056a54bc6524375811e076c61386330e421b0c24693572c0203b467d41dba95e1b2404793e10d86076c38f8241222a3a0cb2c93b30eea0124bb6913d10aa1f546688b0316e229c4186c0792ae5076ea5786c90d96023c9f08d57166a2e6c69f849508ce01e43ea87a923ae0ed40468f3483170e641cd8a70811f4f84047818b17ca1b145f188fd03b6476c86e41db811e062c5638a4711fa4f845f286c517c61b0c38f96ed0caa076c5ed87d517924e84204976117be2ef439585230432276c5f041db8316023c9f08be50d8a2f8c0ed88fc811f062c47e808f0c6a0c341fb8c22861b062c3d295f1011e23f44f091db103a1b0c3bf871f2abe))) (q (ReplayFast.packedGroup 6 0xdcb7a8a471466023c3c4831b0f5e24fc3ea8c68802f1f5400b40c78dd20dd205dd5ed0d5e2b1a00bc037011e577400b80c7185e292c6188c2b0b1a566461a93e10dd230dc05d84a50f5e439c519967b0435031e00b95dd006e023c3d280c702fa0e6cb5b93e111c224445348a7114d6195425280d38d420dbc9e340c7802e577401b808f0f5e24fc43788d5018e32c46658a6b2796018c66c8bcf0e3e0904074872d16aa2bf2063c08f2bba1ebc49e88df10f22514489893f11aa005c01b80c727c2034c2c6915308be05140a5c2410e5905160ef95990bb9034e5348cd104a232ba063d5dd0f5e24f43d283c318be051200bd5dd006e023c00b8c2f149630c49f08cb30de62d4c05d87af071e28cc0638c350e3e090410d80e92b4e276410493b30f4e0acc61688531839031e61b858918623b34236845f185a1c8455b918b01d2293205dc93f11aa454c9a8937508be2b6c5d3821b029630d200bd5dd006e005c1c78a3307364f843798a6914e229ac2c68cb30caa289405d95b10482086c104845f2396297205dc6550b1a3b34236845f14ce21848c58a5d0a1e14e200bd3e1011e57743d7893f123a21bc4828037002e332c66d8a6b0caa1bcc6598063179e031c65f870b19b21c7c120821b206a4d740748733056628bc5794063863658e200bc08f2bba1ebc49e88df10f22514489893f123a235448280370176005c49f88d522a6117c379821b00c632cc069421b8e3e4452031d62b127a237c08893c7094224fc46a93510de66034068915308be16344988e3b0632018c1ae836105021624283406387ea0f9c576401799a2195425486f3196616245b48017199e1c7cab487332b4e1cac51786fd054231da00bccb316d216243798cd10caa29a408884c126f24f5c00b8afb1e6e32f404680791eae3bac296812703aa3d4c01080c900c5005e111821b0222273c4e6878107ea58a44018c77197a0c8c150846506ee1bf4b9b80168177023c3d283c30492163419493512efa1bcc5628e0d296602ea194ca7118b628da124c3c314d21bcc65980bb8b1202ea0c5cff102be5e440e88fc11d6204fc81741458f4a0f0c0a28a6914e228dc2c68c5a828b0514bc88b4c82fb235448295dd011e0e3c51993e102fa30bc5258c31186e16349a8865512621e9c18c928f042e09049938c3482fb0e3c482818b073619545348a6b0b1a38ec52e8209042e090499395b082970fd46214145969a5e0c0e8902081d31e0495b40d3923a29a45388a6f25fa195453380c78e42440c79b40bb82223f7c09381d503b25e0c0638d0907c63ea49fb8a1d1685014e3798c3f01d2092201bc08f27c210243ea803718725a146778a7319ba0e6c3d78945127a244c43c88df2eea32e42528b950bb60fec3ae939b0d3900de3ea93e1011e014c1c78a3306ce5dd467c80370c7a30d201bcc37186230ac204808f0b2630c461584a514660e3c04793850f4e00dc488890501764f5a01bcb5301a630c461584a50caa292c1c786a10d3a1cbc05d803727ae22cc48584ed106e05140a581a881a701cc03c8ab7185902ee5a98c2b08d230b42c38ab723162184a089221183a0ad4150908309b63a1201bc9a9134e24149bc93d708c2085c01b821b290208244248c1d0fae1654069810f02fa0ca405d436794660e3c204818b19f25dd41b3863d848219721b3c7d5073629acad881df06ce164e22f93d7121622dc27583698af63c321b3c39b14d6129432a8a33071e0d9c48889150b26238c3b083690bb50d9e519838f073629ac25286550d421a741b3836f0e56164c47085db0b16164453695470fa1164e48289312d06162c53386d505ff161c67f8ab680a71f549f08409011e1e943d78945116a244c02982ff186e30c432a871f0dd25bb434284bb1856274c252845f215644541e142ff80a6023c9f084090f5e251448988b50faa164c38f86e92b4e18f422f848d0fc60bfc1208375276651c43268ed107ce0adc4a38af313a633145b88b032fba01e47954af396d632fc57e885318f1274e25284eb305a1a724a3cb65195a2bdc63a885380f20a8479547e3811e014c3d286e90ec70f0c85c463d88121f543d785930dd21c7c88a863c8e5b1ba4b00463d927e21bc3d283c30dd2580499b821710a655dc8558bc917aa12945e745938dda1a12029c08f27c210243d78945122624fc48287d500a630dc6188c3518d64f5c22f8d5918561294b41869d185a1cac3908587156e462c3a98d05140d014e04793e108121ebc49f89052eea164c0ef85dd27ae117c02945dd8f5e24f446f8879128a244c3ea8a6f19b233a4128c4a50caa1a74aaa8b9480a7023c9f084090f5e24f446f8945122624fc48e89050faa4de49eb968308c200dc0298cf919f5014e95f8651272233e40298b6b197e462c430850f279a31e2029c4a9094a1a8434e805304a21cac00b8d0714cd005e08885db0bba16542c880170c79164e04784090f5e251c3f1893d128a244c45a893f120a1f54396845f27ae32d45378cd919d227544e98bd3094a13ac08886551a7e12a462786a109da5ca42ca859304a20164400472d811e10243d7862d127e21bc3ea8af30ca21d8c3968d2717aa2c0c6528a709a4f2514489893d1a4e34ec5e44af399d22bcc5e94763811e10243d7862d127e21bc3ea86511de20ce40ef876317aa) (q (ReplayFast.packedGroup 6 0x238448881df19a2129476f836f0bb6162c2d597850c4a186c0ea92211fd500de3d5838f002e023c39180370b5618f4acc830b03bd18f61f98781196643ec9f08a5903be32f4668831908510c3e33085dd06921e24047863d19b22c0466785ef0f5e24fc4828831110e2354477891d301a03443388b6f018e0f9c196886102560c3c661914d0b1201e40bd920b034919c63c083f3006e200c6708cc327c2144cafc8ce902f605fc32a8c7d0e020cb45c14617920a185c2ca81de85db1944482891d0ce24de422f821707721654104825105da59548c5425191aa241418782508b57335c2d546618bba220c00b45dd802e023c3d285530bba0e54a6495e9179e11842c685ef27262f24b0d845f2386160c32ec6f3141117762a983490c7a2f4c5808ccf0bba037443a88db170118f604785530f12005c31e942f03be1ebc49f890527962b54128463d8b2a005a2eecbd316025dfc6674595a7c2164e37992088aa7272400b437b86f609043ba94708a0f123478b44ed9962336430b8cca8617019c379830a8953218c177448990de2e1a240d77f15f9119698c887f2b764632230c5f32b351016b04846711b222d448993e111fa19544e943cba7de552a1bac8d50b1a454ca1d893086cf085c4e9845f0e590c3e2d7830f27b226c2119cffb091208cca1043499fa6005a128c251199d0c3e6678cd9196a58246614251997a5a0c65742238b3a5a020c7c2a1056e3caa00bc7d50446063c00b424ba7422f02111c7d52742088c00b8bc12eea2992111c7d50446005c2ff85f7274232c4124c487061e4c7a111c0170bfe086ebba81de831f1e946228add2d1d05f6a818a1d14d1031e5808c7d2b920c8c1e583d107f605ec0bf8ce1080a5e1201bc62526c9005e01b80172de9018e105823d0e4e0b9c8778d2f0dda0a4200bc06302fa00dc00b80c70dd21c7c0c787d514962b6c61693e115ba4e8489d9691186e30ac617872b242a195423380d7186616ec28993f511b1063e38f86e92b4e18bc2488ecb193600940c78528818f05f401b80170faa292c61a8adb15ba4e840ef8c2f0c2e11ac06b93bc80c7018c00b817d19f2031a031c01724021e9410d823d00c5086e5198017240205f401b87a50faa2e9c5258c3515b62b749d080d500c6077c61782170691018e659806282fb005c1b387d5146600dc00b8ba714964e84abc8c2f18660364b3c91ef1839018e0be8250806f1f54031808f0f1200dc10d87af127e235400b8a7304922c141118cd301ae16ec22f824b029633aa125c46b15ba32e2111c03700c64f84047878904361ebc49f801704461ba438f82410e5a1204ad38c8d26fd088e6778905011e33ac11194428493018c01b80172562334c12486e90cc109260478789043633aca9f86cd198d018e0478789006e086c3d7893f10de005c3ea8a4704364e040688a7300c64dfc66940c7847248041da890f24f6105c15c4053a486040a01bc7d504960dd401b82410e5a51c49f080530f1209243748017011e1dd422f913b0e56031c49f87af071e48041ad40c78c9a235448e8f370df62dfc06385bb29462bfc06b8a6c818f32f42898ccc80a7014c063424b806e1c7c374824b06eb1e9401b86e9011e28cc3b142ed98ee0a845b44037806e0bb41ba808f0f1256c43d7893f11aa1f5400b879b14de2c047b3952d19c10dd601b8017011e1f543c48375073644ec3958add03be11acacc93110b1e143c90a8a6c86eb1ebc49f89050c2e2b740ef42ed802e0bb41b3d13b01d20ca639f93f685db023c3c48a330f5e24fc43787a5078600dc19487d505d90ca604787890f5e24fc48286171776077a176ca6f00c62f4a128c3c306261c8c52b8144806f005c12480370faa1e240478ccf16d229a41cd87af127e247489d872b2c660a84b3c8c76806f1f54124803727c21e240478ccf14d20e6c3d7893f128a24141288caf2d0632f4394823907e61e0418983752e4a0bbc39585530ea5094649f890526f209449eb42ab8c624542128c4c1127e24744a2823907e60c4c48787230de60a6c877972525720a44149872b088e3c3c27b906f2e6e439a124d3a1002d00de3c4808f14661ebc49f886f006e09243ea8ccf16d258845e642499466005c3ea808f0f121ebc49f886f04922f4c9c080d126fd092604787890f5e24fc48293d70447117c2cd4037811e00dc3ea878914661ebc49f891d10de24146678bcd14d219449eb9379194a117c10b8afb05da32f4b418cb3195d00de3ea808f0f1228cc3d7893f10de24143d283c3002e00dc7788223146e2994537831b2d0619449eb893114ce117c319951a844748043c48a330f5e24fc43789050f4a09249bc821702fa088a124cbd3194a2c02111d201127e24143d283c326f2085c0a2417d86261c8c36e95df05dd051618987231a5d00de0478bba802f005cb7a8017044605140be808f27c2102400b821b0f5e24f446f893f11aa00dcac787d504824f84b428cef14e64f1c9a884a5160a32e41fa8aa326d60d82111c7d519b905f69f08409002e086c01b817d2b1e1f54047821b0f5e24fc46a8cef14e63374675864f26a216345828e3b0672320210dc399073629ca0bec14504724f842048017006e023c3d787d5127e23542048cd319de29cc66e8ceb0c9e4d442c68b051c76320409582ab01a245cc6724145802e) (ReplayFast.packedGroup 6 0xf8204bc3f3012d23b65538d5b1ae6329c59c88ed19d9238e49e88e31cb12e563749658960b4c4c25c802316092e3e12094710eea0d7a5b0c78126620d7a57eca6d15fa1b245b04b838dda1cca5b2c8050c8528965c18b6514492c369308b0d09292e0e85f8e9509a6430a5c0d12f0c952dce07b971696cb137c2628e9696ab1f546164b53994e0a845ce4b0d89361db45864b43968632625a6c08b253d2d0e6648c55171651fc6a34b318dba1bcc11c9191028913b66b084ed19392c36407851c960b19947f14afd8d921b2c6ab4a7395fa56cc53990d90996434257ecf7725f2435c26690ce94e7135c26290e494db29b45398d5a95f71b7438b8a2f0e6a559257bc23f269d2bce1328294954729b4b1193431afd29ce233846b1a8129b6234846b1a6529a6b34874e94cf41f484682bf1e85299637983130e46554252bca37163d293600b8324946f326462a8d3d1cce3322517c6dd1fee197c81c8735206d289674c84c9218928761329295051d0c965558a1f153a2a845318aa7151a0c9451845dd965632745c88d331aaa177403c817f1da927865d18b3f1afa35bc6b08ec91a8d05460a6815120452766b3b95bd0df5147628e927893a7144c55049cd95562a745538a8d178a2a5a4d8c9510ef1269e03c931c928f38f4269875a927b479c09f81331ec52456494924d0ebf24543af84e909ba138c74f465dad7a4014a3c865c926f3ffc2fd85ff1655169e32f85a58b4e1694012492d9f72613c7d649158ebe245426f84d71d5d245675184e521b1244e010849a8aa7154c5d1475f8ebe244c26c84db1d61244e75684e121d9244636e84bc91c75cb473448e1822224da3d3c411161918f631e87a6916f1c5c39a868e8cc339843308e651cc522d631691348d271a4c82d813b1fa91a4e0a881391fad1a4634886930d2a42b2348d0550d224182430d0b7214614cc79f481d892a5b1493c47e3892a2ef23ebd06b20ce130c83647a7a15251dc7484763a1be1c3a338c67103bd1d7e86d90d709ce3a82399c04909351ad635a84bc8e5f40cc78d82c120991a86b4a8d6f1ac217b4695469d8d3a1a82376c021003a040a36ad26b06c51b36598843a8aa72e442a98b9c8d431a8474046afa77e4de2350ce7d098639fa34ec69d09b6133c831469da0ca41a2342c029004e000a0f2c0a703c919c674e8ea88cc3136c2648fe88cbb4014a31463d8c7a3a3c2658e8a8c7b134ca3a4617822231b22eecd51022231721bac3752141154e23593bd27b113b61508b9089171944b1e44058336401a1bdc1d908750dd674884c9215108d66e2848d0c661c9483895d300863fb411a8086858f0b1c66743498bfe17cc54c42c78bde3362111cb0102fe3382090c59d0446113431040378f0a1e1c66d4017806e005cb7a40d38ad6048200bc01706ce034a128c217058d09160448fd881a7005c1ba837b002e2b540698375006e005c04787a50692122c12295e923861e1c2f782510809122e3ea8ba7185e122caee8adb0f5e037449f88d509d90d263d28349048a57a48e187870bde609c202c40510390d263be87d5174e30bc24595dd18621c7c9f0955f0f5e163461b8c1d069224f2276cc2f301a30c2069c01701a60dd601b8017011e154c1ba87d50f5630d4617836718621634b0d94af1859122e61785ef18610dd62a98037002e023c3ea8c35185e0d9caee8c310bde1ebc30b893e86931954b954245975e08ce1cf8c30806f00dc119837b002d00de3ea8349006e005c582824506ce3372122c037148e2784119801701a6334c06e85ef188d08ce3ea8233006e005c67582450f02122c1ba86cd100633742768cd327c216546778cb908d63b32276d22f2455122e1228037002e331c1ba8cdd1106122a122c03704662dcc4f08a47063608844eb8244846708cc56a801684671f5411944998c4a1912119c233069233da119c375046512263ae85b8846700dc6638ceb002e337424482330917334c2368ecd048b4f84677423387e618b407b9119299a08cca10859f048a1262244c03719ba1e2400b808f13c2272466984818bde54fa23dd7b92e011186317915086eb0d9c00b4037802e0d9c01b436f8efa5aa21b3d6610b121e6c9f0927b300a308cc2b87a8806f1f5401b430f87724bda176c2ed0bf217cc5fb42ed97be17bc5ee40c79a96346a01bc037002e0dec01b8789002e023c3d280c7072a1eac5e7825127c22b5440e88fd2f02195406995e92c12119c46c88b51226274a069c71f01a5031e01b8349002e023c67b85530f120944a1787af127e251443788b512264f84063891d11aa1ba438f82ed061e0dd4b04875f06363cdc5e5430f979a3344244865506cd0bb66578bc906360dd2128c71f0dd2569c2c48067241248145049603091611ec13d8b8e81a71ba4b7395a72dda4f92063cccb09022f3a01bc0370bba0c3c9f08ce90caa19846678cd9071e0d243c48017011e16540ef84a505da031c470891101a5031e047888704a2218406342ed8f020fcc391916304720c4c40180f32e3d00de18787ab071e19842ee8789002e023c01b82ed06de2dac2ca81df09da11acacc890b0b1616ac46d86250b76186c068850f298a24b41508c7886df1eac00b808f0b1a11849c981df08be0c2e2c4865c85db1e242ee8661061e00dc3d58017011e332c176859527c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea41dd83b9012e1984064878106ae0d640688c39149a295c65685530b8e057c046932108fe5f0c0ef97170adb11a42b68aeb167e2cf45968af516661e3432886c7064616446c3456d83c201e476b8e3f02763c2a23fc47f2eea44ba23fc62d2eea077c25e89290e962d72064c0c907ce0cb4095822f17ee2e9a064c215077619841d4808d07da0ee43c080c9061a04b661c812d14990c36ab6816f893218940e787d2825b30e40968b3f02de2caa096c30d03c204b44f08d55172234cc64e966d0a2605fc03c856c87931db4206416f825a2bac59e8b1f16722cb457a8b330f1a17c41e4412d81ae000c6568079146d03261dd866107520fb41dc80c915da11fc52640c98cc20ee41d4862d025a049c064977523b104b61d483ed15da11fc10a83bb0b8e04b40b745c796ea2c1c61d8cc919be320c67385cf19e511fe31688e082df198457683a9012e0ee41dd8215284218b40469571056a077c25e869d02de11fc59e86c7167111fe316957103be078423f85c70ede267c3ad84c71ef511fe5b297a3032a1d6c26a8e3c82df02344718287265e491c0b7847f0af62e2c5d08b9d03c221a49e2469d8c5a5224b7f466187720904a38872d0eda19841ab938f0b7e3184334d6ff27cd198612094710eea0d843e294710eda47da186cb75160e33241868cd48c2f185c6b54553967233b46368d731cce329a254caeb165a3b7457a422780360992096c62d176d025e1418289025a0d5c04b822703834d9439181c105dd089e04b812d06ae0a2414187230951025e1138c690752089c37486f303be04b44578215012e0eec1a7835701a20a3414482830d860ee41f687812fce4e8453683b50dda19a4a9a858b0b462e9c15a8cad1c822a5c5559625154d089e37486f303be04b404b828d04ee0a2414186c307720eec10a8661092a29b453d90671d42412484a8553032e03e4113808b1e91154e53680d12fce59d42a9466187521ba4379812d115e085404b83bb069e0d5c146827705120a0c1dc83ed0f0203f40ef86c30c5a4c84927873d0cc228c45468aab154e287c03c84692b02143c28989db1541198631681df18de2d74a9384bd2fce2e9c292924b0d3a1984bd397a5197204445968d6d22be01e494e4cb995d6319c6388c7300f2144c94e4b5dafce03440e78b5d0fa632b25aec2b51c810e1e5ba8b07187633cc6648cdf19ce01e408885131dcd04b604b8387042a0eec1dc86c3051a1ba437981df14da04b43cd913b0e862736b7f8648825b125453d8fb11d42273409f812d204e07447f348e1930a276a23fcaeb1582238459643878c5a4fe4b7f953b0c8d025e23f80970f021c741f996a8812f0a24141847f012e218c141847f07e60e1a23fd56d0f0211fc5ae87172d5111fe23f92c298d7193c2c7893c88ff0a0c23f812b07721db457686ed0e6e1c5c6354cad96ea2d8c5188b5f1582399c5cc4c8d8e1e50fc3884c8180f2078476b4b5d87ce55b423fc7811871085623f821507da1acca3380169123009444880bd0bc911fe10a86b30f020fb400b871d07e65aa410a83ed0d66005c38e83f3047211fc18984a8936324ac020880688ff0fb410a86b3002e0fcc11c838786c2088e3b892c2842b088c0a58223048232041d492e7191a26c4104832b056a0e1c072847f0092254410a8024870f09041d492e700920cac3ce8d0b251e0e1a4d8c223029632043ce822304820ea4973832b0f0201248f089b101ee2d7424b49b199020cac111879d04820ea49738049251e0e1c3c0804901da16f44d84c8d844609047b94c81844609041f68c779ee6005a63acf871f0931ae290870c98d303a439e913a844757c411144bf807612fc284865d03bd2e0e33491268f6f1d4c139929284470fb400b8c1d07da005c622822285ff1f1447f42238f6e0fb400b87170e6e088c3c082092a2e0d7c947835b0f8a0bfc07f80ed0ec6437c87f870d11fe2c644d396731706317e3a6864297075c5c14742ff926a005c39b88ff101e269c5c182fe98b753ac206480f864e1db4a8847b787da005c111880f22ea03dc3db95172ec60d72407c80f07da005c60e8c44988f0c9c3b693490819311639b9349161b53bc206480f87da005c38b873704461e0410496af101e006c00f8023065e199cadf870d0f8a23fc29089a7161a021c55b480f84121c5c39b8c4506be03cc0728763101e0092622c7752a212d863d283492d312d363db8fed2f9245645b04af78b3a4b22077c3f501de07d457b8b4c988711b46e84c3f8ede073cbc2422387da0ea400b822315db307457687370f0230e4a19863306ae4a942e14c398e2e1cdc193876d178b10343868b198562008c2904aed8e2e5f641ab930094972c2498f49a78de6525a111c3ed0752005c38b93e10e6e1e9460e83b9071e55b4074913b184629c453d8a4b163247743ea8ccf19c22c045378b6f0446269a525cbc5149529c63799564949710243d7893f11aa292c3ea8aed14ba31dc9a88c789497235420487d50b5629c43278e3b18662b6c6178f67149529c66718cd114e23d9c5814bc5802e1c5c5e24c238b0e39ac5034bc58d861b2c5e24c1d882e483a5fbc28304f64f7a5e4c1e103452f16ab281de977b56acaf543db8bd229ea109c3db04262e9a5ddc7210b0a120cbb44ba785660f6a49ec46d2a2a1c2a1edc3db03ae) (ReplayFast.packedGroup 6 0x4f8400440f78b4654d2079d5950b7103be1438c16809b4cbc1494009a95e0134b08804d001203dc00487b5009a0fd400487810c625aa4077832b0f3a4fcc1d58eb92d425f445f180f3227631a4ab8873f03be4d143af40f38f3a3b04b0e826b04da0c34284867081df1e0402683f52d52047c004821501de03cc120823f01f203f40958329227504ae06896cd042e18c4ab8849514f6032484084ed012e4ef41a740f98c620fd41ae81cb0ee2267a079c009009a18c41fa878106c60d6c07c8771065e09944cf96ff0f8e03cc0e4411f809a0fd400487810e2e509407b9517188e4a3a07bc3f50d662964598835681e75f5c16f828e809b0024026832d14b2082411783e7174e307402640ed9aa2357c2528d0c81cb2614bd19506819329b4a2640538e86107a026c00900a62964197804d0572243a026d1ad0099014e026879b235a014c2d187cf03ae6004a9e81d90bd5014e072804d235a032400480ed2be244ec3cd878106ce014c49a823f00762872076d5f1009a08548d6961f0192039456e81df14da12543cd899f06ce5bfc23f808d091503969d0804c81931e6c0048241171e052c38f86e928e2012422895a71121013600487b501ca032402680f3001204ac02680e5019203dc079821507da164c07695f10b26077c068816f14da171c0a283592b2a16e446c88d3121222145a18335023d03b6120871f1729039600480e504462962072c0e50012545c62280ec823f32a459e8d7524e631c2072c0c9009a03cc0728781064e1cdc38b876d0e1a2c643b1404d8012013497380c906561e7420c811f2be5013600487b5019204b4026409796a635f2026c0090192025c02681c1042a48bc0ef8a6d092a458c1f6862517ca0d7c10b822f047e5b342d4861b0a1e250c1098aa31206242c44288c5168614d42bd9660842735f46538b9d1ad635ec15084a520fd0706120830f06c61ddc3ba83310f861f14343954d12b504b65be81d1276d013610a800922c60fb404b961f171e04b40a285c706b203242ca849503be013410b8aa31206242c442891911b62d0c1da96091ade2e5ca3f8c9e828b35046be8ca7167231b46b98b9d0b9e35aa026c5950012458c1af87770eea0cbc1988525097a11740128065011a0132096c8830191025e00491632a2e025a07fc37f0701032607f80c902dd04ae11c83f314b20cbc12240ff81fe00243da40ff81fe070406480090f0204ac195879d1d82097c09686ed170504b6095832b0012070476080ff25ce45ec136826704d60c34923412b842a03fc0e080c900120fb409680d1025608e41f986d500821ffa095c12b064a171c6568a570d3a0d62096c3ed042a070407f80090f02458c046812c81ff57c40a280d103820fb4bba81df042a00243da80c90c5a4d9419285c7195a154c52b846901fe085c1a78903121621e441b84a903c255aa07fc3ed042a051406881c100121ed4064862d26ca0c94bba8cad0b8e5f9c07f821316e61ed40688a570aa65e0cbba81df2dfe15b2109d7750ede01a4bba862d0b8218b49258af304ca317c147414583825dd400480c90c5a084c0a281c100121ed4064862d26ca17240049345042a0c94bd18127028d084e19592e70f3a08bc11f8b4c8383002412081c10dd22e3c38f872d2d7231843e29570838309040048b8f27b651c20a2c009281e0d7a064c0c9065600240e0835306a2084c53281448427545c06441c1819200248b195168193002452c8c4501920024076c2ff06b503260048a590f0203240768935101d03b60048a590f02311c06480ed01fe437c0048a5906b61f0c39b8bc482bf1484389412b9ad62a9c47685f11ab503260048a59012f31141af400980120cb40c380c88013002404b83570192002411c83f303820d82064c15f001303243cd878100120f9c196812b0b46084c9ac81d52179084e8d680c88257002419683e701920ee43c0812b070e061c10995e3126a2e9a1c3c009065a03243c095d5070d04ae004832d07ce04ac1178ba700122fdc095400981921e6c3c0927b2dfe075c00483f527925aa2004c3a9019249ec004821507764e840eb96dd03b21e6cb7f83b90f02023461c8add03be1254536847f09161bb425c85e889173bd4780800288ff2bac59e8af516562ccc59f8b39126e1e34191858f0915002693d81d904820024a3841c186260702064c0c903d64c921dacc2918da2d7c633937318e50d6662e8d551aa2357c6ad8c9d06b259b419190d486b331746b08b9128fe32721abc313121e4f7c8d5434f8cee4d0c3278d7e861b16240ef8495097a1972064c0c902bf025c1d488548193025c1dc866101920d641ab834f061a057c23f83b50dda2f84ab695b9097e2fe223fc15f2b5a0c320afc30d01920d3c1ab83590772057c1da86ed174e0e1e290800c82bf0fb41dc809701920d5c1a7830d075211fc0af8215077619840468c1d174e5f0c011852703be12ec925838714622a345548aa7143e01e436384691e950e1e1c385dd1a822c7c6a297a703c21b1c7e645dd8bba11a430b8b3d1d8e2cb230bc1e1204a3c147e4915f00f23f822eecb39173a185c640447f839e074c1ee430d861a0ea4064815f01a2198404683b9077608541f68781191e30e452685c70aa632b452b847f0bba1a76aca846d0b72234c43c84a903c24ed223fc3ed042a)) (q (ReplayFast.packedGroup 6 0x236c4a283bb0f5e1e245d6425986565dd407a8217065618b43bf8785264e24244a287af0d16077c2f985ff25660c5c2e7923904b10cae3c280f5042e4c9c48489450f5e1a2c16f84212e2a28f216fc2ed1e06171a134c717062e4812122c2450d8a1a1c9f08b02848b091413482df072a0e8456d932b14210b7e12280f5042e0b7c56d831b13ae2c0c81e801685bf091413480f5042e0b7c18d834501ea18b410b8873121219e422f931f0b921684023932b02010b7e10b93a115c61e1c34f8ae926f224244a287af0bee2724508426981ea085c134839515b62b8423697150cf22b8c149890a84d303d410b82df002e09a418d8b87275a21cc594890907690b7e07a821706560b7c56d432b84d20b7e18d89d7170e21cc484867908da0ee411c8b2684d32b8423682d30cf22b6448595fd11b609a45714245958a1a1c562824515860e6c507932b01ea085c565846d0cf25c544858acd0527236c134424595861e2407a82170d3e291c9bc8909128a1ebc12293a1159a17dc2f98a0f05fe077a122cacb05be120456794d5159903d61498367065603d43ea8cc281eb00243ea95f105260d9c1958b0117a61c1c66c801729ae16ac5b78399065e09143078ccf0c5a1c74ab687371dfe1b345378363299a346498f80f501ce5b1420043638ee60d8a2d5c29306ce0cac3838b0129ae005c3d282bb00f21cfc3618c3517a62c0438b956d0e6e1c4c9f09565199e16ac65a8afd06511cfe1b3829306561c1c5808bd329ae0aec03c87a5065e1c4e580808d139230d45e98cd914de0f0c06a811100065e0c770432f999e0b1c19743998d860e62122c24518f91c1e14991ad0ddb57c400b46db88da16e2111c79d0e76340c13186e304451b5620a879d0f591b3606a85f70f0e41ca195d5f106551ace3b692c287330c4c9ef423387320e541194399979e0e645d7440995be0374626432b85261e94004832b2386575c00b871706ce1cdcab693e114e22ec463f825708d20cd448587ab11b6528c4e495e886571024195445d8e2e1a7467e44098d960a4c00b871706ce1a743d282568657117420493e10526005c38b800906ce312439b956d227629c419581de88134f84149801722de1c5c00484090d3b1cdc53844098526005c1b3873703be44ec20486b30faa1a743d7893f120a34b419a8b708d671f545e78bd50be643f419a445d8526005c38b800906ce117439b956d227629c438a81df18920cae3ea8409185a331465f86b30c9e17cc19546b39982164465f445d8526005c38b836708ba0c4c65981df0d1e1cdc3a983878af644ec3ea8535127e0e1c34ed42f13922f0229ac469120a22fc9e785350c9a5cd2347c71724d9117614980170e2e00241b387a515f60fe47688737227629c420482570faa1174a9f9549179908b611682b88d130e541d08a4e8d0f1a7c0474661862e0ef433046718e2e1b7453e46618de64eaa30bc29b0dfa1bcc39597208bd7088403c8f128b8f28e4b4e4293a7a20a4a2d4c62d00d25e6401d8f1685270a4c179c38f062e07c4bcd4293862e16a4540831705e607148538cb3053e43bca0882930b8e07c43a1864885e70c5c17985dd8b121bcc923841106c307c421e42f3862e00241b381df05e617fc2f997150b9e096651f8a2b14a62a6412c8a9a85e70c5cab783670b8e173c18b800905e602341b0862d03e219121b0c10506c10bce39b85250e860bcc3168ed285e71d0c0ef8317092a5c5425e805304f246d414687d72162410479e9089216a0bcc8f945cf8822284a2e1c5c31a321704bd181008b8f10443e845a98d864f7c04745a381b251f21dcc66b077115b63e187b68243189c09045538f8a39ba28ec6650a39141e2cf8856897f4834ad244a9a636041224cc009246d122e180870688ff0c543f244798cae2d121c6c79d07190a9e02082a688bb130497042bd832e0af2015c4e10055114623c8c8688430ef43798067117910662648e1c86b751949d387bb2f750c362fc832e853b0abca74425984420a72122c2af125609144d8801d1e2e09643ba8b4684b3148412c40e58c5a167459d830d01ca0d6a1fac72b2e490f9e3bf83e687e70c5496643e78e3a22d21ddc46d0eb254fa1dcc46903bd0ed6236867887570cf49ff411b8eda046c4a843a98e4e0dba1c3d49d0f5d0dfe2c6972a86cf57c4136436388b21c321b0d09720963f047ac82c314190d7e1f8833086bb57ac9809317089a307a1adc30d1e2d0d6614c9659007e1a221abc38f2dd50d4619183d0869f13ec32143318e3e0dba197c0dd27aa4c3c3d7432b989e1762194c0dd2ca65dfa192cc1b10e50c3e39b9742861b1a9c60f426d98ee09b439686e928e240d418b849f0cb6322c01f84fd092d0bfe1de81f900ce1b343e2980e85bf189424c915103f228f216dd5fb2acd09b663b872d0dd21c7cb018317070a569c132804d077a0a4212fc6251ff1093e127926e82270bd42108112848b24ac022880684831b0ca6e808e847f34cc03c8b9084731c5c39a86db2ac9014e029865c846b32642898ca2845f2a842898a8c8447197c34742159a8235cc2898d7c84273324679851319cd072e02182da83831c5c7b5416f82fe2a820a5c50f21d105160a28c630f1631c20a2c78d0f1e35b2096c507046904ae24c8c3f2a59047e3618719011d03e69098edc8013) (q (ReplayFast.packedGroup 6 0x3d426087c10c9248143798cb3062e0c0c0e881d308c6142c02b8271050e1bd436685e11f4252b47c68fa51f4e3ea47ce8f5d0ba615d40fe869506e246c2231c6490c8618c43e09205062e074465986f3295e3c3408280cf01ea112c27989330fae051c069d5f10785033e32186310f823c34a57864913c21d148dd846300965984082827d0a16112c0e798471266507c118827b1256034c0e881d3019e4d82069ce93217242ec85b934701a5118e4f0874508c5278632187c12409187631787690eca267c30e49dbabe256da4e3d5f129ad2546af882331812318c1c88cde81c720140b98045100a13f42a8981723f2038c078849512a25f924d8c4c109792506391938c8ec71d8c63a47ff80365f1a3b9d33d004661723b0c0b70c1623e2375c19b1e7d1b4e3b98b5087ab57c4a6595f118960e4c542439fabe20f541cf8a1887ab57c4615839519750d1e43788d5068d0ede1db800917bd0ede3b08cb1076e4f4462043b78dd61d8465889851a220f54689831b0f1a0edc64487ff16f61c7c4d88d172ec21ba439587372a1a3454047865505421b4c37e907b01a2247c1de894112421ebc2c58b9e93631d841df8cb08fff26146888761196226c468b87ff19ed26c63b08cb108221d84658831507de22fc21e43b7930a344437487611962102c1db89851a221d8465889a78e3e102c18b95a727be2aca3ffc311047a1ffa375c9851a220e3caf88c41072a1bac68b4761930a34443ea86e51a2d0d1e1a387612b111b4e15096d523a10f5639c86d30cbe1c5c81c8ff72442077c3688fc72b4a442429f930b128a082c1ea8a2e8da71b4c68b89851a22573cbb08016930b19ac0ef46d38da6077a4adc5690b011de65758b5f2ad63152103c779040e032cbae494f8a463f44ad74945a41e558a49bc3ef16f107360e681c9017e5e4a097cf3b125a04bc4a7493588ba005a495d5f12bad244e318934907d64e3c48581eb28d1243eaf88c7e92170814004824c91ff1cdc4858b0d11fe483c3158417269203d2485c00d0e2e1cdc2908c8d00463074158406387de0e3c188806291fb08840048bb891db28c41508a628087010c28d955d26665092470c6a50979231640a88a70baa15d4c1b949a917f074ca4148b3a89e3b644598fcb0286396a459ced91c923932457c01912250dd67448374896707440e984b291231d6c25d488386ce1234bea487faffe28c2383c76f0e0d21a606490a090c3007c00c824c90af41542ba905c89db01a4a548d2081db2cac07684ed047e3c8a42accbb19aa33245838cdf16ea084c16d480f9a6e17b468048079992582466f47ffa7160d9a3f2cd290bda357a16dd60908ce0b6a366cf5b0d9a479408285e115dd1f5e5188a8d020a17840469335143d098e38f86e72e5e4bc4b7692748447088c3dd82628a0f141c94594552b811f4eb6285608f6f161c2b24679aab219e23d6c72b29c649523d5d76508191e1e59f80dd1ac11e166af80dd16791dce5c880dd15811d8e0018f8705863e423adc6a71f291d6656080d514611d2e1108b628e7f05fc607473b8d4e325a389c7c308811c1e3bb96be8dc7593436d435b8d8e1a22131c2630f3a340c11193230e761b8c38e9221187a0d6a366cb752b222d42247c5072d62123c07d85c8868b08841a246bb8bda5852344c58d0bda5662199c3332595158e91094bd0ac5183e1f791008bef1e749a0832688032bdc20045dd808e0932007c79d001d0eee37983ba8b8f11ac2348cbc8b571dacb544595a2b65d9a29ac87f252e0daa275c58727ee086a20cc4191c4d120622f8ffa88ff0fc41de94d888bb052410d43bb8b0a0eea204c737134d100681d95392bd50eee2418a08853b105c14e43b98b0e54c21dac1df0e6e525a1b9c37325710df61f2837d10050e6610b89c6870f0f94317921b06fb1d94ae8432f83e23b3a196c22122f9086ea57866b0012086a179c32d055e2d1a10dc21b01ea0bcc36586c5011e08e422e42f384360cbcbc0801705e603d410b8b5506361f544eb823919890d161be9378865f2a0434f82f3043603d410b832f0d120e5414f95db15be31446298b5718420df4993432f81ea085c197831b13ae4eb46a1432f81ea085c56f8c51264e243443b834d081203544e48a4e85e7086c62493e1043603d410b8bf10d8a193c9938903121225144428bab0f122b24179839b062e28ecaed8a13177e0fec19194310fc205ec0bf858b2f0a2fba179cbab0f121ebc179832b17b50bce2fc85f317d64e845f6421b8faa086c36581df05bf023c36182578e2e1cdcab2421b84360b7c07a87a51466005c39b91ad0e2e4f842ca8a69046623f412b857b08d217cc29a88b309d50b7e10d80f5002e1e9439b871714e229a49f0838704ad08e636e868f047240e439a865f04ce1aea10dc2f30435098614d847e848b011c92081008437091410d82df0c5a1dfc07a821706564acc0ef846904c2243443b834d01a21724186d24b2ef10b7e07a821705be0cac540830c86570c5c2ee430d8772077c33c830d121a4c1c62c42df93ae4c9c18e831b121a21dc1a680d501ba2e94aed8a5084b33464126421b84b20b7c10d80f5042e11a41308909128a0cac3d785f327c24e84602432ba7c22af216fc0f5042e0b7c65986f30b1255f488588610502143216fc1df07720b7c130890b1212) (ReplayFast.packedGroup 6 0x52c1c98aa905fe141c3f28d5f0f0a16dc8b988d311ba221441c83d105824b7216dc25f1ada03dc6ba93d118e2002460c831b01762cf45d082db195205fc2078b771a8a222443888d7194a2aa458a85070fca357c3c2917285b72e8438f825f1ada02ec59e80f71aea1df40048c1927a231c41f293e32a9e18b46a28d5f0a26593c16d8aa905fe34a212fcf0301ee35d43be8009183202ec59e93d118e22aa406a839304be18bc39293e308f632a212fc0bb167a4f44638800918322aa407b8d751742351403c915d02fe57f465440f78012306405d8b3d17424f44638862501ee097cb6e92ff02f63fe46a295c31551097e9e88c71174202ec0048c1901ee35b4192825f15510c9659e8ca510ea236c9d48d5f0b3a147cbc28d4502f6570a07bc009183202ec59e8ba127a231c46bf819119520a8407b83251ada0d5c200812d155240a41c98ca50a1e21cc436891b10f21bfcaaa8c0686af06446548d7f17420a841928d6d01ee4f4463880091832357cb278ad515510c9631293d118e2002460c831b01762cf4b6e817b1ff20f44554888910e2329207bc77d174202ec59e8d4500f24f44638800918320c6c5f28b7f04be03dc5548d6d0726457455f817b297e357a05dc0cf2d462e849e88c7106be35ec05d887106ae588205dc35f1af62e846a293d118e223041558d6d0176357ca63858d25b25bac2bd838f0a7a588403988752dc2236c06886da81770cfc6bd866d27a231c418d81f717424cac554839302225884436887922e20fec05d84a72bc2075413d82871cba3f12181c87310ea242446d86770eba1b6c06d85b484ab117c2cd94c683fb53fc96141c997420a8460c831b0b3a1944336959f1112247c1b98b7682972cf40a5845f090a12346af87e5048d052e59e811904aa085c6ba91c702fe1644436917722d60a6c0a58614838f2e841508c190cda58cc9f891c6819f002460c40bbabc2129c0fb863107e2071c06881c900e622541c7830329b62e84045954f1af60884192834c80a7002432186310f8252bc0fe80f50706557402980bb07aa108c00180cf1f7e3ec47de8e55006615ac2999234819f1cdc21183d500a602eca5786430c6207f407a955d019e18947868525125a33d42fe966114ed108e32186311e1a598408243d580a602ec32494af0c8618c40fe80f52aba1f0406783830f4a18947868a410096502c24b844b07aa07bc0e883da87ab000c7df8fbd1caa3eec35886852bdd014e32187c1019e18c4a5781fd01ea0e0c7868053092a012c33e891480a71924a5786430f8218c40fe80cf01ea0e0c3af8053150e238211fd5f12bd102ee78686430c62033c05d864883fb07f411f86f107a902ee05d8ac717ba07bcaf640bb81762c2c06a81ef14f102ee0f780ba87ab190c3e08e86870709f491e423f83fa085c06786430c4a18c478694af0c9208fc33580c907060f5458f8d3d1a66163c06e85b911ba21dc0f781f11eb60d321eac3831e1a52bc067823f0cd603240fe82170c8618c428183d508461b6c3ae95590ced108e6868423121a21dc1a595f106363172211d343066a358439a8d5e87ab236446e890910ee4c321c1c23f03fa085c06786430c4a3c34a578c0f17ea30045f483830b1e1b6c37188d9148e242439a8335183108fe0fe80cf0c8618943188f0d295e19240ee823f182a2b5c6078bf518022fa42c7846707064ed411e8b5087073c3432186310a0508fe78681fd042e033c32186250c6252bc1c1850303fa085c32186311e1a52bc32481dd047e52bc32180cf03fa085c318864903ba108c6808b172cc20f541a68875106e608411e8b84884752bc78686430c4a033c231850d03fa18c43248467084623748b985fb2cc22a32286cd551a7a119c68f446383fa033c32186250c623c34a57864908c635545998d1f01ba108c46e85bb0bf6598455044639e1a07f43218631295e192428182170c62077421188dd2dbe08fe5958463069a21d441b81a9047a08fa231d5f1109a57a2211c21703ba20e443b834b2be20c6c11e87788707032459c8d731ab6163c06e85b911ba21dc1a595f1063631b21b8c0dd0cf107f606786430c4a18c43e287c11e1a52bc39581fd0dd24c24a6e9601172a1a0caa5903519ee443c1b841fd87061d14a2e86430c6252bc1c18313011a1d140678f0d092a189406481fd2282598408285e11f663ec47d7892d09c634021c1c0cf295e3c3424a86430c4a18c43e287c10c921d5c36186f10dba03241c184230a1a4124231841f253644bc177914f0da63ec2281d6610bc1108e3ab86c30de21b741c180c9092a424c28180532976488c7d785e103f2074c55684232181140e8499047253644bc14682ef1e8e3ebc281909e8a1b52bc78686430c62189406787c10eae1b0c37886dd0706032424a87c50c92132c231908f083e411494d912f051a0bbc7a28fab2136140e161834316a1118e32187c10eae033c56988e087072fa46928d01162e343468f8d2901ba31aa1b8c03f0c9a1dd4a848929174e345c6808b171a3e34ac10c8c9283fb29cc3968be91a4a340458b8b85019217aa067d6610c8618c4a5780cf01ea18943e08f0d0c9204140fe92050de632cc18b85030a1a02340e781d1228209c414381d30dea0e0c2f086cd1ed224b47d18fa70c1634f20fec6430c623c3408294af019e)))) (q (q (ReplayFast.packedGroup 6 0x193463881451a61071e05d8cf1001230645d080f7167a09541a6887310ea217441b81c700f20b2421681a8832302ec678800918322e8407b8b3d04aa06441a6887310ba097c0ee842d05923b3c6a2425f81ee2cf412a834d10ea20dcc1081c7a95e35120c8c009183203dc59e8255042e19b46bd95f128e21cb4638876d08be0ca42c7952d1ae903de0748ca907d6095431880091832033c9c78ba11af6088407b83190ed6501498a8d451afe3244ad0955a81ef03a40c38ca881d3033c0048c1904aa03a46bd866d238e21b44428ba101ee06446bf82a10f5a071a0c8d1bf01ef002460c825501d235ec33691c710da22145d080bb19e231c4878947f053635fc359840c81d31c7c5d0800918320f1412a80bb19e257c43748c712b4e0ac41878d7f054251fc444888b10e2246c8e3821728e219343b696070df9033e07b83e9019e0fec39180e90c5e501a074c19118e203a439b8d7f0012306407b872307d23b446af80cf07f609546a287cf0ee21d941ee94b3223605ec59e8d752bf25404bbf41918bae033a07bc0cf017633c465483fd01ed03a606783fb017633c4ac68ca907fa502463840cf8322105c39182611952033c31894b301d212bc60c8d7b1fa60c4c6af825515525fd48e8886d10ea221446d9255053625049dd82171a8a531ca0c8302819f09846af8b3d019e32a412a825f2e1216244368885239e05fc6ba82fb8c4a190a130c72304aa1dfc31689c11952002460c94b3167a0bec43691d101aa603c55441918e46064465982611abe1dfc31689c1064a4d9460c432599522cf412a82fb10da4744068937f1ada12f498094cd1aea162c2d0817f032a473c806900f111a17349f442fb910a473c0bd817f297e35d2130ccb31a52064459e82550b5e002460c80dd04be32a4130877d1c0236f4911810502d61ccc25c8a2484c30fa406e872304aa446c4018d751a8a163c23383292dbe31c44698333283a45acb068d7e84bf03742d782552e1221b443a888511b6473c0bd817f1aea5b746b687e52ae906461fb8631271e06446598d2929661dfc1898e15181a125457e8e10832332cc6bd83f70fa21c8c694825f1a8a11a40c896a884bf1d0c3a283f704a63c9c606877f2695095605d95f1001231fa0c8cef1092a384207bd5f118e102ee07b8ca9081602ec00482552e421bcc07b8ca9182635fcbb0872318320fbc0c88ed11abd095605d831501ee32a412a8d7f055e512a12ac72b001202ec9e8825515524b4c18a8c1901ee32a463881e9167a33dc6528d7b10e6194448d86fd0536512a12ad789017503de12a80bb19ee03da12ac0bb01ee1c9c1f7836e8393104496940f78d3e033c6bd8d7f01ee357c0e4891f04aa143c32893d118e20c8c05d826104be085c30b81c484bf02ec18a8d5f0ca24f44638832304be117ca63929905f61e14361867284bf02ec18a83ef27a231c49e1955b167a0e3c1c9825f088109866bd80bb1a5211ac0c88ebd2e420e3c395955b073258ca0c8cd7b1a5202ec9e88c710d864f6448688770321095607b8d5f1af635fc05d83ef27a231c418a87230392230448f92b92cee0a6c39581c505d65c84962821700e61b0c9bc890d10ee095469483ed08d6306414193c32c76110459e825f83e62aa212ac5851a8a531c29d41c9819e21c405d93d118e20646b1d829f155103de6bf8d7b01ee02ec4358d751a8a144c391831527a231c41918b11167a05fc0c883d1053624da0c8c0bb1116246c13092b882971dfc45a40f78c1e02ee05d8b3d27a231c40048c19063603dc6bd866d04be35fc0c88d5f02964f0c6a2846b0c5e34a458a8aa92c9e45446b6419184be35fc00480f71af62e849e88c7118320c6c05d862d04aa0cec6b683251aea07240c88ca886774dfc5fe859a864b19443c785912c6e590c48f82db8d863cda12ac0f71af6097c6bf8651001219b49e88c7118320c6c5d080bb167a351403c82db1aea144c463845f04aa35b40a28ffb0b220344b2842db8176097c0c8835c84bf002407b8d7b0cda2e849e88c7118320c6c05d825f067635140a582db1aea4e846b6832515520bfc5de42db81762e8459e800918324f44638831b01ee35ec336833b1a8a052c03c825f195205fc8ae82da8677097c654800901ee35ec33693d118e2306418d80bb167a0cec1b98d7502fe0d7c59e80d5299e2aa21b9c33b04be002460c80bb17424f4463892ff080235b41928aa886bf0d2c43a8357906e285219dc00901ee35ec33693d118e2306418d80bb1abe1e141a5887511b6147cb8a8d751ada45cc54a8b150fc9097e12f83871a89097e00480f71af619b49e88c7118320c6c05d8b3d0296097c06a82dba6562aa212fc0bb17422cf40048c1927a231c418d80f71af619b403c83e5069621cc43a885d106e4b8c0d3829b02f6102c1ef414b8a56357c3c294c70696556443a867711b6122207bc009183202ec59e8ba10efa1c7c16d8d7f0cb203dc1f293e32a9e18b46a294590f0a01e400192bd067602fc3c940f785b635fc32c871f01ee35d412f8d6d01762cf49e88c71001230645d08ca902fe052c6a2945900f24574554932b1aea2cf4654817f0b2230646af878525ba000c419882f191e4af446b916b017a45cc30885d11da9052e07b8d7501762cf40bf82db1afe097c6b693d118e2002460c831b1742) (q (ReplayFast.packedGroup 6 0xc3a211c005302e13cc5c0420b889601240028001003e02cc05e8fd5095e3c6c8c28863302e41642118397022a207c468830f1cf601a423e849b041612e2187c005302e4164431905b015613941874423800213042798e7b0156108a257c0bd1faa02fc801844b20b6000420084c109e639ec87b84a78fce205495d905c880302f47ea80bf2006030c06080b320b600046f18397022a2064895883f0fda39d480b912f1cf643dc27481b18d52417a05cc401119900ce002800107ba5c348f6893a800b001478d80330362414c0028f1b036a405c0cb8001017239ec01680a703c620fc3f5805d035f137c82d40b9800a3c6c0d790030082065c6f1905b095e13dc034815d1faa129c05c854320ae417430585d10ae223e2257d05b0362414c0028f1b035e400c020863120aa131425785430b06415c034815d20ba187c2f485cd28d512be0028f1b0082378c253d4b3011506c60028f1b1bc606c4a5991f8861f14ac2a4830f0af906c60028f1b006706d49e9400583d64f4c2539003036207ac80b80051cf600cc829804920b6027c0cb8001095e141c82a84d324ae43da283c631271e3bf2257c027013e14ac03e87f91082487a253c1eb202e001473d8027013e00cc8298049032e000473a883f107a1fac3fa90f700fa14ac9e9905b09d2134c82f905522221b4477e407f80fe41621ccc6092815001625380050c624ad2102c1e30ba610b441d40058066414c2578197000213f41158805225e3f54078901703c620fc40c800520aa112c1cc839704090016019905304563f540cb8001095e13f4897901703c620f43fa883f10322014078905b0c62174c08a97c5000a400c03e81b10a564e3c24a4503a0c20bdc82744af814a028482c901703ea2012019c0330142129e0f590168067416c22f863100663f5425384af1cf60cec0ae859b16921c1c2e044afa006000426f90f70fda210473a8372894f00cc154c1d51fa900ce01985d120b900ce01981970002129c45687f9091601f482a852b0a62415c8a08609095e0aa480144afaa7a45046f181b125f5129e0cb800122562104be281e3200606ac80b448ba1c24172244c74d0e86413c83082f7236d121600494d288f7075480144639cf60004030442d914e205425580130229108e295854920ae159c92d440fa44a233219dc0bd0076057419d44019cf6000491243dd8a5614cc4318f1a86a70d4ca69437986f2001a1eac00930850e6602491f5017e112c24b8725079612e21cbc5cb096d0e1e0928001304a43da1c1d7c51fa90d7e2ae9211236906fe0df922885e35c342968447286e1fa2153cdd50c05096604780ba8457057440241b789a606da102d7c5200506e626985d3036f16c487b412791724172092c5cd20b9015654d87411539000609390170456000482c858920b6049c80b81292e2e015204ac1050202030c2e0407b83960a52000c001024e405c094835f2822002482d82a700ab3e34098801583a23f52000c38300021a4c73d4001824e405c0e9905120ba073c80183831faa0144000801520a63c6c052806b025252a401f827d00d2416c82f80092066130427981310ba2415402a8f8d124a01ec0828483297e502c82b852f1fdd01ee01880a5032e25dc954807b20ae4134226809480ab4184348848a8003413c00a90531e3602940358127202e04a4004812506be52a401f905b2cba0a44279905500aa15a41c18fd502623e3449280010202041400f862d090e096415d918905ea074c8284001824e405c00a905320b604c47c684f320aa174c2b48055025252a482f80091e36378c0cb82f1209a08142289521036e481c295800106dd06de0dc81b70cfd0e0e093837383a2405a1b7c0a523aa01f21afc127202e08ae73d81d10d25049609484c12cba52a403fce7b09ca416a00acf1b014a04a429980150982130c26d84d920aa39ec82f828500d20a2c819801d209e0b0c91694bb0ff641843ef82f70611005678d80151cf614cc052825f24b2049200acf1b002a007401e803b20663e3403f905f0cde14cc019822b113e11dc2d9905a8457049c80b87f71e9a02c60ce81cf200501fe299822b0516413c91687fd11a202c483094bb00fd005678d812900d20054115c4f900ff416c4f79054802b3c6c2998033014a417c03f827d206619bc00a9061231e233444f891708ee1b3c2fe905a802b417c094806900fe097c78d827d20660d7c33780090a6600cc2bd8de306de211444f94b730aa11dc2218015088a415c2d782290456415439780d929723e343568ee286df14cc05294aa86bf049c15fc1cf202d01fe78d8533006602942bd904f0522097c2bf88cb0fea01fc15d82bf209a2c9448543258afe097e2b5905c824f049c19241438a66368a093c1271f1a050c82d41278252097c73d81dd024e20143244127817a04a412f8e7b0076002408097930c6a4a0c0ec81271fba17021aec00902090cee0048106866729148014325a0b604dc7ea431980120422187c56720ad0c0e2e6905a8593067c8cc971c84c3075c801425f829a416a0e3cdc30f8d064664d93ef140103dea288cf681d3005c6798c7307fa32aa067c58f01ba34c205dc0cf01ee2cf40048c1901761e1406a89c9155102ee05d8cf1001230640748ca90322357c9d083971ada35d42c881c7042e19b46bd94712be2) (ReplayFast.packedGroup 6 0x132c000905d0b022324462801480ff029400091a129f2233a03ec4c12442172c989844d000a3e34000807f200602e405e852b0a7e151c2a28549007e416478d8069005e067405292eb00fa126c3fb83cb103204741c1407f898211348989313244200146f1807f2a7a4cec32f82072c064dfc24a407f898248842e59313089a0014295853f0a8e15142a48f1b017e3f5403f80c525d600fc1e5849a817f00147c680012d8e205c0e787f51e82405a05ec4c1017214fc03f40b9a626113491093550cbe4504a5f810b092a1f04368930a815b00147c680a100020b2202ac00523f63e32024c44d007e13f4a4c4033a1c2582c91f402da0ba00147c6800103a6405c0eb80ad2006066430581e32f524332005c00b089600b427984b6805b002c013c44b096e416473d80ab000a3e340148001098201743f3881520b600147c6905d0c92438c00a400b8c92002c7ea80051f1a414c82d85b3000207bc82e85d1151d002e0e88648800b0014013905300163f5401690590092530473d825f006501263168978805b012482a802720a6378c02a80b90c5a166c2e0876f0eee60d422b8e7b098200b423140b980163f5405e802720a6416c00294c11cf6137c05c4055809241540058fd5017a009c829905b000a00046f187ed11d2162405f84b72262172c2cd85df298239ec26f860500aa009c002800b1faa012482a84b70b36177c05e8de30d520d4c07a862f001204140ad8644817f012482a8027000a115498f815c80ab3d4414a400b804e414c82d8001001602fc801805501ce39ec01684a708c5039e005802701864c7c002835d01ce019c0249055004e001405f80c10042006400f8de3080212e425b8f1b0b4e5b74431913f0c5e0d7a073c00b00aa03040108019003e012482a8de309ee441c88685a50cae077a02ac0c3018200840249055004e414c82d8de3098213740d8400b80924154013905320b6001402a84d709be137482c8e7b20be00ec00481090c5a166c2e0859f00150156086804920aa009c0028de300aa400c07381031cf600ec00481090c5a166c2e0876f0eee60d46374103a02e009c829905b000a000402b800702ee1fb44208e751e3601048c2886302062f5c08040e7a0ba0154801905b000a00042e892bb103e44ac47587ed0c0216bc05c8e7b02ce0d7205cc005000243dc78d918501ce218a02ac1cf20ba416c2e8810d009241540139053000a000480b8649017239ec0bb802d000e0de43f387ed102a2104474811703ca18041b2841b0b5e005c02a8103032a11cc02380f4817300ec27b83b70b360c6202ac1050206011c1044007805a001a024c049004e16bc829844520b6131400081268093001402a80491e36461405c8fd5017a039e360984481730154002905b004e414c26284a10ba602e41db85830a0a08441ae40b9821a12842f4404980aa416c0139053098a128402490590b0602e40894055800a218c78d84a101723f5442b80548173416c0139053098a001400094c11cf643dc3f388a709150156002905b004e414c26280010ba649a4456912b11d25f14302900301ea02fc2424049a0b6009c82984c5000a15a41ee80a5006615f473d88cd067622acba78fd4804f416c00280010092009c2ab85bf0c4a3c6c05c905501ce015482b910920b241743248857014a17348908fd5085a23242c040e7804e18bc2df80050982002452040b9804e18bc2df87c50f820124002844b04161274b82984309e208dcb5c4055800a009c2ab8f1b0b7e416c000856f0892015473d833b06ba3f540b385d3202e12ac0508205115a157c0cd912b1082400c8d2945b07fe075c8284055800a009c2ab8f1b20b600040924027a0b60014000802720aa015482c98171e3602e482b80e71cf6049609281b681cf039c013905500aa416482d84fd0456044e7ea85d30bd20eda073c02720aa001402a9059302e3c6c82d80010982134c2688e7b20be44bc142828b202e40cc82780310586044c93190510336098205cc05520b2009c82a905b017239ec269805520b202e473d844d0a7e3f4400298171e36009c82a804920b6000487b87e70fda205447480e70b5e5c1424e84fb29ba08dc05e80bf1faa400c2e997c4846f08dc08440e7a0b6000409286008173113429f8fd1221213f440297052b56039c9f78f7280ab009c82a905b000a00042b484cb00aa093c46688c90fd602e482b830f1e3643dc73d833b1faa174c216430f8a92218a127c02720aa0154127905b099615a42bd8049000a00041c38e7b01560c3c2be8f1b0a5643dcb82849d0fda142c474867d01ea04943024387804e01542bd800516360d72127c00502bb002491140b9a0b6132c45581252e9901562d7905520b6132c0ae80551cf602ac05c905b09960c3c1c38f1a80ab16bc82a905b099615a42bd8001024a0edc30084ff0f72121c472905f114e12c434580550423059c324415d8af654dc32440278092009c73d84f300d259840138e7b09e6112c024806902ba082c00283d52226441a013c40f1e36082c2258049000a00046f18057004e4164bdb91110f3e0f542de84230a56570412782bb09320a5439786a304220092211c20b000a0f542de91112f6e1e7c0248efd097e4e3a013c40f1e36009c82d800104be60fa207d05b000a0004c0b9059084639ec05584e5081e))) (q (ReplayFast.packedGroup 6 0x3c6c02d93b10026417202dc0051f1a02d400590570ade000494d819720b613142e9923f085a202a02acfd500aa416482a805b1e36017c73d84fd20b6174c2f483b700f61344051905f0516413a03dd05b0ba600147c680b50016415c2b7807100025b1c8d3881f11625d34268807b20bd017e0059057000206e482d405b9faa015482c800b20ae41542b78007202e00147c680011bc6016c827805f1cf600a4054905b09a6174c02e842d0fcd017ec0b81bb037a113c927829080b7605c022923123d10156295800b20ae001c80b852f0a5a3c6c8298045255a52940cb9003000a3e3405a800b20ae015440b88290306182c82e4055800a3e3482a800120865b1a003c007241500b699980890a365aa2003c02d0016415c02f905320ba15c403880051f1a416c0038e7b00aa400c02d800b20ae01c402f905320ba15c401680071cf600147c685b3088e000426084f71172415202dc1d500b5015605b81990c162c8ca4590cc805b017c829905d0016415c0028f8d005a172c02a8e7b00fa01fc82a84b7097a115482d805b0b8a1b842d981d52006188c3058d491aa901fe181905c80fb13dc0494055a0ba015403f807c81270c0c82a407f898200147c6905b21c601fc7ea407d80be015c03e407f8016415c0ea975b017101f673d905303ba00147c6800120b605e42d984df1ff629e2016c02d1faa01f4827874720c20c0403f407d85ea01fa016c0990016415c02f9053088e00147c6803520ba15c40388001016a5c743ed88171176015473d80ad1e3601f4016904e80fb00e40fd800b20ae09f481981ff209a0b3c9a682b30a561bdc28c402d8016415c17a802d20a1015689587ed00a901ee3a687430a05017e03e8fd5000a3e3482e807b2e3a206441f805f0002027c04981e2813f417403e8fd500f600147c680b50016415c2b881dd00e200048d3949f0142029c8278f1b1cf60a2c071407b8b96175403d407d80be002c82b905d0ae200147c6905b00fa07543b0900280ff0764828407d8b96173403dd7b720a9017e0028f8d032e067cc0b8f1a80b700147c6905b0b660774005905700023f540b980b528223c6c2988ef6800f013c26f80a7230e001a024c0b7200500ce4c284708027526c2ea881f116249a2005c00500263c6c02d80390066002c829854909e601fa005c00b032e00cc2298049200600147c680b700263c6c82d8001006a16cc91f880b1026209c45288eb0306060430483c50a4244fc295854320b2135c30084770c0e172c27582231285002e01980131e36016c01c905d0092400c82d80051f1a000404485430a923dc482c905309ae16cc02f86010b96002a02fc0051f1a02dc00088e711ca203440a923f21c606641b98fd48067004c78d805b0072417482d80051f1a41542e68033011214ac2a1854920b2414c02f98192e8d00ce82e905b20aa173442b80051f1a012480180b700263c6c00081970066414c2a4839911f1016e82e80131e36416c2878de31cf6016c04f80a9014e416482790170a8601ec0e5905509a649c42e680051f1a0004c0b80f520a616cc15390e080934174024905900263c6c82d8001016202fc0d69017015e078c42188d1018a414c03e8938818b02bc00081e31086234426b8938817f004c78d850f0092416404f929b0a96190a058c0131e36143c0249059013e416c2b580051f1a065c94d852b0a92414c26b80b10afa233440c90e3055102c60249059015e0afa04fce7b0156016a024c0131e36143c2a1905d0092065c94d8e7b00b6029c15f4049809218640098f1b0a86416c4bb81cf2536605c80b8e7b112e414a024c0131e3641742a1905b000a3e34000940d228214848299055088616cc26288b88027004c80b80bf20b9004e2878013013e4172009d05b000a3e3400080c508a6004c82985b30162441c0e885cb1faa073c8019253248a5f12009c453000a3e346f1804909e600fc03f801324424c4c7fe8547033a47d480183cb0cae007c06585a4818b415482d80051f1a0004058804920a616cc0628fd520ba4384454880d24a611ea062d055000a3e3482e90e3225a4382058c0051f1a02c400940bf8a1e027c0028f8d005e416c00080a1033e499400981e30a56012441f90531156438482a84f7017d027e73d809f00b502fe2299221228218942f1407b9bc6150c05f84f509ee39ec054807b209d02fe2a1914108a64884a2492012235016e82d9057000a3e3473d80290002016c82c856b307d02e60028f8d03a20754199901680b7161c82d80051f1a39ec014800100b61f9c3f688a7102a23a48718fd50172414c26f85b321c2180482a85cb22821824af881d520065e147ba961303de405a05cc005089a44247e893010b12012ca24982f0cb21252025ce7b009640cc000874d0b0e1d0c827906101520bdc10f87ef0fbe46dc1848f1b05764d72025c4fb000a012c33e8587017212549259662817b13a482d40b98a9a18b424a407f889a252c8a0407d899601f482a4013a0b202940028f8d005e000482d807f20a6135c2d98f4d02861fdc00982fc80ff416c82c80051f1a00bc03f844b0172415c297856706de1304271905f0dba12e205cc07f0896416c82c80051f1a00bc000807d20ba15ac1b7983f0a5639ec8a0803f09e6252a03fd05b20b2029482a807f202e416482a856920b6) (q (ReplayFast.packedGroup 6 0x1ee451840258a56005400c804b071e01e4004808d2b0e011402a8029004a5dd4553831700f214ac5428469009201a49a2803f1e2501260048299061a004c2cd8f4b1c8e135425b8f44804b011418b804b001201e400a838f0a56023402a862d0efe0064af8871f093e5d8412496e72b4e4f8cb7682b121e6009453180692cba22f400886712b4a5bec0658aab0242274c7924029808a0c5c0258009002a015400c8a49071e085c1a1887f070a0a64b8b8002802b00243d2804b2be2086c00c89db00520e5402480f5149e08f4abe8a2300a209249f0801480a32844082951914a101263d280568053006401480190096283caf8821b13b603d411e957d009228d43d2823d00160112024ca3b0f4a08f45108079046201141e2869f011e063c523401980924804024892700120064022838f0096016c75e805080b70124493805794be0112028d5f123fe0144046805b00f2015a02dd5f117ea0e4c62a4057a74201562f0952a803301540248927008a0e3c004804b00a257c410d83a10736276c5d485ff00322e245a0954f011a2eac03c8f590d92023c3388bb4803301a49a28019032209b202ac38f0092249c022805503e2192421d84f70f5101560f8837b070101269f0804b2b0e57c402a800900ae086c1d08bb300922eb44418249002b4d1400a404980120154af880570742012c10d8bb32b0e01241c785af283e005418b871f144e4d141ac4057ab0e0954af88145001201545dc804b00a2035402b8c57020a318c62e858d2752234c46f88dd1072016c02e95f11f821a3434a87e11f1e0d04a588f8a80bb0024af88bb901aa318c0a2838f0bb6043409a81a900e63ed44a1813d09e613dc097855d18a9016eaf88c5718c6095462584a5097a3ed202bc04b2b0e014400495f100aa2ee406a8c6304aa01241c7862d2eea312c44884a500ae3edc3638c6d117a5b9c0344057ab0e095402a95f118c65dd462584a50bea012c316800911225e0c7f58139026a3a9c897902a80ab561caf8839b0726012c0288049071e0024604811100aa2fa402d8c010bc204149d485f111ba209445e800907360e4c02895f1071e015c0a981dd288247fc8da800300f24e745fa405b80120e6c1c9958700aa5dd45f4405587260e6cac380091812044412a804b00a2012426085f5094a01543168891001257c41c78ebd062e22f48ff8a2728225e445fa80791dc901562f0810513623ed2028c05107260e6c0048ad680a357c457583a100122b0a025c38f2dd60126ac38045801224aa019d411039900b69338366805719d45244029871e00a43da892a80530efcaf88a4908ba2be452186e92ec212440348739002b0e3caf888bd1255004e011801d0499002e37489a6800f3b74974947e800b18bc31880f48003001c80b802d0a5600ac8298013004e13bc82c800b20ae14bc78d92ad0896011400080151cf613040028f8d005202ac02e87e9101a065ca529003016e037c2d78559093900b600080151cf6009c26080051f1a00a4009802b20a613bc82c80ab00ba1fc446883248057009c26080051f1a005473d8029000200ac3f48060805700147c6905b0b66000400a8e7b0016415c2238013004e00a426082f120b213d482f802b2066001c80b889d101a11bc29585311e3655740cb81ad009248fa013c0151cf6009c82981af005a0004002802725e63e34829905b0b6629e400a8a28805b00b40139053002a06bc73d402d800a3e3400a8e7b0052118c0059057005a009c8298447000a3e3400a8e7b00521fa444e8032805b012c82c8013096e007401390530016415c6f1852b0a6200b478d404b8016415c0139053088e005473d80010156136c2968985288d009e009844b072e012c0098051002a009c04d913a8097014400a804a80a3005473d8de320be014482c80551faa016c78d80bd000a3e3405a80151cf6000487b87e7102a045202dc551008a00b2028d05f000a3e3400a8e7b0052002c82b80010ace02ac2738e2c802b004c00a84f308964f8425c4015a0b6005482c80130016415c0028f8d0002414c01a844709ae14b42d9846f1136228444c88e9232a1bdc02884f920be023c3034051800a3e3482980350016415c223801520b214b482d85b309ae11bc44d8815000e405c000805114f2058403d8fd480a300147fd4015802613dc0039017000a378c00a97b7222200fc402844b02c24dfc24b91f50a9e32dc36b95a72ed6169200ac007202e005402d80051f1a416c82985b3002613dc00390170016378c02f82852066014478d8039253646d49448f71249e0b5c90084b711c2417428e93af0ba2353a028c0051f1a02d4028800b20ae111c01a807100fe01f43ee407f8016415c2238531000a3e342d9803500fe11d405a8001043a038403e881080ff228c03ec7df0911017e02d80051f1a416c82985b30016415c2238035002613dc82f87b909ba017c78d853108de226c40a807ba1c6417202fd29b00123dc4686808f2be21c6410d946c80b7001c80b81f5000a4d4c7c6905b20a616cc00984f7000201a453c801d09ba12e4883905f0d4a44ea02ac00706e5004e003901703a241547ea90430026002c82b905500aa205c45d851720ba182c8018007057d01567ea80051f1a0004b634013800a3e347ea80b50016415c82a856f000214ac02a90530a62) (ReplayFast.packedGroup 6 0x45e3788313144d045601381de8133026429141138c6a123a086d5f10465042e3908c22821357c48e14103abe23f3a076d5f12a39014e3d2805281d31ba4a0d40e78e2e2142071d5f12bb10386af88f6081bf04a40c540d3915e2072065c4c115f9031606e817f2e7a34e203bc23d01ee0d9a03ac51302fe4744439886d10ea246c8b58885106e43e430992c1034e1d742cb859905460a9403b80750df615e440040358442194418e82a1238e45dcaad887310da00d442e891b110a4b8cb4986fd0e024954051819d0a620c042b987f2817f0c441f78407239900960128044817b2e2c9e28b9c8173367c71584c91c4102c62f0821b27d902beaf891fe815b303c5998ca518cd015e02b8b5e813f0d2caf8831b14b50266982852880bb504489797c08057009c521805d00562922049d4f72a260cd2015c3bf0055017604987a500b9024e33a808991f61172015d167005501863178be680bb292433a8a4927a224d202ad0f508b9014e00c804480971e3c06740278dd2009c312804b25de014c013862500aa1c7c02e861a80a71c7ca87805280bb1674976405380aa017429140278dd25174013804b0c91009e02593250112017402a809f012602d403080a70012009c029804b020a178404c80ad1efe22cc0f081d503b2084c77d92d3011902b603f8ed9029a07547c0860b1ec90266030809f00121784082805d00aa024c053802700a6012c72b8e55116601fc0ea860b1c95024e38f805500ba253c04f800900c2009c0258093265204142f08e528127024c38f805500ba253c04f800900c20054029804b27c2026480f80ad150a138426a909d221e4292056c13f02663e8c2548fda8133018400480d300960262049c0ad00961c7c02a805d129e024c81680271d5602c404f806119ee02347a9805f029a43aa049c0ad0012018438f877d015e009c05c804b00ba0154030809f014e002405a80bd0126396205ece7301a2066447181d51cd902e602e805500c2027c05380ad0012009c02580b901a204fc47190310162075405a900101aa10ca05cc04b264a012c05c8f830012018404940b980ba0154030809f014e02b4004814d016202e431681051f8102e605a81e104261c7c3be938f27c610bc21a83ef016a013c038808d056a02e45c58d471a7a32641508a670a2a0e2c83a40b9809e01c405c8d771746144403c8a6707163cca05cc2350a26214c5cc40b5967e2ccc2898b1e81630024030871f0efa02bea2280d2815b009c38f805500ba253c04f8061002a012c74990b3014e054485c40a7845e2aaa04fc05d0dda012c3248099ae221e9a049d32902090226025932880ff2a846aa85fb1a3d01f61c88c7280f70c6c35d40618e3e018403d8053003a1db402586450c5a009c02a807d2c025c1450b817080fb090c030407bada21a0a030c71f00fa1a0402a804b0c8a18b40298497089657dcb2c82170c6202243e2805d0c92253c0138009047a50d49c38a41056605c40bc81d5071e52541d88751002e1cac0ec83df00f6018407493e124f602ec32a8093128e3bea030cef300c22cfc5998b1f0a26432203dd6b500f501f602586450c620154316871f00a659643e2802700ba19343b6865b0cae19ec3d884b90cba542403e8009047a09ec54183b1002e312c6868d1f162e2fa442a8145019d01f61d1848502f1009e029805500961c7c3be86e9004e1a0cb0087750eda00fc9949284804f012cb888026807b406478f819f1f25009e38f86e900a609f4ad3805d047a0acc02a97d700fa0a043dc80090a4a09ac0258331150600f40b981d500fe009c4a68099011e005c83d908b1e7e4d1c1b2884e8133075459f8b33163e076428983df201241e484c83c715e901fe0ea95f1002e076403f8b0715ae0e44548407fabe20f4c779841d2f9500f6029803d0e3e1ba413e800900fa0a043dc804b0c8a18b4198823d15060154beb805d2b4e0acc3a8872b04d6534c91180c1174e2904a3995a52ac212e432684790236005c05d80ed10aa024c03f8f612386254404c8a4704322f1a04cc39f08ce17b4215902680ff01fc0134093967e2cb456b8b33163e5214575407f80fe1a546a68405203901fe80586eb204501f6374805300aa012c38f93450d06580432d803f100a31bc24b40538b121c7c373805280ab3b3c025c6e90e3e014c03f81d30095014e029874e809707bc0f8807d047a012c0f5800907f1012e03e87c50c8616249a2809305c252bc372805d0e3e1df4aaf804b2b8a452c0e781d107c655ec3bb9143002e53340a3805f00a9024e372807d06aa10dc0f79543078501fe3be871f222d01f60e987cf0eda51c202ec05d0b0e1c7c374885080bb1ba402e407b962e324c5f491c51a3d018e32080530ea5017602e93de80c3018427484d3218d01867528e9a80bf2a34bd68a1e80bb1964b91805d2c0a162417d940a80bb1ba4b9186590e3e53743408945305e18b476891492e861d1c321405b8d223e6a02bc8fd18d901463df876b07c1012e3c09428809304a402281f1025201141c79712804b57c40314019abe21174adb4015802a0064025838f004a1ee450f4025871e1ee4012402987de1ca440d862f1e0e5744768861d14c6267c2f08105154205fc6d94025802a0064022802514be2a32012d587004a0e3c75e8044804b005400c838f004a))))) (q (q (q (ReplayFast.packedGroup 6 0x464a1a83eb02f201240a080d902ce26dc2fd818282831e541f58179009205040c5818f137617d44db418f83161b641f589b7137601b40358537097a12947a781b32025062e0b380d10de250020c1c06d00e2060c4c98027133a11ac8b6812b1335060e0bc804901b227f40b3812b137905e6035806f12aa2564a76888b10ba4b8c0b2c02712c10506036806f139e257c4f4898713720e74a7691771112088443e89ed1dba1e5c4d54051877e014208cc189249102f6036806b25ba069c06b802a80a301440138a0480a305040288a0b257e248c05e898b07de060c0a589f2817b05e40b8405182e205244bd8051131601b4035806f067e06240b283e5138a53b4445888d10ba230c41b92e325ba28144f980bd04a204620b2c051131605940a4897b00da01c403587c7223618b44ff882313e50596035806f0f021eec3bf87bf0efa268c4f98a050306217c9714051829225ec035806f07de0f9c38e89f3030622340b289c5055e062c88d878100a236944d18193308a03746db418b92f601b4038806b13fe4abc47b883925ba0bcc4d1416587de0524036806b00de0f14a7683cf07a2268c1fd83230f0226cc88d83a724fe0594647843923760b2c7774183829225ec036807100d620dc47a92dd255e268c4ff87812235060609589fe82f301ac03789e282e753b40b8c0091345059e3d194ec82bf0624588414780e201ac9288f1c828300240c440ff831a18ac1f893e30ed6451a05ec45f00e201ac03792e3140a559c24689e6815f04ac4e8403d877e29ec379801480370c5c7278011862e04a4008803d03821bc475e801104d2009c9e881df0ce22c14094803d2dd61c5c18b80490af61d0c2c380af050a2014b8b80f50176006c0e88ffb07b621a200dc069003603d4b8b808d03be0ac43888c8d0a1e16a40588763017902be024831700221c5c338802704d204a401e8b050e86161c057828f061a0dd2057d3d121de1c3c3338264807b4f441348671062e22f49a28069044e0a42008c129002200f407f80af03a2051a057c6dd0dd24f440a084312dd60c5c3ff81051ce20ae4a1980af0bb9050636e86e9062e2d6cbc783f10ffe177473840ff807a004436e86e9062e04a44fb9441087e0fc40a087ff0bba03fc147414183b2050201ec0110de61ba43da8317009204a41429411214e05c44fb93630e2610fc1f883fb056a05cc07a815f2e2e00f44a681672d8205ec5b187591a7105ceb8b941102e6201401f85610aca113412e4173a8222ada0b8c0110de604a4a0894a9156e004414286f302525044853806900360adca54912f0f6a1ba402481df062e5bac07a815f02ce2d445c58b9d0eb211a47cf416780923cc43b180d52d75057e59f8ac1095a2bd2008d3e100224f4445e4011862e0044208863f05d10046094934502520c5c008829082bb18a478341078e424722024c38f0f6a0122081c02b23a20482080c9c702063052061d20105390306bf59426815f1c8c18a8b7880771cfc5e3403180461c7433382ad02bd00469e8801104ea2d6c00882751d750046540826504f20fbc1f290ff07e21f0c008827104ea002413583bf0836006c0fd820300d246d43e180af00061d8c01d8f891f323e4c7d48031233a219c42282290cde1d5c27e8f9e815f1f1405881070b9101763ac8b508077014c057401184e209d4004803b00ba03049b1933f08820fc42a9811b0ffe24944028265002215b2060c03b0012030406181e90201030613c827101821f142a985c1020f201492340c184e209d48a2405d807609c413a80090eee083406081070202504c02e8595225d017601d80c1020e040431a843f03ae114402e415b972e11745c941538e161d7436d404186d6010429a414d8a7e1c3207bc7c524021f0c1b69291029a22fc07b414d8eb612da07bc08301ee1f0c39b83b90f864a4409580830f8a0db41ec83630b8503de041814d044a03dc095940a829b054c0a683ef01065bfc3ce83c921de049416882cd0521054e04186b7029b020c0a68709055a056c0a98277207a1f0c94887c506da09941dc84b30b85054e041870905ae054c166828f021656ac04187090f864a443e2836d021611642e141538f8a13b4a54859d156e11620a6c14d02b61f0c9488f552e8a054a0adc3ef008a1f0c94887c506da4d1411d828302b63d54884811a82b718f40ef40838106056ca66859f0b420c120adc12b01060b840ad81d302ba1f0c94887c506da011c080811b047a1edcbd1415d8f864a443e283ef06da011c08d880505b20d3c3e296872be2460c092829682b71f143e1836d2522020c023811b02560b8465987c30f8a0db494886a70a52449411e95a88107020c3e28a4a8107020c1f4814d0b12009ca5783132496477a0a9c31305c905460138d72829b1f14321414582fe4022041c7c3252205143e1929101060534c0b8f0c829b1f0c94887c506da046a0a2c863255a3fea0a1c28304f61d5209ec143139204f20a1c13d0dda009c0a182ff018d04fe3ea82c6827b050c09e9775027d050eaf88934827f1e940138337126a1f549e8968e827b009c5b0413986222e6a09ad6ff0c8d04ce05d95f108ba243a097c023296a0aca093d3790012088401540ef85d2162437a86df01dd049600483c28243009c530916714c61f5452e811da7a2117208dc0950b91) (ReplayFast.packedGroup 6 0x1bc55580772be2296a03bc6512c5e2e1c361887312363cda037c0550b0e0024013887f154e04ac550802b235a01bc0738a9d0daa1b0c2c88a5b06361e3c8de8071a7c202ea02ac009004e21fc5188051154e04ac550802b01c6106c02f8055235a01bc0468a9d0daa164452d81252c7e3c44327823901750156028805f151a0024013887f143e2a9c095802b1556029c3289597118e2a5c22f862d1ff61494046811b008e3c52028c027154e04ac55080090056038c3188051146221fcb388a8d00aa1c5c555865100d604848a88a9d0b2258fcaa28a5a80df04ac55091ad153a1644004802710fe2a9c01580e302424f8418e91c72a4602ea02ac009004e014443f8a31154e04ac550802b01c62a3402a8aab00d60484036c3eb0b56061a035d1c727e24dca02ac0511462009c553812b1542002401591ad153a164402a955f0bee1c5452d967d0175015639b8a8d0012009c028887f154e04ac3bf8767152e1034386846d2816244c6ed40518e464a44a59876500a24b0c0138aa7152e2a34236812b014e149470c8cb309290146a5987230256161c04294912556094a018cbf515ae01e45a8400b80621f54018806d00de0144005806b00ee01c4047808100aa26bc05787890f5e04f4004899d2bfa45dc4df408180620474028407780e201ac018805100aa11744d78789015e085c005808f0f5e020409e407180d600c4028805508ba26bc3c480af00161a1c3d791ad13ea17cc13481de80d704ac02880310dd203a403b80bd00d6023caf8811f0ce2442488891f90a6e52c40a3406b80a203a40188077017a5d84374807100d601bc0448f2f1e5632547a940898e3e1ba4ad3803100ee04ac038806f1936022429482b3210902f6374803100e201ac12083670e5a14fc8fc8f52815f00c44d7839500122672044c051062e4f7a02ad3d100a1002e028893f00160224004888700aa1dfc31380af018606249f140af823a00c202ac887106202f402a803108ba221c48e92bf11f602ba02ac055006102f6036806b133a030c4f692dd12ea062407f4089927e23bc018806d00e2002404480bd21ea11740a089fa811324fc44388ef123a0024018808901de037c22e40ef80da01bc4fd80c3140656d44ef90f90eba4dc206fc91d110e4afc87a80ae811324fc0048089042e21bc47d803108ba26bcabb899c8113247447788870062037c06192bf011202ba061cf21133902f6477888700da01c405e80ef29da030a077c8ef110e26e4a7680bc81bf00c402a83e5006201b403889fb255e27b4a19815f01e9002e06f803100ee002a06fc93f27a2221c437806d00de002406f94ed06a2263206fc009006201c4037898f134a1c7cabb82170dd21cb40748f7304820d9ca86853f2109030e95789bc817b01b40388997255e266a057ca4729da270a040c00522a10146028803100da01c405e896d004e275400489912be2005c4d484eb139602044c08ef10626273c05781c1235a562c2c4942e810301ac03792e3242e5882028c08100a102f6af881970062086c01389d4810300c4af883951351014600489908063030c028817112ba002402480bd13022644037806b00620354b1889d50102037c4198871194a1e5c4d440df818601440b8895d00122644035803101aa01b40d340c3817a030c06f800912f9037e06180bd0102037ca1a895481bf030c05e8031010201b403581e101aa06844198871194a1ecc4bf40c38102030c06f80ef023250d40b2411980d601bc9719217157103be3d9943512ad037e0618031010201b4035806f03c2012406a9631034220cc4388ca50f66009c4d740c381021ecc00489a101022634a1a802b0de2009c493899d133203bc08889930bea1bc436c87b50a6e1b1c06f40318062030c4b487b30101030e018800912ce01444b680bd12ca01ac03780c324322c72061c221004e25d205ec0810f2202f431691f6817b0204036807100de02f44198835105e21c448d916b110a059c957861502321d742c894ed155e27a44dc872b01861c0c4f8416781020024095803100a225cc4e8899b13d653b406e89bd29ea0fa44d683b317fd02f6004812b006201b40358167017a25cc4cd92dd13d5059e018805100da01ac4b6899125ba273a05ec009006201b4035817102ce069405e81e112bd059e004896712de254c024818b01b225a44fe81670be225acb24897082e350d404041198012265a040c181006225ec036806b031e23dc41c81a503ba4ca44f992dd02e100c60368071023218c4018885922d6221448c812b02e627fc4e292af07d627cc3bf8027262a281495f8a0a80630464018898b00d601bc0138a0525c605c2018c12b023206344f3819300e201ac4ff819111e6230c48d819d141653c41578031140a0664040853b08d211b44ee859513e5067608c8197041e4afc1d48a04833301ac0378198831b064c08c806b00de0214a288a05031a27fc0c888f312364afc50582af03333694a59418d831a07ac4da41938232271408c8173111a23d40c081918232063e0368071255e27cc9d096a713f1062e0368071255e54049c441838a86022a0bcd627067a14a20a0d2af13d904660a083f7001204620a0c05100121bbc0a089911342264c92483eb131e05e4a57899482f301b4013899d0db214dc19a8903110a1ecc8f5898c8283)) (q (ReplayFast.packedGroup 6 0x30c66a8009179a02f44eb831b2be230ba05ec0bd018633543918027199e085c00295f1126a086c1fb81fc81871dec05e8027199e4f8466880091966045c37894b3179a32bc24a85c729ce04140be86c71f6502fe00480c3047d02f601380bd19aa02fc061c04924f902fe0138ccf16d200245e680bd19aa4f84668864f0f661bc461789272c42332c43693a30256333205ec00927c22f34af895488017002ca0a409d80160272057c00b0fb101d603a8e08814f351c5c582a11931025632f88b6810b2e5c3918009181204ac6b3808502963b443168cdf224610940688b0929990216a578d370256359c0138d6b172e00246048d5101ba11b453f8c9f2b3a1c8c9f080bb062614ac6b7819719ee35ac09592051ace457c1db84690d8e4f14abf94fc80a3037493b834a801b0214006805080b71c5c34e400d804e077c379802703be1bbc38b93e10176002439b83b501ce46fc00693df0d3e44248a08c8d01c243bc02d82870a11014601381df0de6021401381df00a21bbc6b98d770f821c8469e8009181e1c8c5cc822122a21624bba980f1aaa564c9fb85e10dc50146042802703be1bbc6b9977527c235541748add0012303c6b38cb3062e164c5cc8ce700a208842d1408995f234f2042c085004e077c2c492d901122be407a408995ba047410b8089004e00246508c0b165e358c18e97751aa617bc2db4089804e0024afe90f508ba31946058b2f1ac655dc43a88db161e5dd46a94085810a022422d8095013f1f5404cc02719c102563d2800901c20b7c3ea8bd118f60c746598b6d2c5a088467289d70e2a338a044c0850012009c0ef8089012a1f5463d40958f4a0024070831d0faa33849f08ce313ae088425a8b6c810b021401381df08121bb2042c0852a8a23fc00b40898faa2f42042d59d2a8a005a041c04901030a7c010407781b20d1a03ac0db1b75017e6bb8b3f19565c646b74055820211ac11f404780121b743788029862e243a012c027019218c401283391ab6350410a8d732946236446192d6804b0aac53d4021801200a401e80250fae009c0048055005200f4095862d0042009402f80a7151a011c5558aa710fe19444638f152fce1202012c05114ea0094037c723029500862938023004200742cf8982804b002c0958aa100522a3401e8a1f00aa2aac0288a75001200ac4b18a970bc20204553802500ea0484037887100ed02060958aa1152e163c01e80090bc200a45468a1f00aa2aac0288a750056194423686db127a020446e86c3024221dc00a8077817e5dfc52d403d80a2052453a403588da4c0cafc4029ace2014453a8009143e00a402a8aab007a04840288a7507ca553c5538651006a00240158a3110fe027c439890912360b6c093403d82560024317803500ee28c401e802b143e01545558aa102fe5fc41ab888c807b287c02a8aab00a229d4004802b152e04ac550817f2fe2222443888d723a245cc8a8803c80ef00d431780090e5201dc082812b00a229d41f78a1f154205fc89a8db303ae0c441b040818b1e58940418a7e80ef01443078a74806b287c0288a7500aa2aac004802b12c603442f0812d154e01dc09080350c1e28c203bc0090bc20144ada8a74808f014453a8077010203440238089010a5b82044c00900a229d403b83ef008e1ca40408ed10bc1011e0408077004e085c0288a7500aa00240158047120624344428877011204848e3838f2f1e46e41fd8a1f0bc2473c072816e8113011c48688770102014453a8077042e002401580890bc2052c16a82dd265a296c5c3838f1c9d0226023890322d62a3404080d100ee014453a8055155618c40fb96e10d7e50b4171817b15424a44afc8a968103085c004802b0102011c4868877013d02060288a750102048403b83ef22022a5c3178027154e085c02a8aab062a161c9828a27020e2a84361872b0b1e1abcb12850f08be4842040c07700aa2aac0138aa70ca2085c0288a75001200ac759867310e61b0c48480470b0e1cc2023c027154e015455582172686117c0288a7500122a34a688a970c5a12040238149012901de02a8aab004e2a9c328821700a229d4004802b146201dc09088ed063a020404f86630ce621cc361885d1236297c97192b90a622a32040c077024228c40138aa700aa2aac0288a75001200ac4b18081006a287a03bc009004e01545558aa70ca2085c0288a7500ee034404085e12b6a2a3402f8481118e4c040534077801200ac013805114ea43d452d831b0026015404c8a31154e085c555809f0cc621cc22f890923162a34a68846900ee2a5a01ac00b006a0d12040c0d101025b8201ac03501071b0c00a4081ace23cba037c05114ea0fbc3be872722362a8447880552a9e052c0538a970b1e579a02ac0510d3e29d2028c009005604ac0138aa1154e01540288737235a57c454e8a5b207a02ec32793a312060c4c6598107022a0cd4546405180aa1c8c0288a1f004e2a9c0958aa1001200ac55586512be2296c037862f0b0e3b3c9f080bb0f1a04d406794ff01062a5a037c06f02562a34004802b2be2296c18d8027154e2aac3288051143e2a843c1879b0f32033c54e80bb152e16442148077aeea2a12037c12b014e106caf8812500a2287c55080090056038c29287cf082e075c0a2812080ab01440138aa7001200ac071887f00aa) (q (ReplayFast.packedGroup 6 0x1f54002805100ae30b4618935f186d015e3ea8395063655dc4eb8875198a0a4c0674051800a04ac6618ce1186a336418d95772efa014443a8a6f1602236cc138bf303bd012e01394af00561c5c39b8a710f2204ac3cd879900561c5c3b687370e1a250c3ce840d21de012cac980bb005e077c0648495094a418c8aa90d30d2e234c62780570126315203dc8df10f20c6c9d1811106ee1a642ed404b8f221e6c09595930f3202ec015802f0f3a1e0c6318d6b0636193c3f0890300961c2c69b871b00120cbc39b84090b0e042c3a98951140e077c25e828b0c79012e6b586c30d8e00d612b81de805700ac025832f0f3a020401381df006a1e443cc80bb016204ac3cd9593005e1e0c06480c300af31b403d8d6a80970cac015403580561e443ce80810f3202ec01380b10f3604acac9802f00121e0c3b88bb9181230546078a4706b62fa457c804b196600245fa851316a200c429c8035178e05ec3c9404b8eca070ca22402b8f221e7404087990176009c058812b0f36564c01787650056015c042872921f6083c06e804b017e077c2c19202809731b46b58d73009633b205fc12b010211ac36380f32c4a234c62783c0810b1d943c8879b0f321e74017812b0102564c013802b00ae02ec05880090f06161c04281df017e11ac061c6c71b0e0c6c1e0868918c502fe6368d6b1ae60404676831b00962afc05f408580561e443cd879d010204ac0138799017602c43b2802f00ae161c260800d010a31b46b58ced0096593c05fcb392c960082042c7650f221e6c3cc879d005e04ac0409593004e00ac02b80bb016202141e08d6f174658fc6794085805e04ac260800d00561e443cd879d0102009c3cc876500ae161c042845f290e5014b258021008a03645ac8a7f0e9502163b288030e42161c317863b010a06ec32340858eca04aca434057810202ec09580091772302460a8a4717b20d6c5f48cb316a2521c2c394052c962f1c003802080571e443ce80810f3202ec01380b10f3604acac9802f00121e0c02b8bb91812305460781e7148e2fd41ad851317d232cc5a88539178e030ca0c85f111b2234c19c88c32ace00aa02bc0570f221e7404080270f3202ec017879b010a0f046318c6d06b632cc62540858eca52cc15d87910f3a020409587990176009c058879b2b2600bc18d8c4f11a632cc0ef80c9100e1aec1c880851659015e3c8879d0102009c3cc80bb005e1e6c05f83c118c631b402b8c3b06b6168c62580c38b26008205fc7910f3a020409587990176009c058879b2b2600bc3c1831b189e21b4469963b0042164c0ef80c9100e16d435d83910d42203c8af95ff172d02060028016805f009c09580090f221e743cc879b0f061d9406180bb2b2635546008d5118ba356c327831b274624c44978809120621b443d88f51236020401780bf017a53d4a5985e11966343419a8ad51a6502fe6b08c01063635541f7829f1036008469980bf009245c464290f881031e443cc80c3017604ac6aa879d18ba1e6c6a880091802356c32793a310da240c5c896210442012411f962300420bfc686402f80121e443cd812b0186564c3c18c010f3a317418d8d551ab61e6405d864f124222246a893a310da1d940178c9d2d562cac0bf91eb017a329404040c3800a030a017c76d0ee200ba00ac021002a585a058c64f0caa35f2017d2cb0f924b3a015cb3915ae2cb4b658aea8037502c98f4005804e0524002401980120eac2934005803209a400240199502023c0958005098200340048add027a4f4422e8a8b15f203d410b9775084211743d2801901621ebc49f886f11aa0d348b98bfa800b00140f881c8800b00141f2840b06fa03d40f895e4800b07c4322801b27a25c5422e8a81025600243e0862d0c5e001425e80c72afa1a1c34f801310c2452c18b8527032a534c03194b1005d006e36e947b0206038c36181df0256002400c801b075a0a0c22e80f51516045c3d7893f110e235408c8bb318162b440158f6717f61dfc07786331e0e4ddc5e18b4b064605fc1e88b770536316c52341198012006422e8a8b0f5e24fc43780f50232047408d8a60823b0df407a411b984a32945784119923a221c437845d1516002400c812b0f4a0c748e880b10efe18cc7839377023203545728abb166a2cbc9078b3705422ddc32a8e3b0c1a1c0208cca5514362a7c516817f16ee0f44552829b18b5006e00480e3062e1b0c00d93d1001200ac7278121063a00640ef812b08ba2a2c50d8a9f02fe045c3d7917d20e624fc10b93ed1062221c07a877f07a20f343198f0707f628b421f82c125b5045e549937f0691040e09580090e461c5c390873d0e9203d4186957d29ca004c0a1845d0a4e006ca3d80191e762a22071d47b01c503fe004817881c71b0c004810527a203bc22e80090256323c54581050efe1a9c00c80d103be5c54bc184bb06921ebc49f883110de040ca998bb31816300c5e18ad1182218b49598111230212948c280e281df0c5cada8e4f050603d2074c4110f99039e241855c81cb2e1c8e38c2081c73b940cd8fc2816f1e2c1bf402fa0de439c7ac9087202a40bc8758fc1014200bc17c8201016e224a06fc22d16f1033e8b380bb291a0efc05d8027023a35a205fcd610176195405f40c38faa02f205fcd331ac24dc46aa40bda7c233440138ccf017e) (ReplayFast.packedGroup 6 0x12940998b9a81175fe408a98050ef61e04061895080fb1d1401c40578dba00746cf82871c1a011eaf880132ff260143b28313062e025400b807c8073011c00e97f9022a1dfc02b827304ce09c413780391b3e03b4af8890115e5015e02397f9300a12f402380132ff204543be877b00ae379c18980bb0d962e6a02bc057050e0a2c02380130efa1dec3c08e2b1c7237b4706869b121e04cc09c405780b6011c00e97f9300a1dec05d84bd00ad011e36e87670eca1ae4aab80398f761d9cc0297f924421c3400e87bd0efa1dec3bf827104ce36846cf8d89011e00e42b184950192364a01cc08f003a6014bfc92211b2e1df43bd980927fa364c6c6866f0df235f200ec01d2ff21ef4c0287bb0072158cc0492210ab601cc18980f280736014bfc801d0efa1dfc24a803904fe0a2413988e10e9a022c7018049008e1a2c25e408b8efa1dfcbfc8495022a00e43a6981f09b638ba023ce1b1bb6379471180ab108d00e63be877f2ff212540778114803b00743a680392ff2031c08a4039aff2045426784d31c5e1d3400e40299c0615446d3401daff2045400e8e2b09a638d200ed7f9022a13a426a8e2680275fe408a98050efa1d9c3b2877f0f020aec00e801304fa561413f82672b9a12ec05c401d85765fe4c028047005200e406c84b724425edc25e801d0d1603cc6c08d891b26365c045852b021609cc4708d8b1b4204bca0b8d8d029e2122085d7f9022a367c081c4dd1b3503cebfc980501b25edc08a874d01df03bc27484df1c4103be70e84e11c69036601c97f9022a1d3406c91f9017302e4076c0ed29263652076c4c709aa364a06ccdb11b5613546c040398ece1d941458271050e024c35e80d9007236c46d3877b0f020c5c3a38de7121d00e601c818281b31d943b386bd0ef61eec06c87471bce1c3412c40d9aff204546d88e2b23f20362049c27105165fe4c0287670eca12f43a386b88053011c15d97f9300a1ef43dd809301e603bc1458271050e5f5c70380ed1bd238c43b387650ef61e0471286bd0d2a00a2077c0f3008e024c15d97f9022a03bc6cc8e2509a638ba079c04701260aecbfc811501c603bc1c482bb008e024c07180ef01e60a24bfc81150f7a107c88e8493036a192a079d7f9022a60143bd877f010229ec7048289125103bebfc98050f7a1eec91098090ab6022c00e84bb2ff2045436e875e81c75fe4c0287bd0f765f5c07180eda44260242ad40e3850e09c414597f9022a1df43b387650ef61e0435e80e31c56381418b890f0d8e0402071c28b2ff2045426684cb1c69030e252890e81275fe408a98050f7a1df43bf87bb1b5a024c6d484950ac615846d5844d099e126c01f8d8081275fe408a84d909b636c41458d80808f1df43bf97f90f7a60143dd80730576024c02380e30186034c2b18495022a03b426e84d91c5d03b670d84e31c39034e36181150f7a1df43bf87bb1c4a13642738e1701a63652061c6c32ff2045407680c31c2e137471340e3808e038c076874d1c5503b6bfc9805096e488425e802320720aca071c04700e65fe408a98050f7a1df43bf87bb01c638c47158563092a388426b8e3481c7011cbfc81150516038c0768d991b26135c6cd40edaff20454c0287670f7651bc91088e10e1a0acc01184b681c701ccbfc8115300a1ef43be877f0f7612542b18d95018f38942728e26808f5fe408a804709aa132426784d31c5e1d340618e20808f01ccbfc8115018e011c3a680c301b338842628e34808f5fe408a87bd0efa1dfc3dd80d905120a2c6c88d990986364c24a8561089a1ccc6c18123094a011a06cc1150f7a1df43bf87bb1c62367c26180d31c41031e03997f9022a1ef43be877f0f761b0c26384cd018e386c6cc80d3892a22bc480803f0fa5031ebfc811509a2131c3618e1d01875fe43be87670efe1eec24a89010a7e0acc3a3870c812701ccbfc8115300a1ef43be87670eca1dec3bf87bb0126125445785630186031c36184d512020364138803f0d7a034cb62808f0ac202ec3a38de681b336341608d88818f1ef4bfc98050f7601cc3be877f012612542b180c301b2016c3bd97f9022a60143c08b4f12a21294038409380e65fe408a98050f7a1eec04980e30ac6030c26380c681c75fe43be877b0efe02fa06cc0d9058237dc1448df081b337841448dd8818f024cbfc81150992031c1608df705163632063d7fd1bc1030e6ee82c11be902fe01780c88127376c1608df2810b00bc2f040818f0201243be877b00a6008203ec77b0f022d44ad18b7480eb172c3bf833b00e9016e3bf802e80af362c6ca869b1b410146af8807c806b161c09a402fabe200ac96180808057009c02b800500961e640048b8d00561cdc38b8a710056012c02b8035000a0024028802f0f361e0c0ef82ed2b063124049810d2a7d00d636186c90069015e00487910096015c0138c1480af012c004879100a22fd43cd8c090f3202ec015802f0126016c5f44051a5ca00aa025c02700a2012c002879d0f3613acbfd804b005e1e7402884eb0faa17bc00280ed0c5e04ac6708c3526de5df406e8a6f160207d455a405180960014017812b0f3a1e643cd8783004e01442fc85ef001a033c2c7813f0d8a1f546188cbf0636310a028c027009600ac017879d0f321e6c3b280572d5603d410b805080af012c47f802a80a3)))) (q (q (ReplayFast.packedGroup 6 0x162c43b977f27025dcc6aa4015802a00241c787b501c100ce019804d22ce0082019c00d000601248b38039006618b401f80d5009a009c6b9804f00aa34f4ae28ca323a221cc484833500e101560278729006613040948ed101ee3b3a027d167009a009c6b98039002a339c0f0803f01aa00cc004804902522e64110834d10e621d448488372c4602ec027873b0dba161c68e8d230a51013eab58d3c809b011c3ea80150131011eaf8821a807f459c0048015007d00ce8b38009002a00cc01fcbd10faa303a019c02f007e117c094803900120af408291670982012400a8ce700fe35540f0936d00ee091c762831b0642208446e815510722f240c2882b1032500c2e58032807f459c01781510072459c017800902520af4260807f1aaa04142358fb08073459c00a91f115fd00ce2fd8077104203540ac805902aa055c26093a928462afc08788dd063e20e47618185105602bc22184a3096e3ed2014c00300c100569e8802700520efc01980051ae60efc5998d5501ba319c18d801500722e64110834b06e221cc235846d1212045469e9379264e35dc1eb80ba80730efc59980dd18ce0fbc391831501065dfc43988751212236c0a98d3d0a82041c1fa8d76802b2ccc6aa80dd0d8600e408a86c708d602ec18b868f1aee198c5cc829f00fe005201cc6c31666355406e83f3173208841a5887310ea242446d808908da076c36d4033800a000c0138029077e35cc01983ef0e464c82019c3bf17320884633831b062e4e846b380330b9e0082019c00d18ce002402480ad10e621b448488792c4645c49d280ba805300241df8005181d00761b28017295e0074a8288fe803b0d94a5780f50012005c017871726ce1cdc38e812b184e0b44646401380120402001d7f90052007400180130f760a343a8402980520454019877b0efe1e045a7823f0bda60144a84029822a00cc001801d00261df43bf8e0f1bf20bdc01c8e07007e381426884c51c1a380c14284951bb214ac4328028807f0454019804f1c0613747068911003a1d943b480750bc900e608a80330996135c702804f1c0500ce00180130f761d4400e87530a020454019828d0efe0cec142877d0ece1dec3c08dfd1c12377c6e095f101020d0c0b08dd3267e109c02a810117b2387449a814d092900cebfc8115000638dc0098dfd05ee373400e87bb0ea21d4c1428ddf051a09e47048deb0102537c032884b10ce46dc6d780571c3a015420d8307008d000e01c801d051a1eec00982e9302200fc02d8039003a004c3de87bf0ef61dfc3c08281282200cc2f08067051a09d40268002807f016c01c801d0f7a1efc3bd877f0f0205b4140912f00d2504401f828d000617840e791b280071eec00987bf05de1ef43be877b038e36d46dc8dbf000619bc1618b9c80cf00743bf878102d6041202bc77d0efe607201cc0570ef61e0401c877f0f7e004c040939f047e007403281150efa1d943b4806723ea601c0b085e712a217b47138dcd0baa38ca033c0570ef61e0401c877f0f7e004c040939f047e045402a87bd0c8a045400e912f00f9015e01c808100ce0072027c01d0efa1dfcc0540398efa1dec3bf80390b121d0c2c381151c1a125470180cb14da1cd404740399c0e004cc1187bb1c12013c01c8e04809f007404d84f91c06135c08a40398996481408a401d8efa1dfc02b80872ff2045400e969b0832137c2698e16803b00e404897f9022a007404380570efa1dfc2c3849501de013c26f89110f7a19143b2877f0f021da42e585e501b6058c6df95211e59013e08a877d0efe125407787430152013c71b82f70af2024c2e592870139024e3be877f092a045448880ee80735fe408a805700261df43bf8dfd2d3600e2048ce332ff2045404380570efa1dfc26f969b1c3d022e0178d50803b601c0e8801c80fb38746df85ed01b500763b287690bca007202ac77d0ef61dfc3c08054803b01f4719807d1c1602046e780131bfe021c02b817702ea022c71497b7003a387a045c0810152134c6f7808b022901f604380570efa1dec3bf878100fa371c0248081012205dc0ba80931b96134c6f78575212204544a88dc90b0a07cc89b40939b8e5edc6e4801d89be04542c28b4f003902466e6807d810e015c00987bb00fa17442ea8e092be237f471391971bd61dcc8fe875080fb021c03e8056811713043bd877f0f02254404881f30cc202cca69407d80261efc03e808b273e0204704408b80fa1dec3c089511c1101f63be877f0b12161c24a811500261efc3bd878100fa137c9cf89511c05021e02b87bd0eca1dec3c087691b3a2c846c28d9b0bca174403e80db1b0619140fc816912a2364203ec77b0efe162453d40578f7a190a023c01308fe021a01cc0131b1e137c6fd401d8efa1dec3bf8781020208fc236810880275fe4c02801d008e04540098039297a040c6c940478072024c14397f90072601425e805700fa011c703407daff2601401c94bd0026045427184d91c3900e602b80130d8600e400e97f90ece1d9435e83130e8e01f46ca8e2504fa038c069407d80725fe40098747062e007408a84cd011636641438e0680af004c01c801d2ff20454c0286b504e2517a009c01304e6004c00e82711b3d004e00e80132ff20454c02877d0ef61e0402b84bd00fa367c71582871c1a57c4045831102b6) (q (ReplayFast.packedGroup 6 0x2cfc0048a4707ca102cafe8d6f0b225e1c0108ca510da605400a4019800a0c5c1de83af27c210840f680bb022a0fecb118ee90799005658980ba802757c40028009148e0054009800d167e31cc00c8d610f0e5dfc43a88db02560004b6f800502560034013800308da351c01487a0803300140048a4718e60054009812b274218b40008d6f0b22009c01f8003174658fc0588070802b00140284013800a00245238cab001a2cfc0958001002218b421280d5301e0082008c005025600040048a47001a2cfc00f8d60801b009c0f58005001a351c2c393d2801b00140068cab0012291c00380331746000c11091c710e6242431881eb0c8e4f842c480bb066a0452006c631007e105c01380050256000493d8d6f0b222e8c0a48cf30012291c0019183017602c4b1f801118e50016002800c80230fac008400599660014017801511fd001600286ec802301542098415071a4fec3829408800f0cfc7e98024800757c40118021001230540018b39002233b40f0801318da001c6b58111006e100c6ad85f5001f18b4ab88114800f002460a80031672008c0108c6d194a21d441b8873123603540088ced03c204ac89d93a10002068c39587370e7200e430589d91af9000e0018ca70046004400395450249001e0958003194e0064b3285252cf235ac10a863107d6008c01080110026003c63686532d11000e0199671025657c41e280230022004c6368125000e35ac3cd91ad056a025c10a800320f1001e0088ced07fa2e741e280230042002460a80071dba35f443d8059110e1db43d540238022004c09580011fa62ce44e4802b0046329c0168c6d082a1f3a016cfd31672002460a80110256000400989c915aa356c2c7832908be0c2c0644023801230546ad801f80560312008c69f0046002418b8011071e00940f6801f004600441c784312e25007e01680090046004401293e101765c546b595f1084204542528b3923a6007c04b8b9d00b60ad40468d4100f212f4791402d804600441c7919e8047106c016401195022ce418b801f23a6025c6538d7d2e2a35ac5ce8009182a02ec32a802300222a9c1d78c6d08420454252804110da5c249c08d5b01a218b469a82b520ed01066b5878b1afa19544428919016e4e8cb958b770e02356c000858b02f6143c31686208047002460a83bd27a200846368ca5025621b49d18000803f0c54060869f22f231b40048c1500a635f4b8a801f1ad64f843168d5b2c9e1084553401f80a65c5437b80470086071415c8041003e008c2d6404780123054316804a808745e418a872307de00248cd82eb15ce011c032886b0086018494d87e2808f466c5738b39062a0fbc39182eb00e645e46368ca700123054000817f22ba0a7c553403781ae4ea42f88ab0805b0524676401d81ba34e200cc71700d9005e8b38cdf002e0036af8800c802f337c00b8a6b1fa6337c00c804719b1006666f801714d6098c0174017abe2006466c8009002e2f3a00cc4eb0f4a007400c4017801a005c016821726b644a405e845f28a5006600c8009179d006666f801900924f84019804d019e00dc5b58c790d8a0cb200ec019006623fc09e4019803a57c4618400380060062032c00302b9010e001804280c3000ca7d405b800648a202cc003064d015e001911a80ab000cb54405380064aca027c00321f5013600196288083000c12d403f8006571201ec003226900e608285e1008a04947d340358f1e3ad200ac00917760eec0208633090600542e4402580a600e200ac4090006120c08986330b8206fc001876f004600d498c8015090618ccae9802501fe039a012c7c30ede5bfc01240398092008201ac4830c6617043b79524804b000c31987c70aaa2624bed4015a37e1192006c0270faa00bc00a81150d96086c00280170f4a00e407e80fb01d603c402284eb001a092c01e95dd0f5e24fc437803508d21e9402295dd0f5e24fc4378905004a005a01ec0030b36343c92596c50cca58a47f1400d8006005410d8005001900e60048115000a0054001937f2bba086c36580170f4a5aac7e98045178213ac3d7893f120a21bc01a8469004900d66168bcb2c422d9a012d443207a2f545b89621186d005600287d5186a00245e9801d0f4a04040178017022a04ac9d08fd3000233645378bc1002a40f467440158b221e24364807b0bb10036b5580168003459c0008039007a57c461940018002009401c93e10d5500060018015004a00bc31a803906ca005c98a83eb0e6e3bc400684c1006a1a2c582803f09d60c9c7e9876d024a10348778913000240fc3ea8015004a00bc7788009007244cc5b6403f804a00e404f403d8faa009201cc005004900ce00194b2804b000c01294b3002900960048c0f004a328c0138d73173208840198d3d001a11a401a82d30d8e01c201ac009002a0e3cb7580e0804b00cc00a8035001a130400183eb0c624c54c078024806b000c00a80271ae64e847e9800d1ace00842fa9628806700cc65180151fa600f40018009009200548828b99006a4e846b38c0f004e1c846b98b110442339c8e3886d10f23b74af88c66806b00ac00a8637006900ce0019405002b00cc0268009286a303caf88033009a50d463393e1004e013401994351ae6003405d8015295e34f200ac6c70f1a193c18d804d166600547b78429121a) (ReplayFast.packedGroup 5 0xee03a8c26802f002401d801712a201cc2128949006100ee2c8803100da00bc3c794851a621cac06892a5299900c618e817f21f223c447b8921111e1e0cb9e91ce8033013c01e8001295e01dcaf8800d0a2600243288047009201c43c78591008a0064018804b00760c8c8b24031809e0034000803d295e01dc28995f10012011c022862d0cd6149401f808d0062021479c980f004902164e48124808b00240388049295e3f4c010804516920494b45408180e201cc00f822100d501de0068651009e019c02c805b0c5a018c037d5f100c9018e2c8800900be58dcb1f888900c23bc401f805324e600da01ec00d0002013ca57805700b6018c2c4811506b600f2031c5af0056273202bc5af00562734289857b0b1204549e2803c809f013c56e81150cd6002409591ad22764f849d0846100020034395807f00ee1b1ca7e86af00ce017c1b882ab0101013e8d68add001a085c08a866b001204ac89d93e127420004395807f0d8e013c230807729fa017c1108060809f04549f0807f0d8e44ec395812b00024e843cd927b001a19ac39192010066105c02780cd0a4a01dc24a952920220a6c3a282e6807b4f8403f4005865e0c54391800525a6018c01e4005804e00140378495017e015c0a483ed03e23af40ec829f051a008404281051ebe394202bc72307de015c000814900de001408a802700060c54b908a2716f202fc24a81f1087a509c0eb80df2a161cd403f86c720210016002869f0019001618a94570dee0fbc18a8723082257844404003800a000a041c005014d00c6002803080bb001402e4021800a008201dc0050075020600280b480ff001405d407d800a5b0203dc0052b2501de0028a6c80eb00141074073800a327a038c005181101b60028c8280cf00146994065800a3152030c0051715017e0028bf480b7001469b4059800a332202ac00513c9014e0028b1e80a30014560404b800a2f1a024c0051771011e0028c008087001462e4041800a2e4201cc00516e900de0028c98806b00145b1402f800a30a2016c005193900a60028b5e80470014583401f800a2e5a00cc00515ad00560028b2c802700145754011800a2caa006c027000a004c679800d167e00245238003002208845d183ef06220a7c0958015004200940008cab01aa05fcb80937b1a7100460028003002633cc0048a47001a2cfc09593d1000231cc18d8015195605fc00c8005025600040068b3f002a32ac0bf8009148e004c67993d118e60c6c0018021004a0354652915d002245dcb80886d01424e848b588791ade017c01a85910c7260541d24015800a004c67993d118e604ac0008003001a))) (q (ReplayFast.packedGroup 4 0x342899677123e241c19a800e800f005400b871722ce003401380030256001c00c401781d2539400a87230e2e009c00791670f3201fc3c18771025600040068513000619449d08009066a4f14481857b123240ec9b8802505364a0403e808127461644b95802e802b459c00a80130019005609580010a26459c01380030f961e6403f8a71022a0da49e240138a56004609587170e6e0d8c961876d0056006c3864007804e000c027812b0002194402b8007002200ac03d87cf0062105c01640118022001c0138003009e04ac00095f10ca218b401f80168023001c0cb80270006013c09586f70002015caf885130ca214ac0048011011a1494009801f005200e42c8878f1a62272402e40138c5a065c013822100f2231c78a845f08d2172408a830b04890046013800300f6022c05e80432c7e0102003c0270006013c095800100ae57c4328800700f6022c05e8043002258fc0198040800f009c001804f02561bdc00095f10a26194429580090076004c7e9800700422d240928015078a14940268fdb026204dc09d8fa3203e3a3407d81ab234601a48048f390982162499c90af1e7620b405284f311a2256c85240158ca2013c0408591002a00d40148039063a1e3c07c40158b221944110806b00da58fc017401380460054009964500a1) (q (ReplayFast.packedGroup 3 0x58dcb95853910b622244368515058a4b8cb6980e50146002a009c12b0002459c00380112742016c2c8800500c2002402f80270006003c006865100260164b1f806e802715dc008d167004e000c003800f22ce04ac01e8066800b00cc0959167295e001c02980050012042402f800100220fec0e98417006e05fc00e932900cd00468b3812b295e00140038059004e000c007800d0ca200043e7927b2a8600ac02d80650c5a018a007c737002250e476740078026001c01587cb22ce04ac000800d000e00ac289802700061cac39c967700fe247c48383350cd20452003c12b0002459c0138003000e1cac39c873700fe) (ReplayFast.packedGroup 1 0xa57800522ce009c001800f001a001c09580010012017c03080112742016c00980832be200dc18e85910442015432880650f1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37395 : (runProg 6 (evenMask 217) (s37395,get4 s37395 0) p37395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h64 h69 h79 h84 h108 h112 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z7305,(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z4675,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1574 u15 15),Z5380,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2264 u48 48),Z6534,(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨Z290,Z3585,(R Z7663 u108 108),Z290⟩,⟨(R u84 Z1010 84),Z4844,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1746,Z5517,Z1746,Z1746⟩,⟨Z2607,Z6813,Z2607,Z2607⟩⟩,⟨⟨Z487,Z3763,Z487,Z487⟩,⟨(R u7 Z1149 7),Z4985,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1863,Z5661,Z1863,Z1863⟩,⟨(R (R Z2744 u54 54) u61 61),Z6936,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z620 u15 15),Z4203,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1387,Z5253,Z1387,Z1387⟩,⟨(R (R Z2055 u48 48) u56 56),Z5954,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7079 u111 111),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R Z7449 u108 108),(R u65 Z32 65)⟩,⟨Z882,Z4768,Z882,Z882⟩,⟨Z1614,Z5420,Z1614,Z1614⟩,⟨(R Z2346 u125 125),Z6622,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z3637,(R Z7744 u108 108),(R u7 Z336 7)⟩,⟨Z1032,Z4881,Z1032,Z1032⟩,⟨Z1765,Z5560,Z1765,Z1765⟩,⟨Z2637,(R Z6859 u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u79 Z526 79),Z3806,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u57 Z1245 57),Z5012,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5693,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6974,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4299,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1410,Z5305,Z1410,Z1410⟩,⟨(R u121 Z2119 121),Z6026,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z7130,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R Z7527 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z4791,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1658 u128 128),Z5445,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u112 Z2495 112),Z6717,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u65 Z421 65),Z3674,Z7771,(R u65 Z421 65)⟩,⟨Z1082,Z4935,Z1082,Z1082⟩,⟨Z1818,Z5600,Z1818,Z1818⟩,⟨Z2665,Z6891,Z2665,Z2665⟩⟩,⟨⟨Z558,Z3860,Z558,Z558⟩,⟨Z1290,Z5193,Z1290,Z1290⟩,⟨Z1952,Z5741,Z1952,Z1952⟩,⟨(R u120 Z2908 120),Z7003,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z696,Z4403,Z696,Z696⟩,⟨(R u84 Z1440 84),Z5331,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2183 u108 108),(R Z6154 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3207 126),(R Z7168 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3534,Z7596,(R Z165 u20 20)⟩,⟨(R u84 Z947 84),Z4820,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1715,Z5477,Z1715,Z1715⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z464,Z3718,(R Z7820 u111 111),Z464⟩,⟨Z1119,Z4956,Z1119,Z1119⟩,⟨Z1834,Z5626,Z1834,Z1834⟩,⟨(R u84 Z2701 84),Z6907,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z577,Z4027,Z577,Z577⟩,⟨Z1339,Z5223,Z1339,Z1339⟩,⟨Z1974,Z5784,Z1974,Z1974⟩,⟨(R u57 Z2947 57),(R Z7049 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z770,Z4535,Z770,Z770⟩,⟨(R Z1498 u125 125),Z5355,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6394,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3327,Z7265,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3403,Z7356,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u79 Z1582 79),Z5388,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2295,(R Z6554 u108 108),Z2295,Z2295⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3593,(R Z7693 u108 108),(R (R Z295 u69 69) u72 72)⟩,⟨(R u84 Z1014 84),Z4853,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1753,Z5523,Z1753,Z1753⟩,⟨Z2612,Z6840,Z2612,Z2612⟩⟩,⟨⟨Z491,Z3780,Z491,Z491⟩,⟨(R (R Z1205 u20 20) u56 56),Z4991,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z1868 u108 108),Z5667,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2761,Z6940,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z629 79),Z4235,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨(R u120 (R u112 Z2073 112) 120),Z5974,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z3022 57),Z7085,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,Z7466,(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z4774,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u64 Z1624 64),Z5429,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u126 Z2382 126),(R Z6642 u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z340 7),Z3644,(R Z7750 u108 108),(R u7 Z340 7)⟩,⟨Z1049,Z4896,Z1049,Z1049⟩,⟨Z1782,Z5579,Z1782,Z1782⟩,⟨Z2647,Z6867,Z2647,Z2647⟩⟩,⟨⟨Z546,Z3823,Z546,Z546⟩,⟨(R u57 Z1254 57),Z5017,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5700,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 Z2818 126),(R Z6978 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4319,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),Z5315,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2126 121),Z6070,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3089 64),Z7135,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R Z7542 u108 108),(R u65 Z70 65)⟩,⟨Z909,Z4797,Z909,Z909⟩,⟨(R u1 Z1672 1),Z5450,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),Z6731,(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3689,(R Z7783 u108 108),(R u65 Z428 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4941,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1822,Z5606,Z1822,Z1822⟩,⟨Z2674,Z6895,Z2674,Z2674⟩⟩,⟨⟨Z562,Z3864,Z562,Z562⟩,⟨(R Z1312 u58 58),Z5199,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z1957,Z5753,Z1957,Z1957⟩,⟨(R u120 Z2916 120),(R Z7012 u108 108),(R u120 Z2916 120),(R u120 Z2916 120)⟩⟩,⟨⟨Z702,Z4423,Z702,Z702⟩,⟨Z1464,Z5340,Z1464,Z1464⟩,⟨(R Z2188 u108 108),Z6202,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3255 127),Z7194,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3548,Z7613,(R (R Z189 u67 67) u72 72)⟩,⟨(R u84 Z998 84),Z4828,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1724,Z5494,Z1724,Z1724⟩,⟨Z2556,Z6762,Z2556,Z2556⟩⟩,⟨⟨Z472,Z3729,(R Z7834 u111 111),Z472⟩,⟨Z1125,Z4962,Z1125,Z1125⟩,⟨Z1838,Z5638,Z1838,Z1838⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6912,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩⟩,⟨⟨Z584,Z4063,Z584,Z584⟩,⟨Z1344,Z5237,Z1344,Z1344⟩,⟨(R u7 Z1984 7),Z5802,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z7058,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u79 Z787 79),Z4555,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u126 Z1535 126),Z5361,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6430,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3352,Z7273,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,Z7375,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4736,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5403,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6570,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z3606,Z7706,(R u7 Z302 7)⟩,⟨(R u84 Z1018 84),Z4860,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1757,Z5528,Z1757,Z1757⟩,⟨Z2619,(R Z6844 u108 108),Z2619,Z2619⟩⟩,⟨⟨Z503,Z3786,Z503,Z503⟩,⟨(R u84 Z1219 84),Z4996,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1873,Z5674,Z1873,Z1873⟩,⟨(R Z2769 u125 125),Z6949,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u79 Z641 79),Z4263,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1395,Z5275,Z1395,Z1395⟩,⟨(R u57 Z2095 57),Z5990,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7107,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R Z7486 u111 111),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z4782,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1635,Z5434,Z1635,Z1635⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6682,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z3651,(R Z7755 u108 108),(R u7 Z344 7)⟩,⟨(R (R Z1070 u69 69) u87 87),Z4924,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1790,Z5589,Z1790,Z1790⟩,⟨Z2656,(R Z6879 u108 108),Z2656,Z2656⟩⟩,⟨⟨Z550,Z3835,Z550,Z550⟩,⟨(R u121 Z1271 121),Z5031,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1931,Z5713,Z1931,Z1931⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z6988 u108 108),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z684,Z4351,Z684,Z684⟩,⟨(R u84 Z1428 84),Z5319,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2140,Z6094,Z2140,Z2140⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7148 u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3506,Z7588,(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,Z4803,Z932,Z932⟩,⟨(R u65 Z1695 65),Z5459,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),Z6740,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z440,Z3696,Z7801,Z440⟩,⟨Z1107,Z4946,Z1107,Z1107⟩,⟨Z1826,Z5612,Z1826,Z1826⟩,⟨(R u120 Z2693 120),Z6899,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z566,Z3881,Z566,Z566⟩,⟨Z1320,Z5206,Z1320,Z1320⟩,⟨Z1963,Z5759,Z1963,Z1963⟩,⟨(R (R u120 Z2926 120) u128 128),Z7020,(R (R u120 Z2926 120) u128 128),(R (R u120 Z2926 120) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4439,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5344,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2196,Z6310,Z2196,Z2196⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7204,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3566,Z7633,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),Z4833,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1735,Z5501,Z1735,Z1735⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6789 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z479,Z3737,Z479,Z479⟩,⟨(R u7 Z1132 7),Z4973,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1847,Z5645,Z1847,Z1847⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6922,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩⟩,⟨⟨(R Z594 u108 108),Z4087,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1358,Z5242,Z1358,Z1358⟩,⟨(R u7 Z1992 7),Z5823,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7064 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4575,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u126 Z1542 126),Z5368,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2246,Z6454,Z2246,Z2246⟩,⟨Z3359,(R Z7288 u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,Z7424,(R u65 Z21 65)⟩,⟨Z869,Z4742,Z869,Z869⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5410,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2339,Z6606,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z312 7),Z3620,Z7735,(R u7 Z312 7)⟩,⟨(R u84 Z1022 84),Z4870,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1761,Z5540,Z1761,Z1761⟩,⟨Z2629,(R Z6852 u108 108),Z2629,Z2629⟩⟩,⟨⟨(R Z519 u15 15),Z3800,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1235,Z5006,Z1235,Z1235⟩,⟨Z1894,Z5681,Z1894,Z1894⟩,⟨(R u126 Z2803 126),Z6957,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z653,Z4279,Z653,Z653⟩,⟨Z1401,Z5290,Z1401,Z1401⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7118,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,Z7510,(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z4787,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1654 u128 128),Z5439,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2412,Z6710,Z2412,Z2412⟩⟩,⟨⟨(R u1 Z398 1),Z3661,(R Z7764 u108 108),(R u1 Z398 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z4928,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5594,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2661,Z6887,Z2661,Z2661⟩⟩,⟨⟨Z554,Z3841,Z554,Z554⟩,⟨(R u121 Z1279 121),Z5045,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5726,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6995,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z691,Z4383,Z691,Z691⟩,⟨(R u84 Z1434 84),Z5325,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6126,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3123 u108 108) u128 128),Z7158,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z156,Z3527,Z7592,Z156⟩,⟨(R Z941 u20 20),Z4809,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1703 65),Z5468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z6746,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z456,Z3712,Z7810,Z456⟩,⟨Z1113,Z4952,Z1113,Z1113⟩,⟨Z1830,Z5619,Z1830,Z1830⟩,⟨(R u120 Z2697 120),Z6903,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z572,Z3995,Z572,Z572⟩,⟨Z1328,Z5213,Z1328,Z1328⟩,⟨Z1969,Z5775,Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R Z7032 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z4491,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1487,Z5350,Z1487,Z1487⟩,⟨Z2210,Z6362,Z2210,Z2210⟩,⟨Z3321,Z7227,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z267,Z3572,Z7646,Z267⟩,⟨(R u84 Z1006 84),Z4839,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1740,Z5512,Z1740,Z1740⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6802 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z483,Z3752,Z483,Z483⟩,⟨(R u7 Z1141 7),Z4980,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1854,Z5655,Z1854,Z1854⟩,⟨Z2735,Z6926,Z2735,Z2735⟩⟩,⟨⟨(R Z598 u108 108),Z4113,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1366,Z5248,Z1366,Z1366⟩,⟨(R u7 Z1997 7),Z5853,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7073,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u112 Z803 112),Z4615,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1547,Z5374,Z1547,Z1547⟩,⟨Z2256,Z6494,Z2256,Z2256⟩,⟨Z3376,Z7298,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7322,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4679,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1578 u15 15) u63 63),Z5384,(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2266,Z6538,Z2266,Z2266⟩⟩,⟨⟨Z292,Z3586,Z7668,Z292⟩,⟨(R u84 Z1011 84),Z4845,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1749,Z5519,Z1749,Z1749⟩,⟨Z2608,Z6818,Z2608,Z2608⟩⟩,⟨⟨Z488,Z3775,Z488,Z488⟩,⟨Z1182,Z4986,Z1182,Z1182⟩,⟨(R Z1865 u108 108),Z5663,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2745 u61 61),Z6937,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z621 u15 15),Z4207,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1388,Z5254,Z1388,Z1388⟩,⟨(R u112 Z2067 112),Z5958,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,Z7080,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3437,Z7451,(R u65 Z33 65)⟩,⟨Z883,Z4769,Z883,Z883⟩,⟨(R u64 Z1615 64),Z5421,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6626,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z3639,Z7746,(R u7 Z337 7)⟩,⟨Z1038,Z4889,Z1038,Z1038⟩,⟨Z1767,Z5564,Z1767,Z1767⟩,⟨Z2642,Z6861,Z2642,Z2642⟩⟩,⟨⟨Z529,Z3808,Z529,Z529⟩,⟨(R u57 Z1248 57),Z5013,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z1920 u69 69) u103 103),Z5694,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6975,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4307,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1413,Z5308,Z1413,Z1413⟩,⟨(R u121 Z2121 121),Z6030,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z7131,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,Z7530,(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4793,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1659,Z5446,Z1659,Z1659⟩,⟨(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),Z6719,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3675,(R Z7772 u108 108),(R u65 Z422 65)⟩,⟨Z1088,Z4937,Z1088,Z1088⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,⟨Z2666,Z6892,Z2666,Z2666⟩⟩,⟨⟨Z559,Z3861,Z559,Z559⟩,⟨Z1302,Z5195,Z1302,Z1302⟩,⟨Z1954,Z5743,Z1954,Z1954⟩,⟨(R u120 Z2910 120),Z7007,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z699,Z4407,Z699,Z699⟩,⟨Z1443,Z5334,Z1443,Z1443⟩,⟨(R Z2185 u108 108),Z6162,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3208 126),Z7181,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3545,Z7605,(R Z166 u20 20)⟩,⟨(R u84 Z952 84),Z4824,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1717,Z5479,Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z467,Z3722,(R Z7823 u108 108),Z467⟩,⟨Z1121,Z4957,Z1121,Z1121⟩,⟨Z1835,Z5627,Z1835,Z1835⟩,⟨(R u84 Z2702 84),Z6909,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z578,Z4041,Z578,Z578⟩,⟨Z1340,Z5233,Z1340,Z1340⟩,⟨Z1975,Z5790,Z1975,Z1975⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7051,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4539,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R Z1499 u125 125),Z5357,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6410,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3337,Z7266,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z7360,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4715,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1583 127),Z5391,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2310,(R Z6558 u111 111),Z2310,Z2310⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3594,Z7695,(R (R Z296 u69 69) u72 72)⟩,⟨(R u84 Z1015 84),Z4854,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1754,Z5524,Z1754,Z1754⟩,⟨Z2613,Z6841,Z2613,Z2613⟩⟩,⟨⟨Z492,Z3782,Z492,Z492⟩,⟨(R Z1206 u56 56),Z4992,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1869 u108 108),Z5668,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2764,(R Z6942 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z632,Z4247,Z632,Z632⟩,⟨Z1392,Z5266,Z1392,Z1392⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7091 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,(R Z7470 u108 108),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),Z4775,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u64 Z1625 64),Z5431,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u126 Z2384 126),Z6646,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z341 7),Z3645,Z7752,(R u7 Z341 7)⟩,⟨Z1054,Z4899,Z1054,Z1054⟩,⟨Z1787,Z5582,Z1787,Z1787⟩,⟨Z2649,Z6872,Z2649,Z2649⟩⟩,⟨⟨Z547,Z3824,Z547,Z547⟩,⟨(R u121 Z1265 121),Z5019,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨Z2825,Z6980,Z2825,Z2825⟩⟩,⟨⟨Z679,Z4331,Z679,Z679⟩,⟨Z1423,Z5316,Z1423,Z1423⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3090 64),Z7145,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R Z7562 u108 108),(R u65 Z71 65)⟩,⟨Z910,Z4800,Z910,Z910⟩,⟨(R u65 Z1689 65),Z5452,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z6732,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3690,Z7797,(R u65 Z430 65)⟩,⟨Z1103,Z4942,Z1103,Z1103⟩,⟨Z1823,Z5608,Z1823,Z1823⟩,⟨Z2680,Z6896,Z2680,Z2680⟩⟩,⟨⟨Z563,Z3866,Z563,Z563⟩,⟨(R (R Z1313 u30 30) u58 58),Z5202,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z1959,Z5755,Z1959,Z1959⟩,⟨(R u120 Z2920 120),Z7014,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z703,Z4427,Z703,Z703⟩,⟨(R (R Z1469 u30 30) u61 61),Z5341,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2189,Z6206,Z2189,Z2189⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7198 u108 108),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3550,(R Z7614 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),Z4829,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1726,Z5495,Z1726,Z1726⟩,⟨Z2560,Z6764,Z2560,Z2560⟩⟩,⟨⟨Z473,Z3732,(R Z7838 u108 108),Z473⟩,⟨Z1126,Z4964,Z1126,Z1126⟩,⟨Z1839,Z5639,Z1839,Z1839⟩,⟨(R u84 Z2707 84),Z6915,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z586,Z4067,Z586,Z586⟩,⟨Z1346,Z5238,Z1346,Z1346⟩,⟨(R u7 Z1986 7),Z5805,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7059,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4559,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u126 Z1536 126),Z5363,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2241 u111 111),(R Z6434 u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3353,(R Z7274 u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R Z7379 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z4738,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u79 Z1591 79),Z5404,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6586 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z3610,Z7707,(R u7 Z305 7)⟩,⟨(R u84 Z1019 84),Z4862,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1758,Z5530,Z1758,Z1758⟩,⟨Z2620,Z6846,Z2620,Z2620⟩⟩,⟨⟨(R Z514 u15 15),Z3789,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z4997,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1879,Z5675,Z1879,Z1879⟩,⟨(R Z2770 u125 125),Z6951,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z644,Z4267,Z644,Z644⟩,⟨Z1397,Z5279,Z1397,Z1397⟩,⟨(R u57 Z2097 57),Z5998,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z7108,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z7491,(R u1 Z42 1)⟩,⟨Z895,Z4784,Z895,Z895⟩,⟨Z1640,Z5435,Z1640,Z1640⟩,⟨(R u126 Z2391 126),(R (R Z6690 u108 108) u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z387,Z3653,Z7757,Z387⟩,⟨(R (R Z1072 u69 69) u87 87),Z4925,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1791,Z5590,Z1791,Z1791⟩,⟨Z2657,Z6884,Z2657,Z2657⟩⟩,⟨⟨Z551,Z3837,Z551,Z551⟩,⟨(R u121 Z1274 121),Z5034,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1937,Z5715,Z1937,Z1937⟩,⟨(R Z2851 u63 63),Z6990,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z686,Z4363,Z686,Z686⟩,⟨(R u84 Z1429 84),Z5321,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R Z3119 u128 128),Z7150,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3517,Z7589,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4804,Z935,Z935⟩,⟨(R u65 Z1698 65),Z5460,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),Z6742,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z441,Z3707,Z7802,Z441⟩,⟨Z1108,Z4947,Z1108,Z1108⟩,⟨Z1827,Z5613,Z1827,Z1827⟩,⟨Z2694,Z6900,Z2694,Z2694⟩⟩,⟨⟨Z568,Z3975,Z568,Z568⟩,⟨Z1322,Z5209,Z1322,Z1322⟩,⟨Z1965,Z5762,Z1965,Z1965⟩,⟨(R (R u120 Z2928 120) u128 128),Z7025,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4445,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1474,Z5346,Z1474,Z1474⟩,⟨Z2198,(R Z6334 u108 108),Z2198,Z2198⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7211 u108 108),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z247,Z3568,(R Z7639 u108 108),Z247⟩,⟨(R u84 Z1003 84),Z4834,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1736,Z5504,Z1736,Z1736⟩,⟨(R (R Z2582 u54 54) u58 58),Z6791,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z480,Z3738,Z480,Z480⟩,⟨(R u7 Z1135 7),Z4974,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1848,Z5648,Z1848,Z1848⟩,⟨(R u120 (R u84 Z2711 84) 120),Z6923,(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩⟩,⟨⟨(R Z595 u108 108),Z4091,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1362,Z5243,Z1362,Z1362⟩,⟨(R u7 Z1993 7),Z5826,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z796,Z4583,Z796,Z796⟩,⟨(R u126 Z1544 126),Z5369,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2250,Z6462,Z2250,Z2250⟩,⟨Z3372,Z7294,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z7428,(R u65 Z22 65)⟩,⟨Z871,Z4745,Z871,Z871⟩,⟨Z1606,Z5413,Z1606,Z1606⟩,⟨(R (R Z2342 u111 111) u125 125),Z6610,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3632,Z7741,(R u7 Z316 7)⟩,⟨Z1023,Z4871,Z1023,Z1023⟩,⟨Z1762,Z5546,Z1762,Z1762⟩,⟨Z2632,Z6854,Z2632,Z2632⟩⟩,⟨⟨Z522,Z3801,Z522,Z522⟩,⟨(R u57 Z1239 57),Z5007,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1897,Z5682,Z1897,Z1897⟩,⟨(R u126 Z2806 126),Z6961,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z654,Z4283,Z654,Z654⟩,⟨Z1404,Z5298,Z1404,Z1404⟩,⟨(R u121 Z2112 121),(R Z6014 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7124 u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R Z7518 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),Z4788,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1655 u128 128),Z5441,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6713,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨Z410,Z3663,(R Z7766 u111 111),Z410⟩,⟨Z1076,Z4931,Z1076,Z1076⟩,⟨(R Z1815 u67 67),Z5596,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2662,Z6888,Z2662,Z2662⟩⟩,⟨⟨Z555,Z3854,Z555,Z555⟩,⟨(R u121 Z1280 121),Z5047,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5727,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),Z6996,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z692,Z4387,Z692,Z692⟩,⟨(R u84 Z1435 84),Z5327,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6130,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7159 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3530,(R Z7593 u108 108),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z4811,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1704 65),Z5469,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6749,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z457,Z3713,(R Z7813 u108 108),Z457⟩,⟨Z1114,Z4953,Z1114,Z1114⟩,⟨Z1831,Z5620,Z1831,Z1831⟩,⟨(R u120 Z2698 120),Z6904,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z573,Z3997,Z573,Z573⟩,⟨Z1336,Z5216,Z1336,Z1336⟩,⟨Z1971,Z5777,Z1971,Z1971⟩,⟨(R u57 Z2941 57),Z7038,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4495,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R Z1495 u125 125),Z5352,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2213,Z6370,Z2213,Z2213⟩,⟨Z3323,Z7251,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z268,Z3574,Z7650,Z268⟩,⟨(R u84 Z1007 84),Z4840,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1741,Z5513,Z1741,Z1741⟩,⟨Z2596,Z6808,Z2596,Z2596⟩⟩,⟨⟨Z484,Z3754,Z484,Z484⟩,⟨(R u7 Z1143 7),Z4981,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1856,Z5657,Z1856,Z1856⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6928 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,⟨Z1375,Z5249,Z1375,Z1375⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7074,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z811,Z4627,Z811,Z811⟩,⟨Z1553,Z5376,Z1553,Z1553⟩,⟨Z2257,Z6502,Z2257,Z2257⟩,⟨Z3378,Z7299,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3386,Z7337,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4687,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1579 u15 15) u63 63),Z5385,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R Z2267 u48 48),Z6542,(R Z2267 u48 48),(R Z2267 u48 48)⟩⟩,⟨⟨Z293,Z3589,Z7676,Z293⟩,⟨(R u84 Z1012 84),Z4847,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1750,Z5521,Z1750,Z1750⟩,⟨Z2610,Z6822,Z2610,Z2610⟩⟩,⟨⟨Z489,Z3776,Z489,Z489⟩,⟨(R Z1203 u20 20),Z4987,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1866 u108 108),Z5664,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2749,Z6938,Z2749,Z2749⟩⟩,⟨⟨(R Z625 u15 15),Z4211,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1389,Z5256,Z1389,Z1389⟩,⟨(R u120 Z2068 120),Z5962,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3020 57),Z7083,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3439,Z7462,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z884,Z4771,Z884,Z884⟩,⟨(R u64 Z1616 64),Z5425,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6634,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z3641,Z7748,(R u7 Z338 7)⟩,⟨Z1041,Z4890,Z1041,Z1041⟩,⟨Z1773,Z5572,Z1773,Z1773⟩,⟨Z2645,Z6864,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z538 79),Z3809,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u57 Z1250 57),Z5015,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5696,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u126 Z2815 126),Z6976,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4315,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1419 u20 20),Z5313,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,(R Z7133 u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,Z7539,(R u65 Z68 65)⟩,⟨Z907,Z4794,Z907,Z907⟩,⟨(R u1 Z1663 1),Z5448,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),Z6720,(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3677,(R Z7778 u108 108),(R u65 Z424 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4939,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1820,Z5603,Z1820,Z1820⟩,⟨Z2668,Z6893,Z2668,Z2668⟩⟩,⟨⟨Z560,Z3862,Z560,Z560⟩,⟨(R (R Z1310 u30 30) u58 58),Z5196,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z1955,Z5745,Z1955,Z1955⟩,⟨(R u120 Z2911 120),Z7009,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z700,Z4415,Z700,Z700⟩,⟨Z1447,Z5335,Z1447,Z1447⟩,⟨(R Z2186 u108 108),Z6178,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3209 126),Z7188,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3546,Z7607,(R u84 Z181 84)⟩,⟨(R (R Z969 u67 67) u87 87),Z4826,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1718,Z5482,Z1718,Z1718⟩,⟨(R u121 Z2550 121),Z6759,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z469,Z3725,Z7825,Z469⟩,⟨Z1123,Z4960,Z1123,Z1123⟩,⟨Z1836,Z5628,Z1836,Z1836⟩,⟨(R u120 Z2703 120),Z6910,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z580,Z4055,Z580,Z580⟩,⟨Z1341,Z5235,Z1341,Z1341⟩,⟨Z1976,Z5791,Z1976,Z1976⟩,⟨(R u121 Z2949 121),Z7053,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),Z4545,(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨(R u126 Z1530 126),Z5358,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6418,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3339,Z7267,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,Z7363,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4734,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1585 79),Z5393,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2313,Z6562,Z2313,Z2313⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3595,Z7703,(R (R Z297 u69 69) u72 72)⟩,⟨(R u84 Z1016 84),Z4857,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1755,Z5526,Z1755,Z1755⟩,⟨Z2616,Z6842,Z2616,Z2616⟩⟩,⟨⟨Z493,Z3783,Z493,Z493⟩,⟨(R (R Z1207 u20 20) u56 56),Z4993,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z1870 u108 108),Z5670,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2766 u125 125),Z6944,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z635,Z4255,Z635,Z635⟩,⟨Z1393,Z5272,Z1393,Z1393⟩,⟨(R u57 Z2086 57),Z5982,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7097,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3449,Z7477,(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z4778,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u64 Z1626 64),Z5432,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6650,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z3647,Z7753,(R u7 Z342 7)⟩,⟨Z1056,Z4921,Z1056,Z1056⟩,⟨Z1788,Z5587,Z1788,Z1788⟩,⟨Z2651,(R Z6874 u108 108),Z2651,Z2651⟩⟩,⟨⟨Z548,Z3830,Z548,Z548⟩,⟨(R u121 Z1268 121),Z5027,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1925,Z5711,Z1925,Z1925⟩,⟨Z2837,Z6981,Z2837,Z2837⟩⟩,⟨⟨Z680,Z4339,Z680,Z680⟩,⟨(R u84 Z1425 84),Z5317,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2131,Z6082,Z2131,Z2131⟩,⟨Z3091,Z7146,Z3091,Z3091⟩⟩⟩,⟨⟨⟨Z87,Z3503,Z7568,Z87⟩,⟨Z915,Z4801,Z915,Z915⟩,⟨(R u65 Z1692 65),Z5454,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6733,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z431 65),Z3691,Z7798,(R u65 Z431 65)⟩,⟨Z1104,Z4943,Z1104,Z1104⟩,⟨Z1824,Z5609,Z1824,Z1824⟩,⟨(R Z2690 u20 20),(R Z6897 u108 108),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z564,Z3868,Z564,Z564⟩,⟨(R (R Z1314 u30 30) u58 58),Z5203,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z1961,Z5756,Z1961,Z1961⟩,⟨(R u120 Z2923 120),Z7016,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨Z704,Z4429,Z704,Z704⟩,⟨(R (R Z1470 u30 30) u61 61),Z5342,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2194,(R Z6218 u108 108),Z2194,Z2194⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7200,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3563,(R Z7623 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1000 84),Z4830,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1729,Z5497,Z1729,Z1729⟩,⟨Z2563,Z6777,Z2563,Z2563⟩⟩,⟨⟨Z476,Z3733,(R Z7844 u108 108),Z476⟩,⟨Z1127,Z4966,Z1127,Z1127⟩,⟨Z1842,Z5641,Z1842,Z1842⟩,⟨(R u84 Z2708 84),Z6919,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z589,Z4071,Z589,Z589⟩,⟨Z1347,Z5239,Z1347,Z1347⟩,⟨(R u7 Z1987 7),Z5809,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7060,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u79 Z790 79),Z4567,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u126 Z1539 126),Z5364,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2244,Z6442,Z2244,Z2244⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,(R Z7393 u108 108),(R u1 Z17 1)⟩,⟨Z859,Z4739,Z859,Z859⟩,⟨(R u127 Z1592 127),Z5406,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6594,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z3611,(R Z7708 u108 108),(R u7 Z306 7)⟩,⟨(R u84 Z1020 84),Z4863,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1759,Z5536,Z1759,Z1759⟩,⟨Z2623,Z6848,Z2623,Z2623⟩⟩,⟨⟨(R Z515 u15 15),Z3791,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u120 Z1223 120),Z4998,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1885,Z5676,Z1885,Z1885⟩,⟨(R Z2771 u125 125),Z6953,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z650 u69 69),Z4271,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1398,Z5280,Z1398,Z1398⟩,⟨(R u57 Z2099 57),Z6002,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),Z7112,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z7502,(R u1 Z44 1)⟩,⟨Z897,Z4785,Z897,Z897⟩,⟨Z1643,Z5437,Z1643,Z1643⟩,⟨(R u126 Z2393 126),(R Z6694 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u1 Z389 1),Z3656,(R Z7759 u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z4926,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1799,Z5592,Z1799,Z1799⟩,⟨Z2658,Z6885,Z2658,Z2658⟩⟩,⟨⟨Z552,Z3839,Z552,Z552⟩,⟨(R u121 Z1276 121),Z5042,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5720,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 Z2852 120),Z6993,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z689,Z4373,Z689,Z689⟩,⟨(R u84 Z1431 84),Z5322,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6114,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7154 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3519,Z7590,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z938 u20 20),Z4807,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1700 65),Z5462,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R Z6744 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z452,Z3708,Z7806,Z452⟩,⟨Z1109,Z4948,Z1109,Z1109⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,⟨Z2695,Z6901,Z2695,Z2695⟩⟩,⟨⟨Z569,Z3983,Z569,Z569⟩,⟨Z1325,Z5210,Z1325,Z1325⟩,⟨Z1966,Z5766,Z1966,Z1966⟩,⟨(R (R u120 Z2929 120) u128 128),Z7026,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4447,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1475,Z5347,Z1475,Z1475⟩,⟨Z2207,Z6342,Z2207,Z2207⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7217,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩⟩,⟨⟨⟨Z262,Z3569,Z7641,Z262⟩,⟨(R u84 Z1004 84),Z4836,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1737,Z5509,Z1737,Z1737⟩,⟨(R Z2584 u58 58),Z6794,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z481,Z3739,Z481,Z481⟩,⟨(R u7 Z1137 7),Z4977,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1850,Z5653,Z1850,Z1850⟩,⟨(R u84 Z2712 84),Z6924,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R Z596 u108 108),Z4099,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1364,Z5245,Z1364,Z1364⟩,⟨(R u7 Z1995 7),Z5830,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7071,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u112 Z797 112),Z4599,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨(R u126 Z1545 126),Z5371,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2251,Z6466,Z2251,Z2251⟩,⟨Z3373,Z7296,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3428,Z7446,(R u65 Z23 65)⟩,⟨Z873,Z4746,Z873,Z873⟩,⟨Z1611,Z5418,Z1611,Z1611⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6614 u108 108),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z3633,Z7742,(R (R u7 Z317 7) u15 15)⟩,⟨Z1027,Z4874,Z1027,Z1027⟩,⟨Z1763,Z5549,Z1763,Z1763⟩,⟨Z2634,Z6856,Z2634,Z2634⟩⟩,⟨⟨Z523,Z3803,Z523,Z523⟩,⟨(R u57 Z1242 57),Z5008,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1903,Z5683,Z1903,Z1903⟩,⟨(R u126 Z2807 126),Z6965,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z657,Z4291,Z657,Z657⟩,⟨Z1406,Z5301,Z1406,Z1406⟩,⟨(R u121 Z2115 121),(R Z6018 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7128,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,Z7520,(R u65 Z64 65)⟩,⟨(R u84 Z903 84),Z4789,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1656 u128 128),Z5443,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2425 u15 15) u48 48) u63 63),Z6715,(R (R (R Z2425 u15 15) u48 48) u63 63),(R (R (R Z2425 u15 15) u48 48) u63 63)⟩⟩,⟨⟨(R u65 Z415 65),Z3671,Z7768,(R u65 Z415 65)⟩,⟨Z1077,Z4932,Z1077,Z1077⟩,⟨(R (R Z1816 u67 67) u103 103),Z5598,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2663,Z6889,Z2663,Z2663⟩⟩,⟨⟨Z556,Z3858,Z556,Z556⟩,⟨Z1282,Z5049,Z1282,Z1282⟩,⟨(R (R Z1950 u46 46) u54 54),Z5730,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u120 Z2905 120),(R Z6997 u108 108),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z693,Z4391,Z693,Z693⟩,⟨(R u84 Z1437 84),Z5328,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2171,Z6134,Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z7163 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z163,Z3531,(R Z7594 u111 111),Z163⟩,⟨Z943,Z4813,Z943,Z943⟩,⟨Z1706,Z5471,Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6750,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z459,Z3715,(R Z7815 u111 111),Z459⟩,⟨Z1115,Z4954,Z1115,Z1115⟩,⟨Z1832,Z5621,Z1832,Z1832⟩,⟨(R u120 (R u84 Z2699 84) 120),Z6905,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩⟩,⟨⟨Z574,Z3999,Z574,Z574⟩,⟨Z1337,Z5217,Z1337,Z1337⟩,⟨Z1972,Z5779,Z1972,Z1972⟩,⟨(R u57 Z2945 57),Z7043,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z758,Z4507,Z758,Z758⟩,⟨(R Z1496 u125 125),Z5353,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2214,Z6374,Z2214,Z2214⟩,⟨Z3325,(R Z7253 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z269,Z3575,Z7658,Z269⟩,⟨(R u84 Z1008 84),Z4841,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1743,Z5515,Z1743,Z1743⟩,⟨Z2602,Z6810,Z2602,Z2602⟩⟩,⟨⟨Z485,Z3756,Z485,Z485⟩,⟨(R u7 Z1146 7),Z4982,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1857,Z5658,Z1857,Z1857⟩,⟨(R (R Z2741 u54 54) u61 61),Z6933,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z605,Z4191,Z605,Z605⟩,⟨Z1381,Z5250,Z1381,Z1381⟩,⟨(R Z2052 u48 48),Z5858,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7075,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4631,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1554,Z5377,Z1554,Z1554⟩,⟨Z2258,(R Z6518 u108 108),Z2258,Z2258⟩,⟨Z3380,Z7300,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,Z7355,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4695,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1580,Z5386,Z1580,Z1580⟩,⟨(R Z2268 u48 48),Z6550,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3591,(R Z7683 u108 108),(R (R Z294 u69 69) u72 72)⟩,⟨(R u84 Z1013 84),Z4849,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1752,Z5522,Z1752,Z1752⟩,⟨Z2611,Z6823,Z2611,Z2611⟩⟩,⟨⟨Z490,Z3778,Z490,Z490⟩,⟨(R (R Z1204 u20 20) u56 56),Z4989,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1867,Z5666,Z1867,Z1867⟩,⟨Z2757,Z6939,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z628 79),Z4215,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1390,Z5258,Z1390,Z1390⟩,⟨(R u120 (R u112 Z2070 112) 120),Z5970,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u57 Z3021 57),Z7084,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,(R Z7464 u108 108),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),Z4772,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1623,Z5426,Z1623,Z1623⟩,⟨(R u126 Z2380 126),(R Z6638 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z339 7),Z3642,Z7749,(R u7 Z339 7)⟩,⟨Z1044,Z4892,Z1044,Z1044⟩,⟨Z1779,Z5575,Z1779,Z1779⟩,⟨Z2646,(R Z6865 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R Z543 u67 67),Z3818,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u57 Z1251 57),Z5016,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1922 u69 69),Z5698,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u126 Z2816 126),Z6977,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4317,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1421,Z5314,Z1421,Z1421⟩,⟨(R u121 Z2125 121),Z6062,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3088 64),(R Z7134 u111 111),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,Z7541,(R u65 Z69 65)⟩,⟨Z908,Z4795,Z908,Z908⟩,⟨(R u1 Z1666 1),Z5449,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u112 (R Z2504 u111 111) 112) u128 128),Z6723,(R (R u112 (R Z2504 u111 111) 112) u128 128),(R (R u112 (R Z2504 u111 111) 112) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3679,Z7780,(R u65 Z427 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4940,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1821,Z5604,Z1821,Z1821⟩,⟨Z2669,Z6894,Z2669,Z2669⟩⟩,⟨⟨Z561,Z3863,Z561,Z561⟩,⟨(R (R Z1311 u30 30) u58 58),Z5198,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z1956,Z5748,Z1956,Z1956⟩,⟨(R u120 Z2914 120),Z7011,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z701,Z4421,Z701,Z701⟩,⟨Z1461,Z5338,Z1461,Z1461⟩,⟨Z2187,Z6194,Z2187,Z2187⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7192,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3547,(R Z7608 u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z997 84),Z4827,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1723,Z5486,Z1723,Z1723⟩,⟨(R u121 Z2551 121),(R Z6760 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z470,Z3726,(R Z7828 u108 108),Z470⟩,⟨Z1124,Z4961,Z1124,Z1124⟩,⟨Z1837,Z5630,Z1837,Z1837⟩,⟨(R u120 Z2704 120),Z6911,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z583,Z4059,Z583,Z583⟩,⟨Z1343,Z5236,Z1343,Z1343⟩,⟨(R u7 Z1981 7),Z5794,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z7055,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u79 Z785 79),Z4547,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u126 Z1533 126),Z5359,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2239 u108 108),Z6422,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,(R Z7268 u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R Z7366 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4735,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1586 127),Z5395,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6566,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R Z298 u69 69),Z3596,Z7705,(R Z298 u69 69)⟩,⟨(R u84 Z1017 84),Z4859,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨Z2618,Z6843,Z2618,Z2618⟩⟩,⟨⟨Z497,Z3784,Z497,Z497⟩,⟨(R (R Z1208 u20 20) u56 56),Z4994,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1871,Z5672,Z1871,Z1871⟩,⟨(R Z2767 u125 125),Z6947,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u79 Z638 79),Z4259,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1394,Z5273,Z1394,Z1394⟩,⟨(R u57 Z2089 57),Z5986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7103 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R Z7484 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z4779,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1633,Z5433,Z1633,Z1633⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6674 u108 108),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z3649,Z7754,(R u7 Z343 7)⟩,⟨Z1058,Z4922,Z1058,Z1058⟩,⟨Z1789,Z5588,Z1789,Z1789⟩,⟨Z2652,Z6876,Z2652,Z2652⟩⟩,⟨⟨Z549,Z3833,Z549,Z549⟩,⟨(R u121 Z1270 121),Z5030,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1928,Z5712,Z1928,Z1928⟩,⟨Z2838,Z6986,Z2838,Z2838⟩⟩,⟨⟨Z683,Z4347,Z683,Z683⟩,⟨Z1426,Z5318,Z1426,Z1426⟩,⟨Z2136,(R Z6086 u108 108),Z2136,Z2136⟩,⟨(R Z3095 u58 58),Z7147,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3505,Z7578,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4802,Z917,Z917⟩,⟨(R u65 Z1694 65),Z5458,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6738,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z436,Z3692,(R Z7799 u108 108),Z436⟩,⟨Z1105,Z4944,Z1105,Z1105⟩,⟨Z1825,Z5611,Z1825,Z1825⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6898 u111 111),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z565,Z3875,Z565,Z565⟩,⟨Z1317,Z5204,Z1317,Z1317⟩,⟨Z1962,Z5757,Z1962,Z1962⟩,⟨(R (R u120 Z2925 120) u128 128),(R Z7018 u108 108),(R (R u120 Z2925 120) u128 128),(R (R u120 Z2925 120) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4431,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5343,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2195,(R Z6222 u111 111),Z2195,Z2195⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7203,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3564,(R Z7628 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),Z4832,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1734,Z5499,Z1734,Z1734⟩,⟨Z2576,Z6783,Z2576,Z2576⟩⟩,⟨⟨Z478,Z3735,Z478,Z478⟩,⟨Z1128,Z4967,Z1128,Z1128⟩,⟨Z1845,Z5643,Z1845,Z1845⟩,⟨(R u120 Z2709 120),Z6920,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z593,Z4083,Z593,Z593⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨(R u7 Z1990 7),Z5812,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7061,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4571,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u126 Z1541 126),Z5365,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2245,Z6446,Z2245,Z2245⟩,⟨Z3357,(R Z7279 u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z7413,(R u1 Z18 1)⟩,⟨Z864,Z4741,Z864,Z864⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5408,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2330,Z6602,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z309 7),Z3613,(R Z7728 u108 108),(R u7 Z309 7)⟩,⟨(R u84 Z1021 84),Z4866,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1760,Z5537,Z1760,Z1760⟩,⟨Z2626,Z6849,Z2626,Z2626⟩⟩,⟨⟨(R Z518 u15 15),Z3795,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5000,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1893,Z5678,Z1893,Z1893⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6955 u108 108),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z652,Z4275,Z652,Z652⟩,⟨Z1400,Z5283,Z1400,Z1400⟩,⟨(R u57 Z2100 57),Z6006,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),(R Z7114 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R Z7508 u108 108),(R u1 Z45 1)⟩,⟨Z899,Z4786,Z899,Z899⟩,⟨Z1644,Z5438,Z1644,Z1644⟩,⟨(R u126 Z2394 126),(R Z6698 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u1 Z392 1),Z3658,Z7761,(R u1 Z392 1)⟩,⟨(R Z1074 u69 69),Z4927,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5593,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2660,Z6886,Z2660,Z2660⟩⟩,⟨⟨Z553,Z3840,Z553,Z553⟩,⟨(R u121 Z1277 121),Z5043,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1946 u46 46),Z5723,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u127 (R u120 Z2853 120) 127),Z6994,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z690,Z4375,Z690,Z690⟩,⟨Z1432,Z5323,Z1432,Z1432⟩,⟨(R (R Z2159 u46 46) u58 58),Z6122,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3121 u108 108),Z7156,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨Z141,Z3524,Z7591,Z141⟩,⟨(R Z940 u20 20),Z4808,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1701 65),Z5464,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z6745 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z453,Z3710,(R Z7808 u108 108),Z453⟩,⟨Z1110,Z4950,Z1110,Z1110⟩,⟨Z1829,Z5617,Z1829,Z1829⟩,⟨(R u84 Z2696 84),Z6902,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z571,Z3991,Z571,Z571⟩,⟨Z1326,Z5211,Z1326,Z1326⟩,⟨Z1968,Z5774,Z1968,Z1968⟩,⟨(R (R u120 Z2930 120) u128 128),Z7029,(R (R u120 Z2930 120) u128 128),(R (R u120 Z2930 120) u128 128)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4451,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1476,Z5348,Z1476,Z1476⟩,⟨Z2208,Z6350,Z2208,Z2208⟩,⟨Z3319,(R Z7223 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z265,Z3570,Z7645,Z265⟩,⟨(R u84 Z1005 84),Z4838,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1738,Z5511,Z1738,Z1738⟩,⟨(R (R Z2585 u54 54) u58 58),Z6795,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z482,Z3741,Z482,Z482⟩,⟨(R u7 Z1139 7),Z4979,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1851,Z5654,Z1851,Z1851⟩,⟨Z2719,Z6925,Z2719,Z2719⟩⟩,⟨⟨(R Z597 u108 108),Z4103,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1365,Z5247,Z1365,Z1365⟩,⟨(R u7 Z1996 7),Z5833,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7072,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u112 Z800 112),Z4603,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u126 Z1546 126),Z5373,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2252,Z6486,Z2252,Z2252⟩,⟨Z3375,Z7297,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3430,Z7447,(R u65 Z31 65)⟩,⟨Z881,Z4749,Z881,Z881⟩,⟨Z1612,Z5419,Z1612,Z1612⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6618 u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z3635,Z7743,(R u7 Z335 7)⟩,⟨Z1030,Z4877,Z1030,Z1030⟩,⟨Z1764,Z5557,Z1764,Z1764⟩,⟨Z2635,Z6858,Z2635,Z2635⟩⟩,⟨⟨(R u79 Z525 79),Z3805,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u57 Z1244 57),Z5010,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1905,Z5685,Z1905,Z1905⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6972,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z663,Z4295,Z663,Z663⟩,⟨Z1407,Z5303,Z1407,Z1407⟩,⟨(R u121 Z2117 121),Z6022,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7129,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,Z7524,(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z4790,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1657 u128 128),Z5444,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2426 u15 15) u48 48) u63 63),Z6716,(R (R (R Z2426 u15 15) u48 48) u63 63),(R (R (R Z2426 u15 15) u48 48) u63 63)⟩⟩,⟨⟨(R u65 Z418 65),Z3672,Z7769,(R u65 Z418 65)⟩,⟨Z1079,Z4933,Z1079,Z1079⟩,⟨(R (R Z1817 u67 67) u103 103),Z5599,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2664,Z6890,Z2664,Z2664⟩⟩,⟨⟨Z557,Z3859,Z557,Z557⟩,⟨Z1288,Z5052,Z1288,Z1288⟩,⟨Z1951,Z5738,Z1951,Z1951⟩,⟨(R u120 Z2907 120),Z6999,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z695,Z4399,Z695,Z695⟩,⟨(R u84 Z1438 84),Z5329,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2180,Z6138,Z2180,Z2180⟩,⟨(R u126 Z3206 126),(R (R Z7167 u108 108) u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3533,Z7595,(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z4814,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z6754,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z462,Z3716,Z7818,Z462⟩,⟨Z1118,Z4955,Z1118,Z1118⟩,⟨Z1833,Z5623,Z1833,Z1833⟩,⟨Z2700,Z6906,Z2700,Z2700⟩⟩,⟨⟨Z575,Z4011,Z575,Z575⟩,⟨Z1338,Z5220,Z1338,Z1338⟩,⟨Z1973,Z5781,Z1973,Z1973⟩,⟨(R u57 Z2946 57),Z7045,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z769,Z4531,Z769,Z769⟩,⟨(R Z1497 u125 125),Z5354,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2230,(R Z6386 u108 108),Z2230,Z2230⟩,⟨Z3326,Z7255,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z270,Z3579,Z7660,Z270⟩,⟨(R u84 Z1009 84),Z4843,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1744,Z5516,Z1744,Z1744⟩,⟨Z2605,Z6811,Z2605,Z2605⟩⟩,⟨⟨Z486,Z3757,Z486,Z486⟩,⟨(R u7 Z1148 7),Z4983,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1860,Z5659,Z1860,Z1860⟩,⟨(R (R Z2743 u54 54) u61 61),Z6935,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z609,Z4195,Z609,Z609⟩,⟨Z1384,Z5252,Z1384,Z1384⟩,⟨(R Z2053 u56 56),Z5864,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7078 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4643,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1558,Z5378,Z1558,Z1558⟩,⟨Z2262,(R Z6522 u111 111),Z2262,Z2262⟩,⟨Z3382,(R Z7303 u108 108),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37395 ok37395)
