import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s34725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201579544) (lf 2818785292) (lf 57349)) (node (lf 4228243495) (lf 8264952078723155656732) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 9150639002936354357302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 1130531059885998102) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 100064014286855) (lf 999900282278887444) (lf 83417800140907063963435012)) (node (lf 12416622745) (lf 8043591158634331406380) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701903) (lf 1053954471447314508) (lf 69825498701903) (lf 69825498701903)) (node (lf 2105569) (lf 1130525563401519142) (lf 2105569) (lf 2105569))) (node (node (lf 50031738740763) (lf 1053968763756265479) (lf 828759099465662500) (lf 50031738740763)) (node (lf 12027736550504854511622) (lf 8855446056262632734764) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074083391570215076) (lf 9150612001129799385178) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 1103490773510832196) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 8486421091800106762264) (lf 122058139484234) (lf 1368103)) (node (lf 62128917192781) (lf 8855401024664405458996) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726117) (lf 1103500665089097736) (lf 15906726117) (lf 15906726117)) (node (lf 3375461) (lf 74769609474056) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 136349911810076) (lf 972874282441244684) (lf 4630683653)) (node (lf 1466419) (lf 8486340029205837201436) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 8265105217603160948794) (lf 136903762043093) (lf 136903762043093)) (node (lf 8121147447) (lf 138003608223770) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 119860458373196) (lf 1044936278686892054) (lf 84023517546408279781031942)) (node (lf 16778772667) (lf 8855256905078282829868) (lf 16778772667) (lf 16778772667)) (node (lf 53332690018385) (lf 981901275455766612) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260681) (lf 134705744511018) (lf 3260681) (lf 3260681))) (node (node (lf 10738704532) (lf 7895909108658213191704) (lf 936849888703545382) (lf 10738704532)) (node (lf 14027366537) (lf 1080958477025542188) (lf 14027366537) (lf 14027366537)) (node (lf 131407143526599) (lf 1035951068054077536) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 1130534361642156102) (lf 3547567) (lf 3547567))) (node (node (lf 15637733513) (lf 8486466127796380549144) (lf 999907975236239430) (lf 15637733513)) (node (lf 6107586579) (lf 8486529193584326639668) (lf 6107586579) (lf 6107586579)) (node (lf 69826572574799) (lf 137999849668620) (lf 69826572574799) (lf 69826572574799)) (node (lf 3309935) (lf 8191102041038283653128) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9887797112474236461060) (lf 1053936877918584839) (lf 1044953867785797644) (lf 9887797112474236461060)) (node (lf 1098977826827436180) (lf 8634031075386093895708) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930329) (lf 1080966173606936634) (lf 136904298930329) (lf 136904298930329)) (node (lf 206716307161176) (lf 1130522264463933472) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233353) (lf 131955623329876) (lf 12348637210) (lf 48930482233353)) (node (lf 12819325111) (lf 8265060173910305767468) (lf 12819325111) (lf 12819325111)) (node (lf 123709890896033) (lf 9150666041026793046100) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227925) (lf 1103509463866605616) (lf 3227925) (lf 3227925))) (node (node (lf 53328528793625) (lf 8264916047727113371672) (lf 891820483057057834) (lf 53328528793625)) (node (lf 58829979607107) (lf 7896044232040197341236) (lf 58829979607107) (lf 58829979607107)) (node (lf 1621361844068098150) (lf 9150666050922397696102) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178833) (lf 1103509466953613406) (lf 3178833) (lf 3178833))) (node (node (lf 1044936280432214152) (lf 8634103130781108699160) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 121510330671253) (lf 8633913996089433210934) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 1103472078591655956) (lf 62129856913457) (lf 62129856913457)) (node (lf 3506553) (lf 855758700957646856) (lf 3506553) (lf 3506553)))) (node (node (node (lf 5435957257) (lf 1035926877187244039) (lf 720657307058569236) (lf 5435957257)) (node (lf 135801968320663) (lf 1008892086894460956) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 8634058123372137234508) (lf 14832853197) (lf 14832853197)) (node (lf 2105581) (lf 1103509463061299236) (lf 2105581) (lf 2105581))) (node (node (lf 119307817394325) (lf 136354072559706) (lf 828753601639006240) (lf 119307817394325)) (node (lf 5033746499) (lf 8265105209906579554348) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 1026938371241181270) (lf 7181459491) (lf 7181459491)) (node (lf 3244321) (lf 138004280049768) (lf 3244321) (lf 3244321))) (node (node (lf 3422855203) (lf 9150395792063801491480) (lf 8191327243009885143088) (lf 3422855203)) (node (lf 120960239378628) (lf 8855355988668131672116) (lf 120960239378628) (lf 120960239378628)) (node (lf 16712081641) (lf 1130493675550572552) (lf 16712081641) (lf 16712081641)) (node (lf 3227993) (lf 7969660047360073564168) (lf 3227993) (lf 3227993))) (node (node (lf 3288703013) (lf 7822194192156302082076) (lf 3288703013) (lf 3288703013)) (node (lf 103367511432038939215052822) (lf 8265123229802647207990) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445818463007429755056) (lf 1130494776001740822) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 819738698689216519) (lf 738671705165299724) (lf 819738698689216519) (lf 819738698689216519))))) (node (node (node (node (lf 548871) (lf 100066027552796) (lf 87963749056524) (lf 548871)) (node (lf 1450033) (lf 8855247889082935050268) (lf 1450033) (lf 1450033)) (node (lf 48934106603545) (lf 7822338323837052616762) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859795) (lf 137999715434522) (lf 1859795) (lf 1859795))) (node (node (lf 117110136316053) (lf 119859250413626) (lf 101165136298006) (lf 117110136316053)) (node (lf 1515673) (lf 8633886968994110799916) (lf 1515673) (lf 1515673)) (node (lf 69825364418639) (lf 8265105231896812109908) (lf 69825364418639) (lf 69825364418639)) (node (lf 3252619) (lf 1130534359494672422) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426501156891) (lf 15436071014) (lf 999900283352629284) (lf 10404369013426501156891)) (node (lf 14027382981) (lf 8634103141776224976940) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616103) (lf 1035947769519194202) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 1130522266879852612) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120685952352403462) (lf 7896161310237346398232) (lf 999917876880851032) (lf 88859811120685952352403462)) (node (lf 12396716465226540220432) (lf 8412697181293080428596) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175177933) (lf 1103509461182251016) (lf 16175177933) (lf 16175177933)) (node (lf 3506533) (lf 999873890375385096) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 98967589650476) (lf 12348637196) (lf 319495)) (node (lf 92484965266054652776169490) (lf 837755301054070812) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709622509721) (lf 8486484160886587736122) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 1130493677161185312) (lf 7986798679) (lf 7986798679))) (node (node (lf 117659959230615) (lf 125358016593996) (lf 999881586957172758) (lf 117659959230615)) (node (lf 483357) (lf 7896044227642150830124) (lf 483357) (lf 483357)) (node (lf 1585320401457315920) (lf 8855446078252865290324) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 138001058758704) (lf 3195149) (lf 3195149))) (node (node (lf 120957017759892) (lf 8486204919017992585240) (lf 1071957877524906022) (lf 120957017759892)) (node (lf 15638143185) (lf 7822239241346715402292) (lf 15638143185) (lf 15638143185)) (node (lf 9076870068535266394310) (lf 1117015861346893920) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342661) (lf 134705744511050) (lf 3342661) (lf 3342661))) (node (node (lf 12416491657) (lf 963853891597418520) (lf 1071971067906097226) (lf 12416491657)) (node (lf 119861130461395) (lf 1026919679543509044) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826438324271) (lf 138000520839180) (lf 69826438324271) (lf 69826438324271)) (node (lf 3457393) (lf 891787497708011528) (lf 3457393) (lf 3457393)))) (node (node (node (lf 385041) (lf 94566456066055) (lf 828744804740546580) (lf 385041)) (node (lf 11437512784544503578662) (lf 8043744272225569259548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905995) (lf 8412670172889455689804) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302812360920) (lf 1130531060557086752) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330573015638421454856) (lf 123159664394326) (lf 127555697704986) (lf 10330573015638421454856)) (node (lf 12819243169) (lf 8855355984270085161004) (lf 12819243169) (lf 12819243169)) (node (lf 8302034753247350751392) (lf 8634058128869695373398) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277079) (lf 138001461477438) (lf 3277079) (lf 3277079))) (node (node (lf 87046200935750735069642768) (lf 9150359763266782461976) (lf 122052099522602) (lf 87046200935750735069642768)) (node (lf 1679437) (lf 8486340042399976734772) (lf 1679437) (lf 1679437)) (node (lf 15638257893) (lf 1080992561886003306) (lf 15638257893) (lf 15638257893)) (node (lf 3375445) (lf 1130534363923857512) (lf 3375445) (lf 3375445))) (node (node (lf 10994520702001000833058) (lf 8855473066865280729112) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9003002017000365523092) (lf 8412634131997808754742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662138928) (lf 138001058529300) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3416479) (lf 8560172030501967134728) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543675923) (lf 136351522422836) (lf 8191075026037589147668) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1026906485403975708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 8634085144969901506636) (lf 15101304989) (lf 15101304989)) (node (lf 1941725) (lf 1130500274633703462) (lf 1941725) (lf 1941725))) (node (node (lf 101715631349897) (lf 126458870415456) (lf 1044936279357980704) (lf 101715631349897)) (node (lf 55531042021381) (lf 9150548925446248644652) (lf 55531042021381) (lf 55531042021381)) (node (lf 128658297356515) (lf 8855491115348650704982) (lf 128658297356515) (lf 128658297356515)) (node (lf 3227943) (lf 1130511271360757822) (lf 3227943) (lf 3227943))) (node (node (lf 6644129827) (lf 7822257240352062128152) (lf 1044939579503476798) (lf 6644129827)) (node (lf 1062970472298815684) (lf 8043735278220454035508) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1925227) (lf 1103478674856214536) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 675614713715015688) (lf 3391835) (lf 3391835))) (node (node (lf 11812577444) (lf 8412490002516081475612) (lf 11812577444) (lf 11812577444)) (node (lf 122610110881943) (lf 8855419040162426601526) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 134702523662358) (lf 811091) (lf 811091)) (node (lf 112160387203096) (lf 101165002031116) (lf 112160387203096) (lf 112160387203096))))) (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 972867685371379724) (lf 9518817198302440767492)) (node (lf 1369155862660497452) (lf 8264961085922410414108) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 66526963769429) (lf 8486421110491804434490) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040053) (lf 16443179034) (lf 2040053) (lf 2040053))) (node (node (lf 116560313385109) (lf 126456320278586) (lf 7969732112650693017622) (lf 116560313385109)) (node (lf 4228341811) (lf 6863008545114027376684) (lf 4228341811) (lf 4228341811)) (node (lf 105785658223678075989245982) (lf 8855401042256591503444) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3449251) (lf 16845832234) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236557) (lf 15704506474) (lf 882796790993469478) (lf 18143888236557)) (node (lf 14564335815) (lf 8634112148975479734316) (lf 14564335815) (lf 14564335815)) (node (lf 56631493189671) (lf 1080983765792981082) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359031) (lf 1130534361507938372) (lf 3359031) (lf 3359031))) (node (node (lf 12416508069) (lf 8486457120597125791768) (lf 1071978769453793374) (lf 12416508069)) (node (lf 132506252353741) (lf 9150566944242804670516) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906480301) (lf 134700240912396) (lf 15906480301) (lf 15906480301)) (node (lf 3342697) (lf 7305649318299359805448) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9739988966106397196292) (lf 112161729380396) (lf 127555697704972) (lf 9739988966106397196292)) (node (lf 1482805) (lf 8486421093999130017820) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 1008908579568877626) (lf 15101272277) (lf 15101272277)) (node (lf 16712130775) (lf 1103478676466827296) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619768341) (lf 136353133035596) (lf 101165807435802) (lf 18143619768341)) (node (lf 1564735) (lf 8486340038001930223660) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 9150611997831264501844) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326221) (lf 1103490772168654896) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 702645113209454616) (lf 972874282441244714) (lf 6375612447)) (node (lf 1044953874766020804) (lf 8412535051706494795828) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9076870068535266164902) (lf 8855491123045232099428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 1130522267685158992) (lf 3260743) (lf 3260743))) (node (node (lf 15637881009) (lf 8855419023669752184856) (lf 1071984262045827146) (lf 15637881009)) (node (lf 48933972254741) (lf 9150639001836842729524) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436268774) (lf 138001460477964) (lf 131957436268774) (lf 131957436268774)) (node (lf 3424627) (lf 1071931485487185928) (lf 3424627) (lf 3424627)))) (node (node (node (lf 647215) (lf 102266661453876) (lf 81366679240724) (lf 647215)) (node (lf 101717107957911) (lf 963856090620674076) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 9445854496202495295672) (lf 134701180600356) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119307280507029) (lf 136353804124246) (lf 1044942872669356058) (lf 119307280507029)) (node (lf 17248428193) (lf 8043735273822407524396) (lf 17248428193) (lf 17248428193)) (node (lf 9445746396616225063072) (lf 8412724221582542372950) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3424537) (lf 16443179082) (lf 3424537) (lf 3424537))) (node (node (lf 10625756950164750401552) (lf 7822230218754297856024) (lf 891813893100847152) (lf 10625756950164750401552)) (node (lf 44535388872717) (lf 837768495193604148) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 137997836189704) (lf 16712016103) (lf 16712016103)) (node (lf 3490133) (lf 747672307484426248) (lf 3490133) (lf 3490133))) (node (node (lf 10994736881380318601250) (lf 1053925884144992280) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 52232775720983) (lf 8412670160794827784246) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507191877809) (lf 1103496267847827476) (lf 132507191877809) (lf 132507191877809)) (node (lf 3441023) (lf 8781541966586139164680) (lf 3441023) (lf 3441023)))) (node (node (node (lf 3422773267) (lf 112162400469046) (lf 101165002211348) (lf 3422773267)) (node (lf 12416639157) (lf 8855491083462813499420) (lf 12416639157) (lf 12416639157)) (node (lf 8265136760400524181660) (lf 8486529206778466173004) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1720444884563640382) (lf 1130507971215212582) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7969714099905612644488) (lf 15033417824) (lf 8560226086891635212320) (lf 7969714099905612644488)) (node (lf 15369609413) (lf 8486484153190006341676) (lf 15369609413) (lf 15369609413)) (node (lf 1603338648727339044) (lf 8412724223781565628506) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162411) (lf 1130517868430622782) (lf 3162411) (lf 3162411))) (node (node (lf 55528894341157) (lf 8412553050711841521688) (lf 999906881764573252) (lf 55528894341157)) (node (lf 7449747535) (lf 8634031088580233429044) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545429098570) (lf 1130507969201946632) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3277151) (lf 7305586267904576503816) (lf 3277151) (lf 3277151))) (node (node (lf 129754184655012) (lf 9150359765465805717532) (lf 129754184655012) (lf 129754184655012)) (node (lf 122609976631447) (lf 8855446061760190873654) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023669) (lf 1103489670912180246) (lf 2023669) (lf 2023669)) (node (lf 123155503644696) (lf 81368826675212) (lf 123155503644696) (lf 123155503644696))))) (node (node (node (node (lf 4630585349) (lf 125354795368476) (lf 118753161723916) (lf 4630585349)) (node (lf 1450157) (lf 7822257242551085383708) (lf 1450157) (lf 1450157)) (node (lf 12691900407449987498068) (lf 8634031091878768312378) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2023543) (lf 138001997414426) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 136351925076026) (lf 7969786155846221561878) (lf 30238650343447)) (node (lf 34638576115755) (lf 8043600165833586163756) (lf 34638576115755) (lf 34638576115755)) (node (lf 15034212570) (lf 8412697198885266473044) (lf 15034212570) (lf 15034212570)) (node (lf 3383707) (lf 16844931114) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 6346382606463792283672) (lf 855785095410728998) (lf 18143888187405)) (node (lf 14564253833) (lf 8855491092258906521644) (lf 14564253833) (lf 14564253833)) (node (lf 108203214782563847118798886) (lf 9150612004428334268512) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162431) (lf 1130525565549002822) (lf 3162431) (lf 3162431))) (node (node (lf 11879637129) (lf 954846692342661144) (lf 936856480001900612) (lf 11879637129)) (node (lf 5839167571) (lf 8634085131775761973300) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574827) (lf 137999446966284) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457387) (lf 828753600028393480) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1253513) (lf 119858310889516) (lf 114354578604044) (lf 1253513)) (node (lf 99517816152213) (lf 7896161312436369653788) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368537) (lf 8855473085556978401338) (lf 14564368537) (lf 14564368537)) (node (lf 16577650871) (lf 1130512368859136032) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346057) (lf 123159530176596) (lf 999887084514967578) (lf 48929945346057)) (node (lf 69823216672815) (lf 837764097147093036) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179297) (lf 9150621005030519259220) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260687) (lf 1130517867491098672) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 7527046284777389129752) (lf 12348637226) (lf 4228112407)) (node (lf 1044953874766020744) (lf 9150404814656219037748) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 66527500755045) (lf 1080989263351119972) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 1130534362313244752) (lf 3195211) (lf 3195211))) (node (node (lf 1044936280432230564) (lf 8634085116382599184408) (lf 8781650096957661364312) (lf 1044936280432230564)) (node (lf 1531272257522401300) (lf 1116991672091082804) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16108085478) (lf 138002668584972) (lf 16108085478) (lf 16108085478)) (node (lf 3408249) (lf 101164197167112) (lf 3408249) (lf 3408249)))) (node (node (node (lf 3288473613) (lf 117659824472116) (lf 972858889278275604) (lf 3288473613)) (node (lf 105015642841255) (lf 981870489130188828) (lf 105015642841255) (lf 105015642841255)) (node (lf 137453719216338) (lf 8634040108973627719756) (lf 137453719216338) (lf 137453719216338)) (node (lf 2105595) (lf 1130507971080994852) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462601) (lf 126458467762266) (lf 1044953867785797658) (lf 101715094462601)) (node (lf 140750240481440) (lf 8855392013067104190508) (lf 140750240481440) (lf 140750240481440)) (node (lf 6778806339) (lf 1008923972731666518) (lf 6778806339) (lf 6778806339)) (node (lf 3277083) (lf 134704671424600) (lf 3277083) (lf 3277083))) (node (node (lf 15100813465) (lf 8412526029114077249560) (lf 1044936280431722544) (lf 15100813465)) (node (lf 1495239061920055308) (lf 8265060178308352278580) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175145189) (lf 137997836304392) (lf 16175145189) (lf 16175145189)) (node (lf 3424599) (lf 1044909887320064008) (lf 3424599) (lf 3424599))) (node (node (lf 26941055131661) (lf 6641602571436743295004) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426780905495) (lf 8412679167994082541622) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014896) (lf 1103512760522489876) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 85772107743256) (lf 8781650052977196253192) (lf 85772107743256) (lf 85772107743256)))) (node (node (node (lf 29139004497941) (lf 123157516910646) (lf 855785094202769428) (lf 29139004497941)) (node (lf 16711622839) (lf 6862999537914772619308) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034719) (lf 1026932873683042380) (lf 53332690034719) (lf 53332690034719)) (node (lf 17249018081) (lf 137999849963558) (lf 17249018081) (lf 17249018081))) (node (node (lf 7969822190145161560200) (lf 131956697071716) (lf 101166075953188) (lf 7969822190145161560200)) (node (lf 1630279) (lf 981879285223211052) (lf 1630279) (lf 1630279)) (node (lf 130307497435301) (lf 9150593986731289870426) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309867) (lf 1130525565012131902) (lf 3309867) (lf 3309867))) (node (node (lf 15369347237) (lf 7896125281440327368728) (lf 1044943977549987910) (lf 15369347237)) (node (lf 6375989319) (lf 8043744285419708792884) (lf 6375989319) (lf 6375989319)) (node (lf 137454927315179) (lf 134699301814280) (lf 137454927315179) (lf 137454927315179)) (node (lf 3408225) (lf 8191029983444245594120) (lf 3408225) (lf 3408225))) (node (node (lf 7449485359) (lf 7527082315773431414812) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 8855464076158700388406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007219) (lf 1130517865746268182) (lf 2007219) (lf 2007219)) (node (lf 128653061865496) (lf 1044916484389896204) (lf 128653061865496) (lf 128653061865496)))))) (node (node (node (node (node (lf 155653) (lf 774704900767711239) (lf 12348243980) (lf 155653)) (node (lf 7449468967) (lf 8412526031313100505116) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 1053942376819408950) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 1103512760656707606) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 112162668904506) (lf 1044936278552674324) (lf 83418980732527781374738436)) (node (lf 16711622837) (lf 8264952087519248678956) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 9150666036628746534988) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162371) (lf 1103509463195516966) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707987) (lf 128658296356966) (lf 7969786163542802956324) (lf 50031738707987)) (node (lf 98531217821735768159698950) (lf 9150593961442522431532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074085041038983332) (lf 1026940570264436826) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260721) (lf 138001863229508) (lf 3260721) (lf 3260721))) (node (node (lf 10846928735012479320070) (lf 8633995044390051610648) (lf 127555697705034) (lf 10846928735012479320070)) (node (lf 53331750395921) (lf 9150548929844295155764) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726093) (lf 1130522262853320712) (lf 15906726093) (lf 15906726093)) (node (lf 3391845) (lf 101164196773896) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 85770362912775) (lf 1044931877552914444) (lf 4630814725)) (node (lf 3691421747) (lf 8633913981795782049820) (lf 3691421747) (lf 3691421747)) (node (lf 119311441764505) (lf 963872583295090746) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523800679) (lf 138004279394330) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782161559) (lf 1008918473160097799) (lf 1071957876451164182) (lf 118209782161559)) (node (lf 16778748082) (lf 819749698637578284) (lf 16778748082) (lf 16778748082)) (node (lf 53332690018337) (lf 8412724220483030745172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293449) (lf 138004279394346) (lf 3293449) (lf 3293449))) (node (node (lf 120957017759892) (lf 8043483061248158040088) (lf 972878685722574886) (lf 120957017759892)) (node (lf 15638143173) (lf 1116987274044571692) (lf 15638143173) (lf 15638143173)) (node (lf 131407143526567) (lf 8855491120846208843872) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178821) (lf 138002668585034) (lf 3178821) (lf 3178821))) (node (node (lf 12416589989) (lf 8634040080386325397528) (lf 1071965570347909190) (lf 12416589989)) (node (lf 14430150867) (lf 8634103146174271488052) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 16442015756) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375473) (lf 8781397851398063046664) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9887797121270329483268) (lf 128654404042796) (lf 1044957166320730124) (lf 9887797121270329483268)) (node (lf 1499191) (lf 8855392004271011168284) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 7896161338824648720460) (lf 16711884953) (lf 16711884953)) (node (lf 206716307046488) (lf 1103503965234642976) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10330320810210796666888) (lf 136353669906516) (lf 114361557975066) (lf 10330320810210796666888)) (node (lf 12819316918) (lf 8412634126500250615852) (lf 12819316918) (lf 12819316918)) (node (lf 123709622460577) (lf 1080980467258097748) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 1130531061630828592) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777241) (lf 8412490000317058220056) (lf 108856617779242) (lf 53328528777241)) (node (lf 12175256455500821782594) (lf 8043618184630142189620) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132506789404901) (lf 1080990362862747750) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211601) (lf 1130531064717836382) (lf 3211601) (lf 3211601))) (node (node (lf 58827831877675) (lf 8855464059666025971736) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834406084) (lf 837769594705231926) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856716849) (lf 1103473178103300116) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539321) (lf 8781505937789120135176) (lf 3539321) (lf 3539321)))) (node (node (node (lf 3288604689) (lf 126455917625396) (lf 7305631310497920057364) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 8486529180390187106332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 8855419052257054507084) (lf 14832853149) (lf 14832853149)) (node (lf 2105565) (lf 1103512761596231716) (lf 2105565) (lf 2105565))) (node (node (lf 101715094446217) (lf 14630764634) (lf 87965896622112) (lf 101715094446217)) (node (lf 1613893) (lf 8412679162496524402732) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 8855473100950141190230) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 134706147819630) (lf 3277089) (lf 3277089))) (node (node (lf 6644080675) (lf 810731504266543128) (lf 8781695110963702595632) (lf 6644080675)) (node (lf 129756332400836) (lf 9150503893848021368884) (lf 129756332400836) (lf 129756332400836)) (node (lf 16712081641) (lf 1103473177297993736) (lf 16712081641) (lf 16712081641)) (node (lf 3277145) (lf 675614712641273864) (lf 3277145) (lf 3277145))) (node (node (lf 26941055082509) (lf 7895981168451274506268) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748167) (lf 8412697182392592056374) (lf 119311441748167) (lf 119311441748167)) (node (lf 974947) (lf 137998775959574) (lf 974947) (lf 974947)) (node (lf 100065759117336) (lf 747678904554258444) (lf 100065759117336) (lf 100065759117336))))) (node (node (node (node (lf 286739) (lf 102265050841116) (lf 87965896540172) (lf 286739)) (node (lf 62125695688749) (lf 9150395794262824747036) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769431) (lf 8043699252721969889338) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 137999849668634) (lf 1859763) (lf 1859763))) (node (node (lf 117110136348821) (lf 123157785346106) (lf 972859988789903382) (lf 117110136348821)) (node (lf 2039993) (lf 8855247897879028072492) (lf 2039993) (lf 2039993)) (node (lf 69825364418591) (lf 8412679184486756958292) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260675) (lf 134701985955882) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426501148690) (lf 1080992560946429959) (lf 1044936279626416164) (lf 10404369013426501148690)) (node (lf 14564253893) (lf 8855464070661142249516) (lf 14564253893) (lf 14564253893)) (node (lf 57731273252903) (lf 8855491117547673960538) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 1103503967650562116) (lf 3391797) (lf 3391797))) (node (node (lf 15503646887) (lf 8043735262827291246616) (lf 1044953873154637912) (lf 15503646887)) (node (lf 12396716473473078771728) (lf 8486484157588052852788) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177901) (lf 1130531058946473992) (lf 16175177901) (lf 16175177901)) (node (lf 3359079) (lf 828750301493461000) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 100067101294636) (lf 114361557975052) (lf 581639)) (node (lf 12282405043) (lf 7822338307344378200092) (lf 12282405043) (lf 12282405043)) (node (lf 16711885015) (lf 8634058113476532584506) (lf 16711885015) (lf 16711885015)) (node (lf 7986798647) (lf 1103473178908606496) (lf 7986798647) (lf 7986798647))) (node (node (lf 117659959230615) (lf 126457528238156) (lf 8191327228716233981974) (lf 117659959230615)) (node (lf 434221) (lf 8043618180232095678508) (lf 434221) (lf 434221)) (node (lf 1585320401457315872) (lf 9150593983432754987092) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244301) (lf 1103486374122078256) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 8633778871607937433624) (lf 891803990651093030) (lf 2214846491)) (node (lf 14564335753) (lf 7896026217641687826484) (lf 14564335753) (lf 14564335753)) (node (lf 9076870068535266394278) (lf 8634112179761805312100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 138004279394378) (lf 3162439) (lf 3162439))) (node (node (lf 15637880997) (lf 8265123213309972791320) (lf 999917870841004106) (lf 15637880997)) (node (lf 1744981) (lf 8855473082258443518004) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 16443179020) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3482023) (lf 74771757088776) (lf 3482023) (lf 3482023)))) (node (node (node (lf 647185) (lf 11543756844) (lf 675621312932266004) (lf 647185)) (node (lf 11437512784544503578646) (lf 8265105201110486532124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 8486457149184428113996) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812360888) (lf 1130534359092019232) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954929301) (lf 125358687682646) (lf 972881979022753818) (lf 88520954929301)) (node (lf 17248542897) (lf 9150503889449974857772) (lf 17248542897) (lf 17248542897)) (node (lf 9445746397716005191840) (lf 8855419057754612645974) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293463) (lf 134703329247300) (lf 3293463) (lf 3293463))) (node (node (lf 10625756950164884652056) (lf 774702707247513624) (lf 999917870841004074) (lf 10625756950164884652056)) (node (lf 44535388921925) (lf 8633913994989921583156) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 1117021358905032810) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391829) (lf 666607512983797768) (lf 3391829) (lf 3391829))) (node (node (lf 10994736874783114616866) (lf 9150620972045170425880) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9003002018649834291348) (lf 9150503894947532996662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792259289136) (lf 1103486372243030036) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 3359103) (lf 891787497976676360) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1812111379) (lf 98964502642695) (lf 8781370836397368541204) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 8634112140179386712092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 8855446073854818779212) (lf 14832804045) (lf 14832804045)) (node (lf 1153058959936815324) (lf 134702523793446) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 119307817394313) (lf 128657893703776) (lf 1071957877122252832) (lf 119307817394313)) (node (lf 11953868503918561476612) (lf 963864886713696300) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876069) (lf 9150666042126304673878) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 1103490773108179006) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 7896044216647034552344) (lf 1071961177267748926) (lf 1351717)) (node (lf 5436465227) (lf 8265096207105371308084) (lf 5436465227) (lf 5436465227)) (node (lf 61030076801099) (lf 1130500272620437512) (lf 61030076801099) (lf 61030076801099)) (node (lf 3440987) (lf 6493929528659879837704) (lf 3440987) (lf 3440987))) (node (node (lf 129754184655012) (lf 8486276978811053899804) (lf 129754184655012) (lf 129754184655012)) (node (lf 119311441649815) (lf 981884782781349942) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 138001058545686) (lf 811059) (lf 811059)) (node (lf 116558433779736) (lf 855765297221763084) (lf 116558433779736) (lf 116558433779736))))) (node (node (node (node (lf 872488965) (lf 119857237147676) (lf 1044925280483049484) (lf 872488965)) (node (lf 11216124826914795126800) (lf 8486322014807327686684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332377) (lf 8633995063081749282874) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007269) (lf 16845832218) (lf 2007269) (lf 2007269))) (node (node (lf 116560313417877) (lf 1053944574500093959) (lf 828753600967917590) (lf 116560313417877)) (node (lf 4228341803) (lf 7527091331768779194412) (lf 4228341803) (lf 4228341803)) (node (lf 123710025195735) (lf 9150548947436481200212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3482023) (lf 138001460477994) (lf 3482023) (lf 3482023))) (node (node (lf 2214830107) (lf 136355548954736) (lf 91264431505446) (lf 2214830107)) (node (lf 15638077639) (lf 8855473077860397006892) (lf 15638077639) (lf 15638077639)) (node (lf 65428391780391) (lf 1117012562812010586) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408183) (lf 138001997447238) (lf 3408183) (lf 3408183))) (node (node (lf 11208532105) (lf 8634031073187070640152) (lf 1071984267011932264) (lf 11208532105)) (node (lf 16175079633) (lf 981883683269722164) (lf 16175079633) (lf 16175079633)) (node (lf 8855504637150434525356) (lf 137998775795724) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359083) (lf 7969732104954111623176) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1188959098322862084) (lf 116559775957036) (lf 972881979022753804) (lf 1188959098322862084)) (node (lf 3557187621) (lf 8633995046589074866204) (lf 3557187621) (lf 3557187621)) (node (lf 136904298930389) (lf 8634103149472806371386) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130743) (lf 1130500274231050272) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 13691240524) (lf 855771894291628058) (lf 13745439023113)) (node (lf 69823216705591) (lf 8633913990591875072044) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212113) (lf 1026937271729553492) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162383) (lf 1130512369932877872) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 6641602569237720039448) (lf 1044931877552914474) (lf 2080595991)) (node (lf 972891882010476680) (lf 8486322028001467220020) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9076870067985174806694) (lf 9150639028225121796196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 1103503968455868496) (lf 3293511) (lf 3293511))) (node (node (lf 15637815433) (lf 981868290106933272) (lf 8560262142076933308496) (lf 15637815433)) (node (lf 1531272257522516036) (lf 1053941277307781172) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 131957436268774) (lf 138001997414412) (lf 131957436268774) (lf 131957436268774)) (node (lf 3506547) (lf 828759097586614280) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9961593105864873607174) (lf 918833285130780679) (lf 101165002080276) (lf 9961593105864873607174)) (node (lf 105015777091751) (lf 8265123215508996046876) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 954875279644983372) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2056427) (lf 137999715483684) (lf 2056427) (lf 2056427))) (node (node (lf 88520954929289) (lf 14362329174) (lf 114354578604058) (lf 88520954929289)) (node (lf 104465954111648) (lf 8265096202707324796972) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859683) (lf 8634085150467459645526) (lf 1859683) (lf 1859683)) (node (lf 3522841) (lf 16845832266) (lf 3522841) (lf 3522841))) (node (node (lf 10805813401) (lf 7896017195049270280216) (lf 936849889374634032) (lf 10805813401)) (node (lf 1495239061920104516) (lf 7822338320538517733428) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1908967) (lf 1103463281693196296) (lf 1908967) (lf 1908967)) (node (lf 3539285) (lf 74771756843016) (lf 3539285) (lf 3539285))) (node (node (lf 1417261) (lf 9150666008041444212760) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 8855392018564662329398) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057660081) (lf 1103500665894404116) (lf 132507057660081) (lf 132507057660081)) (node (lf 3473791) (lf 999873890375778312) (lf 3473791) (lf 3473791)))) (node (node (node (lf 5570256915) (lf 954863182198259719) (lf 81368826855444) (lf 5570256915)) (node (lf 101717107974297) (lf 1053928083168247836) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 8634103159368411021388) (lf 1826911) (lf 1826911)) (node (lf 1720444884563509310) (lf 1103489671985922086) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7969822190145161576596) (lf 126459138850916) (lf 8560262115688654241824) (lf 7969822190145161576596)) (node (lf 15369674949) (lf 8634058105779951190060) (lf 15369674949) (lf 15369674949)) (node (lf 1603336999258325028) (lf 8486511200076538052698) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195179) (lf 1103500668712976446) (lf 3195179) (lf 3195179))) (node (node (lf 55528357404677) (lf 8633913979596758794264) (lf 1044942878038360132) (lf 55528357404677)) (node (lf 5302214727) (lf 8855392017465150701620) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545429098538) (lf 1103489669972656136) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3318163) (lf 675614715862499336) (lf 3318163) (lf 3318163))) (node (node (lf 3288719403) (lf 774704906270769180) (lf 3288719403) (lf 3288719403)) (node (lf 118211661586583) (lf 9150593966940080570422) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 1130512368188047382) (lf 2056437) (lf 2056437)) (node (lf 1026904284635267079) (lf 936830091722391564) (lf 1026904284635267079) (lf 1026904284635267079))))) (node (node (node (node (lf 1409392645) (lf 126454307012636) (lf 122052099260428) (lf 1409392645)) (node (lf 16174686381) (lf 7896044218846057807900) (lf 16174686381) (lf 16174686381)) (node (lf 12691792317210438565912) (lf 8855392020763685584954) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8523817079) (lf 16844931098) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 102263037575175) (lf 101165136691222) (lf 47832447000599)) (node (lf 34638576050203) (lf 8264961094718503436332) (lf 34638576050203) (lf 34638576050203)) (node (lf 15034212566) (lf 8486484175180238897236) (lf 15034212566) (lf 15034212566)) (node (lf 3178761) (lf 138002668585002) (lf 3178761) (lf 3178761))) (node (node (lf 2214830093) (lf 6641530511643681980440) (lf 882806693175001126) (lf 2214830093)) (node (lf 15637995657) (lf 9150638997438796218412) (lf 15637995657) (lf 15637995657)) (node (lf 108203214755541699262988326) (lf 1026943868799320160) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277119) (lf 1103509465343000646) (lf 3277119) (lf 3277119))) (node (node (lf 15637815463) (lf 8043744270026546003992) (lf 999906875724611652) (lf 15637815463)) (node (lf 6107603027) (lf 8855446060660679245876) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929871) (lf 134701180551180) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506539) (lf 7010510420318724866056) (lf 3506539) (lf 3506539)))) (node (node (node (lf 42334217707533) (lf 123156845821996) (lf 118753161986060) (lf 42334217707533)) (node (lf 101716973625493) (lf 8265096193911231774748) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762026649) (lf 1035930177333149754) (lf 136903762026649) (lf 136903762026649)) (node (lf 2039929) (lf 137999447310368) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 125358553464916) (lf 101166210138138) (lf 18143619751945)) (node (lf 69823216672799) (lf 7822338316140471222316) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345490641) (lf 1035944470984310868) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293455) (lf 1103500667773452336) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 7822194189957278826520) (lf 118759604551722) (lf 6375596055)) (node (lf 1044953874766004360) (lf 819754096684089396) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 66528037642343) (lf 1117018060370149476) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244363) (lf 1103503968992739416) (lf 3244363) (lf 3244363))) (node (node (lf 1044931881714614408) (lf 8855446045267516456984) (lf 8781695132953935151192) (lf 1044931881714614408)) (node (lf 119311307530389) (lf 8043618185729653817398) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040935654) (lf 138003608223756) (lf 16040935654) (lf 16040935654)) (node (lf 3424633) (lf 972878683709308936) (lf 3424633) (lf 3424633)))) (node (node (node (lf 5435957261) (lf 119858847760436) (lf 999880487445151764) (lf 5435957261)) (node (lf 105015642841239) (lf 8412724189696705167388) (lf 105015642841239) (lf 105015642841239)) (node (lf 137453853434066) (lf 8855401037858544992332) (lf 137453853434066) (lf 137453853434066)) (node (lf 2056429) (lf 137999715745828) (lf 2056429) (lf 2056429))) (node (node (lf 119309428007063) (lf 1053962166686400519) (lf 1071975465952673818) (lf 119309428007063)) (node (lf 140749837828256) (lf 9150539918246993887276) (lf 140749837828256) (lf 140749837828256)) (node (lf 6778806307) (lf 8486529212276024311894) (lf 6778806307) (lf 6778806307)) (node (lf 3293467) (lf 134705074077790) (lf 3293467) (lf 3293467))) (node (node (lf 123156108116120) (lf 8486313005409049673752) (lf 1071957878195994672) (lf 123156108116120)) (node (lf 121510062301381) (lf 8412634130898297126964) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016101) (lf 1103469878763061256) (lf 16712016101) (lf 16712016101)) (node (lf 3490135) (lf 5534689829625983565832) (lf 3490135) (lf 3490135))) (node (node (lf 3020251173) (lf 6715389547731715719196) (lf 3020251173) (lf 3020251173)) (node (lf 103367511432038939215151174) (lf 8634040096878999814198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8892402629997261095088) (lf 137998775828502) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 774702701744422919) (lf 675621309442588684) (lf 774702701744422919) (lf 774702701744422919)))) (node (node (node (lf 46731190542357) (lf 126456051843126) (lf 101165002473492) (lf 46731190542357)) (node (lf 12416639129) (lf 7527082324569524437036) (lf 12416639129) (lf 12416639129)) (node (lf 53332690001999) (lf 8855473095452583051340) (lf 53332690001999) (lf 53332690001999)) (node (lf 2105593) (lf 1103496269055787046) (lf 2105593) (lf 2105593))) (node (node (lf 32437673631771) (lf 136354743648356) (lf 972867685371428900) (lf 32437673631771)) (node (lf 56630687883331) (lf 8412724198492798189612) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074085041039229124) (lf 1008926171754922074) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 1103509464806129726) (lf 3408175) (lf 3408175))) (node (node (lf 15369412773) (lf 8043699234030272217112) (lf 1071965575314260038) (lf 15369412773)) (node (lf 7449731143) (lf 8265105214304626065460) (lf 7449731143) (lf 7449731143)) (node (lf 137454793089250) (lf 137997836697608) (lf 137454793089250) (lf 137454793089250)) (node (lf 3440993) (lf 8559964864919107715080) (lf 3440993) (lf 3440993))) (node (node (lf 3154468903) (lf 7822230220953321111580) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 1026920779055136822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 1130522263792844822) (lf 2056439) (lf 2056439)) (node (lf 131951596797976) (lf 1071938082556772364) (lf 131951596797976) (lf 131951596797976)))))) (node (node (node (node (node (lf 286725) (lf 94568469331996) (lf 4966268940) (lf 286725)) (node (lf 7449600047) (lf 8486313007608072929308) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 9150666024534118629430) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 1130534358420930582) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 116560715481146) (lf 999880487445544980) (lf 99516339658901)) (node (lf 12416622745) (lf 8412526040109193527340) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 1117004866230616140) (lf 69825364451415) (lf 69825364451415)) (node (lf 3187075) (lf 1130531060959739942) (lf 3187075) (lf 3187075))) (node (node (lf 10404224882845128286226) (lf 131956831289446) (lf 8560081973902582349860) (lf 10404224882845128286226)) (node (lf 15503909063) (lf 1008900882987483180) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 8634112174264247173210) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 1130517868833275972) (lf 3309873) (lf 3309873))) (node (node (lf 10847144907794593103878) (lf 9150503878454858579992) (lf 972891881070067792) (lf 10847144907794593103878)) (node (lf 62128917192721) (lf 963869284760207412) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726061) (lf 1103503963624030216) (lf 15906726061) (lf 15906726061)) (node (lf 3424613) (lf 891787497707880456) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 10470015004) (lf 107764488110092) (lf 73735)) (node (lf 3557187619) (lf 8855274910680699322396) (lf 3557187619) (lf 3557187619)) (node (lf 15101272279) (lf 8265123232001670463546) (lf 15101272279) (lf 15101272279)) (node (lf 8523800663) (lf 138004682096666) (lf 8523800663) (lf 8523800663))) (node (node (lf 12215058583) (lf 123158993305676) (lf 7969849206241004863510) (lf 12215058583)) (node (lf 483381) (lf 7527109346167288709164) (lf 483381) (lf 483381)) (node (lf 53332689952801) (lf 8486511196778003169364) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 138004682096682) (lf 3326217) (lf 3326217))) (node (node (lf 14765260957) (lf 8264843990133075312664) (lf 999900283486847014) (lf 14765260957)) (node (lf 14564237449) (lf 6863008549512073887796) (lf 14564237449) (lf 14564237449)) (node (lf 135805726941383) (lf 9150666047623862812768) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195205) (lf 138003205521482) (lf 3195205) (lf 3195205))) (node (node (lf 11879620745) (lf 8855401009271242670104) (lf 972891874627551306) (lf 11879620745)) (node (lf 14698586323) (lf 8855464075059188760628) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324327) (lf 16844668940) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408241) (lf 101164196904968) (lf 3408241) (lf 3408241)))) (node (node (node (lf 139271) (lf 131952938975276) (lf 675621309711040532) (lf 139271)) (node (lf 34638307581975) (lf 9150539909450900865052) (lf 34638307581975) (lf 34638307581975)) (node (lf 9150593986187843240088) (lf 8043735291414593568844) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 136905775325369) (lf 1130525562998865952) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573015638421454868) (lf 116556688949255) (lf 118759604551706) (lf 10330573015638421454868)) (node (lf 12819308721) (lf 8486421102795223040044) (lf 12819308721) (lf 12819308721)) (node (lf 141302345375905) (lf 1117009264277127252) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211543) (lf 1103512762401538096) (lf 3211543) (lf 3211543))) (node (node (lf 53328528744465) (lf 8633850929201975492632) (lf 1071965570347876394) (lf 53328528744465)) (node (lf 12175328513094859710530) (lf 8264979113515059462196) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136904835916005) (lf 1117019159881777254) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 1130534363252768862) (lf 3244369) (lf 3244369))) (node (node (lf 32438747488291) (lf 1026904286380720152) (lf 32438747488291) (lf 32438747488291)) (node (lf 9003002018649834406036) (lf 8043699250522946633782) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 1103478675661520916) (lf 62129454063665) (lf 62129454063665)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5436088337) (lf 128654940913716) (lf 720657309206052884) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 8634103132980131954716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 981896877409255500) (lf 15101305045) (lf 15101305045)) (node (lf 2007277) (lf 137999849701414) (lf 2007277) (lf 2007277))) (node (node (lf 119307280490633) (lf 1026943867054456839) (lf 828759099197227040) (lf 119307280490633)) (node (lf 55531042086981) (lf 8634040091381441675308) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 9150621006130030886998) (lf 15772459235) (lf 15772459235)) (node (lf 3162407) (lf 138004682702958) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 8043600154838469885976) (lf 972881985465417790) (lf 2886000675)) (node (lf 129757137731789) (lf 918833288486420532) (lf 129757137731789) (lf 129757137731789)) (node (lf 1974505) (lf 1130494775062216712) (lf 1974505) (lf 1974505)) (node (lf 3342681) (lf 6051207670890045292552) (lf 3342681) (lf 3342681))) (node (node (lf 3288702989) (lf 8043555121041219354652) (lf 3288702989) (lf 3288702989)) (node (lf 119311441748119) (lf 8486484158687564480566) (lf 119311441748119) (lf 119311441748119)) (node (lf 974931) (lf 1103478675795738646) (lf 974931) (lf 974931)) (node (lf 102264782405656) (lf 81366679191564) (lf 102264782405656) (lf 102264782405656))))) (node (node (node (node (lf 548883) (lf 112160655638556) (lf 999887084514967564) (lf 548883)) (node (lf 62125695672337) (lf 810733703289798684) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348761) (lf 8265060181606887161914) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 16844668954) (lf 1728691) (lf 1728691))) (node (node (lf 98966516727957) (lf 1026922976333217799) (lf 1044917583901573142) (lf 98966516727957)) (node (lf 16711622809) (lf 9150395803058917769260) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 8486466160781729382484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 138000520839210) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 131957099724906) (lf 8560262117887677497380) (lf 1286173)) (node (lf 15637995717) (lf 9150611975841031946284) (lf 15637995717) (lf 15637995717)) (node (lf 61029808365639) (lf 9150639022727563657306) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506485) (lf 1103509465208782916) (lf 3506485) (lf 3506485))) (node (node (lf 15436529831) (lf 8265096191712208519192) (lf 1071975470918910040) (lf 15436529831)) (node (lf 15101206733) (lf 8634058110177997701172) (lf 15101206733) (lf 15101206733)) (node (lf 15906676941) (lf 1103512759717183496) (lf 15906676941) (lf 15906676941)) (node (lf 3408231) (lf 7969714090555602108424) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122313) (lf 837764092583575559) (lf 118759604551692) (lf 1122313)) (node (lf 12550840499) (lf 8265060165114212745244) (lf 12550840499) (lf 12550840499)) (node (lf 14564384921) (lf 8855419042361449857082) (lf 14564384921) (lf 14564384921)) (node (lf 7986667575) (lf 1130494776672829472) (lf 7986667575) (lf 7986667575))) (node (node (lf 14362787991) (lf 128656551526476) (lf 8560289131788860375062) (lf 14362787991)) (node (lf 434205) (lf 8264979109117012951084) (lf 434205) (lf 434205)) (node (lf 1585320401457250336) (lf 1008922873220038740) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260685) (lf 1130507971886301232) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 8855139800492854706200) (lf 936839987327483942) (lf 2214846487)) (node (lf 15638077577) (lf 8043600170231632674868) (lf 15638077577) (lf 15638077577)) (node (lf 8781695141208057757862) (lf 8855473108646722584676) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 138004682096714) (lf 3211591) (lf 3211591))) (node (node (lf 15637717129) (lf 8412697165899917639704) (lf 1044957166320730186) (lf 15637717129)) (node (lf 48933972369429) (lf 1035926878798266420) (lf 48933972369429) (lf 48933972369429)) (node (lf 110621361574202983892762670) (lf 16845832204) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3359091) (lf 972852292208640008) (lf 3359091) (lf 3359091)))) (node (node (node (lf 385055) (lf 819754091852234759) (lf 7969669061156398088212) (lf 385055)) (node (lf 11437512780695877238806) (lf 8412679153700431380508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 8634031101774372962380) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812229816) (lf 1103473179177041956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84122774184073) (lf 126458199326806) (lf 999903577189629978) (lf 84122774184073)) (node (lf 17248542881) (lf 918828890439909420) (lf 17248542881) (lf 17248542881)) (node (lf 9445746397716005126304) (lf 9150566962934502342742) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326231) (lf 134703463465030) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164884652048) (lf 6862999526919656341528) (lf 1044953867785797674) (lf 10625756950164884652048)) (node (lf 44535388921869) (lf 8855274923874838855732) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145191) (lf 1117024657439916144) (lf 16175145191) (lf 16175145191)) (node (lf 3424597) (lf 675614712372756488) (lf 3424597) (lf 3424597))) (node (node (lf 10994736881380318609451) (lf 1035911485635477528) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1761367) (lf 8043735279319965663286) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 1103489670777962516) (lf 132507192074449) (lf 132507192074449)) (node (lf 3383707) (lf 8191246156226359771144) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812127763) (lf 12080627764) (lf 828752501322055700) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 8855473069064303984668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 9150593979034708475980) (lf 14832803997) (lf 14832803997)) (node (lf 69826438225983) (lf 138001058676774) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119309428072601) (lf 131956428636256) (lf 7969849211738563002400) (lf 119309428072601)) (node (lf 11953940561512599404548) (lf 8265123224305089069100) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731139018789) (lf 1080981566769725526) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 1130512370872401982) (lf 3309863) (lf 3309863))) (node (node (lf 55528357404707) (lf 8043618169236979400728) (lf 107764488159300) (lf 55528357404707)) (node (lf 5436465223) (lf 8412670159695316156468) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 134702523547656) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 828744803935240200) (lf 3473755) (lf 3473755))) (node (node (lf 15839133869) (lf 8633850931400998748188) (lf 15839133869) (lf 15839133869)) (node (lf 135804250415255) (lf 8412724203990356328502) (lf 135804250415255) (lf 135804250415255)) (node (lf 679987) (lf 1103486372377247766) (lf 679987) (lf 679987)) (node (lf 117657945423896) (lf 882786895388639244) (lf 117657945423896) (lf 117657945423896))))) (node (node (node (node (lf 1409359877) (lf 1008892084880637959) (lf 101166210138124) (lf 1409359877)) (node (lf 11216124826914795126800) (lf 8633895967397272535068) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 7896161328929044070458) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007253) (lf 138001460477978) (lf 2007253) (lf 2007253))) (node (node (lf 954862087519273109) (lf 128655343566906) (lf 82468338483222) (lf 954862087519273109)) (node (lf 4228341787) (lf 7822239236948668891180) (lf 4228341787) (lf 4228341787)) (node (lf 123160269373654) (lf 963886876946251860) (lf 123160269373654) (lf 123160269373654)) (node (lf 3514795) (lf 138001863180330) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 16107159664) (lf 1071947978161602598) (lf 15944730714125)) (node (lf 14027382921) (lf 9150620983040286703660) (lf 14027382921) (lf 14027382921)) (node (lf 61029808136231) (lf 8486529217773582450784) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 1130517868967493702) (lf 3424567) (lf 3424567))) (node (node (lf 15637733541) (lf 8855392002071987912728) (lf 8191327250706466537534) (lf 15637733541)) (node (lf 131956429430988) (lf 8412724202890844700724) (lf 131956429430988) (lf 131956429430988)) (node (lf 1957999) (lf 16844537868) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 8191093033839028895752) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1188963496369373188) (lf 117659287601196) (lf 1044942872669356044) (lf 1188963496369373188)) (node (lf 3557072917) (lf 8855355975473992138780) (lf 3557072917) (lf 3557072917)) (node (lf 123709622493337) (lf 8855464078357723643962) (lf 123709622493337) (lf 123709622493337)) (node (lf 16577781975) (lf 138001058627616) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768329) (lf 117661971955796) (lf 87965896540186) (lf 18143619768329)) (node (lf 69823216705583) (lf 8855274919476792344620) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212065) (lf 8634112170965712289876) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211535) (lf 138000521052208) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 6715389545532692463640) (lf 1071953475719790634) (lf 4228112411)) (node (lf 1044949476048404616) (lf 8633895980591412068404) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1908841) (lf 1053967665586847844) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 1130525566220091472) (lf 3342663) (lf 3342663))) (node (node (lf 15637880969) (lf 8412724187497681911832) (lf 8560289163674697580624) (lf 15637880969)) (node (lf 1531272257522515988) (lf 9150666023434607001652) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 131957436268774) (lf 16844931084) (lf 131957436268774) (lf 131957436268774)) (node (lf 3252619) (lf 7969786148149640167432) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1140957193) (lf 112162266251316) (lf 891794094777647124) (lf 1140957193)) (node (lf 105015777091735) (lf 8486484144393913319452) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967399051474) (lf 8265105227498765598796) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2056411) (lf 1103478676735262756) (lf 2056411) (lf 2056411))) (node (node (lf 101715631349911) (lf 123159932829786) (lf 118753161986074) (lf 101715631349911)) (node (lf 140750240546992) (lf 8412670155297269645356) (lf 140750240546992) (lf 140750240546992)) (node (lf 6913040483) (lf 8855446079352376918102) (lf 6913040483) (lf 6913040483)) (node (lf 3162395) (lf 134704134553680) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938201) (lf 8043591147639215128600) (lf 972878686393663536) (lf 123705863938201)) (node (lf 1495239061920104460) (lf 7896125296833490157620) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905372803301) (lf 1103464381204840456) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359063) (lf 972852292208394248) (lf 3359063) (lf 3359063))) (node (node (lf 26941055131685) (lf 1080947481909264408) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 954863185017077814) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303419117745) (lf 1103509461987557396) (lf 141303419117745) (lf 141303419117745)) (node (lf 3506559) (lf 8560262102494514708488) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1220629) (lf 116560447045686) (lf 999880487445282836) (lf 1220629)) (node (lf 1515703) (lf 1080949680932519964) (lf 1515703) (lf 1515703)) (node (lf 53332690034775) (lf 8855464088253328293964) (lf 53332690034775) (lf 53332690034775)) (node (lf 1720444884026638398) (lf 1103490771497566246) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7969822186296669536392) (lf 1053967664244621319) (lf 8560289137286418513952) (lf 7969822186296669536392)) (node (lf 125908377247941) (lf 8855419034664868462636) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603338648727093284) (lf 8634085152666482901082) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244331) (lf 1130522266477199422) (lf 3244331) (lf 3244331))) (node (node (lf 55528894275589) (lf 8855274908481676066840) (lf 108863999787078) (lf 55528894275589)) (node (lf 6375989323) (lf 9150539922645040398388) (lf 6375989323) (lf 6375989323)) (node (lf 1630361895557480490) (lf 1103490769484300296) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342687) (lf 7674521149379438624776) (lf 3342687) (lf 3342687))) (node (node (lf 3288719399) (lf 6715425576528734748700) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 1008906380545622070) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 137998776221718) (lf 2007267) (lf 2007267)) (node (lf 125354526933016) (lf 972858889278226444) (lf 125354526933016) (lf 125354526933016))))) (node (node (node (node (lf 2483134469) (lf 128653330300956) (lf 127550328487948) (lf 2483134469)) (node (lf 16174686381) (lf 8264979100320919928860) (lf 16174686381) (lf 16174686381)) (node (lf 123709622509781) (lf 954865384040333370) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147495) (lf 138002668584986) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 12483280954) (lf 972878684648833046) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 8412535047308448284716) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967062742) (lf 8634058127770183745620) (lf 14967062742) (lf 14967062742)) (node (lf 3211529) (lf 138003205521450) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 6862891440528599253016) (lf 891813892429758502) (lf 1946329101)) (node (lf 14564335813) (lf 1053936879261270060) (lf 14564335813) (lf 14564335813)) (node (lf 131407277777095) (lf 8855473106447699329120) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309887) (lf 1130531063107223622) (lf 3309887) (lf 3309887))) (node (node (lf 12416508041) (lf 8265105198911463276568) (lf 8191291225207982391364) (lf 12416508041)) (node (lf 6107619411) (lf 9150593965840568942644) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929839) (lf 137999715434508) (lf 62129856929839) (lf 62129856929839)) (node (lf 3244399) (lf 7305658325498614562824) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42334217805837) (lf 125355869110316) (lf 122052099522572) (lf 42334217805837)) (node (lf 1098979476296319140) (lf 8412670146501176623132) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950553) (lf 8855491099955487916090) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264484952) (lf 1103496268653133856) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48930482233365) (lf 126458065109076) (lf 118753161723930) (lf 48930482233365)) (node (lf 11732412989545260630046) (lf 7896125292435443646508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025113761) (lf 8855491114249139077204) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326223) (lf 1103503966308384816) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 7895981166252251250712) (lf 122058139484202) (lf 6375858207)) (node (lf 58829979623499) (lf 7527109350565335220276) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642341) (lf 8855491124144743727206) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391821) (lf 1103509466550960216) (lf 3391821) (lf 3391821))) (node (node (lf 1044936279761125512) (lf 9150593950447406153752) (lf 8781695136252470034526) (lf 1044936279761125512)) (node (lf 121510599237781) (lf 8412553067204515938358) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 134705744510988) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 1044936277747367944) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2214731785) (lf 123157382692916) (lf 1071938082556821524) (lf 2214731785)) (node (lf 105015642742935) (lf 8486511165991677591580) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 9150548943038434689100) (lf 15101305051) (lf 15101305051)) (node (lf 2056413) (lf 1103496268921569316) (lf 2056413) (lf 2056413))) (node (node (lf 88520954912905) (lf 128657491050586) (lf 1044957166320730138) (lf 88520954912905)) (node (lf 4765294659) (lf 954857687458938924) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 8855464093750886432854) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 138003608961118) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 8633886957998994522136) (lf 891809488209231920) (lf 2617548835)) (node (lf 130306155323589) (lf 8486421107193269551156) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016101) (lf 1130491476527284232) (lf 16712016101) (lf 16712016101)) (node (lf 3539287) (lf 6124985639985762959368) (lf 3539287) (lf 3539287))) (node (node (lf 24741897609229) (lf 6862963500321660567580) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 8855401025763917086774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445818464107209818288) (lf 1130491477466808342) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 94568200896536) (lf 81365605449740) (lf 94568200896536) (lf 94568200896536)))) (node (node (node (lf 46732801155093) (lf 128655075131446) (lf 936849887495585812) (lf 46732801155093)) (node (lf 16711622839) (lf 7822230229749414133804) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 9150621000632472748108) (lf 69825498701911) (lf 69825498701911)) (node (lf 17248952545) (lf 1130517866820010022) (lf 17248952545) (lf 17248952545))) (node (node (lf 50029859676187) (lf 125352782102535) (lf 1044925280483098660) (lf 50029859676187)) (node (lf 12027664488512300269574) (lf 8486511174787770613804) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003074085041039229092) (lf 8634103167064992415834) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178801) (lf 1130531062570352702) (lf 3178801) (lf 3178801))) (node (node (lf 125906229502117) (lf 8265060162915189489688) (lf 114361557975114) (lf 125906229502117)) (node (lf 7449862223) (lf 8412679166894570913844) (lf 7449862223) (lf 7449862223)) (node (lf 137454927306978) (lf 1103496267042521096) (lf 137454927306978) (lf 137454927306978)) (node (lf 3490145) (lf 8781325793804024987656) (lf 3490145) (lf 3490145))) (node (node (lf 4228243499) (lf 7896017197248293535772) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 8855473083357955145782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 1130525562327777302) (lf 2023651) (lf 2023651)) (node (lf 136349643374616) (lf 101165136265228) (lf 136349643374616) (lf 136349643374616)))))) (node (node (node (node (node (lf 548869) (lf 98966515908636) (lf 118753161592844) (lf 548869)) (node (lf 91277957943850287122169894) (lf 8633886960198017777692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426882133) (lf 1116992771602710582) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 137999446966298) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 117660227125306) (lf 8560262109091584475156) (lf 117108525703317)) (node (lf 16711622837) (lf 8486313016404165951532) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451407) (lf 8043744303011894837332) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195139) (lf 1103512761730449446) (lf 3195139) (lf 3195139))) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 972878685588357156) (lf 10404368998033204142098)) (node (lf 15436792007) (lf 8486529189186280128556) (lf 15436792007) (lf 15436792007)) (node (lf 61029942616135) (lf 8855473103149164445786) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277107) (lf 1103500669115629636) (lf 3277107) (lf 3277107))) (node (node (lf 10847144912193109417990) (lf 918817895323631640) (lf 1071971072872398928) (lf 10847144912193109417990)) (node (lf 12396644407632502292496) (lf 8265123228703135580212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177957) (lf 1130525561388253192) (lf 16175177957) (lf 16175177957)) (node (lf 3457381) (lf 972852292208508936) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 810742494416699399) (lf 108863999754252) (lf 188423)) (node (lf 3959873587) (lf 9150422815860589019164) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 8412697184591615311930) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800631) (lf 1103472079396962336) (lf 8523800631) (lf 8523800631))) (node (node (lf 14362542231) (lf 1026932871938015239) (lf 936831191234461718) (lf 14362542231)) (node (lf 483373) (lf 7822257251347178405932) (lf 483373) (lf 483373)) (node (lf 53332287299617) (lf 8634085149367948017748) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 134702523875376) (lf 3178765) (lf 3178765))) (node (node (lf 14765236372) (lf 8412417942723020161048) (lf 1044936279760633894) (lf 14765236372)) (node (lf 15637979273) (lf 7527091336166825705524) (lf 15637979273) (lf 15637979273)) (node (lf 131407143297191) (lf 1080987064327864416) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 138003608223818) (lf 3227973) (lf 3227973))) (node (node (lf 15637815461) (lf 9150548914451132366872) (lf 999913472794427466) (lf 15637815461)) (node (lf 14698602707) (lf 9150611980239078457396) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324303) (lf 134701985955852) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441009) (lf 855758700152176648) (lf 3441009) (lf 3441009)))) (node (node (node (lf 253969) (lf 136350985551916) (lf 5903633724897170210836) (lf 253969)) (node (lf 11437260579116744491030) (lf 954848891365916700) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 8265096220299510841420) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 1103509462792863776) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330573011789929414664) (lf 14228111444) (lf 122058139484186) (lf 10330573011789929414664)) (node (lf 12819308705) (lf 8633995055385167888428) (lf 12819308705) (lf 12819308705)) (node (lf 9445746397716005191888) (lf 8412697199984778100822) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3227927) (lf 1130534360165761072) (lf 3227927) (lf 3227927))) (node (node (lf 10625473221738958618640) (lf 8855211858086892765208) (lf 118753161986090) (lf 10625473221738958618640)) (node (lf 12175328519692063694914) (lf 8412553066105004310580) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257893) (lf 9150666053121420951658) (lf 15638257893) (lf 15638257893)) (node (lf 3342673) (lf 1103512766159634536) (lf 3342673) (lf 3342673))) (node (node (lf 58827831861283) (lf 8634112137980363456536) (lf 58827831861283) (lf 58827831861283)) (node (lf 9002984002601856041108) (lf 8265060179407863906358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1657386792662138960) (lf 134702523645972) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3219847) (lf 882780298721918984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5436219409) (lf 131953475846196) (lf 7969714097152671875092) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 8855464061865049227292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 8486511192379956658252) (lf 15101305037) (lf 15101305037)) (node (lf 2007261) (lf 1103478676869480486) (lf 2007261) (lf 2007261))) (node (node (lf 119309428007061) (lf 125359358771296) (lf 999900283084193824) (lf 119309428007061)) (node (lf 46734412128261) (lf 8855401020266358947884) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772475619) (lf 1035945570495938646) (lf 15772475619) (lf 15772475619)) (node (lf 3211559) (lf 1103489673596534846) (lf 3211559) (lf 3211559))) (node (node (lf 3422904355) (lf 8855256894083166552088) (lf 999903583229689918) (lf 3422904355)) (node (lf 129757137707204) (lf 7896161325630509187124) (lf 129757137707204) (lf 129757137707204)) (node (lf 2040041) (lf 137997836435464) (lf 2040041) (lf 2040041)) (node (lf 3359067) (lf 6124994647185017716744) (lf 3359067) (lf 3359067))) (node (node (lf 3020201997) (lf 8264916049926136627228) (lf 3020201997) (lf 3020201997)) (node (lf 122610110881991) (lf 8634058111277509328950) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 1130500273559961622) (lf 974899) (lf 974899)) (node (lf 918817891967762439) (lf 792714901499052044) (lf 918817891967762439) (lf 918817891967762439))))) (node (node (node (node (lf 548899) (lf 116558702215196) (lf 101166075904012) (lf 548899)) (node (lf 1369121227842879504) (lf 7527091322972686172188) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426882073) (lf 8412634134196832010298) (lf 66526426882073) (lf 66526426882073)) (node (lf 9224480056518695862450) (lf 138000520839194) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 116558702772373) (lf 125356808634426) (lf 7969714098252183502870) (lf 116558702772373)) (node (lf 1531963) (lf 810742499382820908) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 8634040113371674230868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 16443179050) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 136355146301546) (lf 101166210170918) (lf 18143888236565)) (node (lf 13356277897) (lf 1026915281496997932) (lf 13356277897) (lf 13356277897)) (node (lf 61029808365607) (lf 1053962168028708954) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522869) (lf 1130531062973005892) (lf 3522869) (lf 3522869))) (node (node (lf 11879637157) (lf 8412670144302153367576) (lf 1044957171689521246) (lf 11879637157)) (node (lf 16174948557) (lf 8855419039062914973748) (lf 16174948557) (lf 16174948557)) (node (lf 15906676909) (lf 1130534357481406472) (lf 15906676909) (lf 15906676909)) (node (lf 3457383) (lf 8560009900915381501960) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9739988966106397196292) (lf 102266124582956) (lf 122058139484172) (lf 9739988966106397196292)) (node (lf 12550856883) (lf 8412634117704157593628) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 981886981804605498) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 137999447048224) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 131955086458956) (lf 87963749056538) (lf 1253401)) (node (lf 368669) (lf 8412553061706957799468) (lf 368669) (lf 368669)) (node (lf 12986944728738332016672) (lf 8855464092651374805076) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293453) (lf 1103489672657010736) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 9150287705672744402968) (lf 1071947978161864742) (lf 4228128799)) (node (lf 15638143113) (lf 8264961099116549947444) (lf 15638143113) (lf 15638143113)) (node (lf 9076843046387410583718) (lf 1035953267077333092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 1103500669920936016) (lf 3227975) (lf 3227975))) (node (node (lf 12416589961) (lf 8634058094784834912280) (lf 1071978764487606346) (lf 12416589961)) (node (lf 46734814781461) (lf 8855491096656953032756) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090855) (lf 134702925594636) (lf 132507192090855) (lf 132507192090855)) (node (lf 3391859) (lf 999873890375516168) (lf 3391859) (lf 3391859)))) (node (node (node (lf 647199) (lf 100067638165556) (lf 747678904554307604) (lf 647199)) (node (lf 11437512784544503480342) (lf 8634040082585348653084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275530) (lf 8855392030659290234956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 9187586568371679461560) (lf 1130494776941264932) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101715094462613) (lf 131955757547606) (lf 1071961172301299738) (lf 101715094462613)) (node (lf 12416589985) (lf 7896161321232462676012) (lf 12416589985) (lf 12416589985)) (node (lf 9445746397715736690848) (lf 981902374967394390) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3408153) (lf 138001998348358) (lf 3408153) (lf 3408153))) (node (node (lf 10625756950164884619280) (lf 7527082313574408159256) (lf 1044957166320730154) (lf 10625756950164884619280)) (node (lf 42336231399437) (lf 9150422829054728552500) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016103) (lf 134699301306376) (lf 16712016103) (lf 16712016103)) (node (lf 3473749) (lf 74768535617544) (lf 3473749) (lf 3473749))) (node (node (lf 10994736881380184383522) (lf 8855491081263790243864) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 52232775721031) (lf 8265096208204882935862) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074417) (lf 1103490770289606676) (lf 132507192074417) (lf 132507192074417)) (node (lf 3408255) (lf 8560181037701221892104) (lf 3408255) (lf 3408255)))) (node (node (node (lf 3422740499) (lf 102266795671606) (lf 828753600833699860) (lf 3422740499)) (node (lf 12416639157) (lf 1035913684658733084) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 1008918475173527628) (lf 14832738461) (lf 14832738461)) (node (lf 1720444884563640414) (lf 1103486373450989606) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119309428007049) (lf 136354475212896) (lf 8560172043696106668064) (lf 119309428007049)) (node (lf 14295867589) (lf 8412697176895033917484) (lf 14295867589) (lf 14295867589)) (node (lf 1603338648727339076) (lf 1117010363788755030) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3326247) (lf 138001460576318) (lf 3326247) (lf 3326247))) (node (node (lf 55528894275619) (lf 8264979098121896673304) (lf 936856486981271620) (lf 55528894275619)) (node (lf 6376005711) (lf 8486457135990288580660) (lf 6376005711) (lf 6376005711)) (node (lf 58830516477995) (lf 138001058430984) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490139) (lf 7231799291609604079624) (lf 3490139) (lf 3490139))) (node (node (lf 15839109284) (lf 8855211860285916020764) (lf 15839109284) (lf 15839109284)) (node (lf 122609976631495) (lf 8486511180285328752694) (lf 122609976631495) (lf 122609976631495)) (node (lf 1666396739890462770) (lf 1130507970141470742) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 119856968712216) (lf 891794094777597964) (lf 119856968712216) (lf 119856968712216))))) (node (node (node (node (lf 2483101701) (lf 123155772080156) (lf 4966400012) (lf 2483101701)) (node (lf 1369155862660497424) (lf 819740902544556060) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769369) (lf 8486457139288823463994) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007221) (lf 138001863180314) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 131953878499386) (lf 999881586956910614) (lf 1237015)) (node (lf 3959775259) (lf 7896026213243641315372) (lf 3959775259) (lf 3959775259)) (node (lf 123160269373654) (lf 8265123246295321624660) (lf 123160269373654) (lf 123160269373654)) (node (lf 3547567) (lf 138001997414442) (lf 3547567) (lf 3547567))) (node (node (lf 1946378253) (lf 16644030584) (lf 828759099599880230) (lf 1946378253)) (node (lf 15638143175) (lf 1035922480751755308) (lf 15638143175) (lf 15638143175)) (node (lf 108203214782563847118798918) (lf 8634103170363527299168) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522871) (lf 1130522267014070342) (lf 3522871) (lf 3522871))) (node (node (lf 12416589991) (lf 9150539907251877609496) (lf 8560262132181328658494) (lf 12416589991)) (node (lf 1728595) (lf 8486511179185817124916) (lf 1728595) (lf 1728595)) (node (lf 62129856929895) (lf 134700912082956) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441003) (lf 747672307753074696) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1188963496839159814) (lf 981879282806915079) (lf 108856617779212) (lf 1188963496839159814)) (node (lf 1387137825643986964) (lf 918820094346887196) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885013) (lf 8634112156672061128762) (lf 16711885013) (lf 16711885013)) (node (lf 16577781943) (lf 1130507970812559392) (lf 16577781943) (lf 16577781943))) (node (node (lf 48930482233367) (lf 119860995244116) (lf 972865486348091418) (lf 48930482233367)) (node (lf 69823216705567) (lf 9150422824656682041388) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025179345) (lf 8855473099850629562452) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 1103496269726875696) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 6862963498122637312024) (lf 108863999754282) (lf 6375596059)) (node (lf 1044953874094915720) (lf 8855256909476329340980) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129454243941) (lf 9150666049822886068324) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162443) (lf 1103509466014089296) (lf 3162443) (lf 3162443))) (node (node (lf 828759099600830600) (lf 8486511163792654336024) (lf 8560289168072744091736) (lf 828759099600830600)) (node (lf 1531270608053633044) (lf 1080962875072053300) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16108085482) (lf 134704133701644) (lf 16108085482) (lf 16108085482)) (node (lf 3375481) (lf 891813890416492552) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2214731789) (lf 116560312827956) (lf 81368826724372) (lf 2214731789)) (node (lf 101717107859607) (lf 8634058096983858167836) (lf 101717107859607) (lf 101717107859607)) (node (lf 137453853442267) (lf 8412679180088710447180) (lf 137453853442267) (lf 137453853442267)) (node (lf 2056379) (lf 134702523777060) (lf 2056379) (lf 2056379))) (node (node (lf 119307817394327) (lf 125358956118106) (lf 122052099522586) (lf 119307817394327)) (node (lf 140750240546976) (lf 8634031084182186917932) (lf 140750240546976) (lf 140750240546976)) (node (lf 7181475939) (lf 9150593984532266614870) (lf 7181475939) (lf 7181475939)) (node (lf 3195163) (lf 138002669437008) (lf 3195163) (lf 3195163))) (node (node (lf 15100813469) (lf 8264952076524132401176) (lf 999900284157935664) (lf 15100813469)) (node (lf 1495237412451287052) (lf 8043699249423435006004) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175145189) (lf 1130485978969063432) (lf 16175145189) (lf 16175145189)) (node (lf 3408215) (lf 999873890375270408) (lf 3408215) (lf 3408215))) (node (node (lf 3288703019) (lf 1116976278928293912) (lf 3288703019) (lf 3288703019)) (node (lf 52232641372183) (lf 8043744286519220420662) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014928) (lf 1130531059751780372) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 14227767303) (lf 8560289124092278980616) (lf 14227767303) (lf 14227767303)))) (node (node (node (lf 46732801122323) (lf 119858981978166) (lf 828759098391920660) (lf 46732801122323)) (node (lf 12416639129) (lf 6715425585324827770924) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701915) (lf 9150611993433217990732) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249018097) (lf 1130512369261789222) (lf 17249018097) (lf 17249018097))) (node (node (lf 7969822190145161576584) (lf 128658162139236) (lf 828753601907441700) (lf 7969822190145161576584)) (node (lf 125358554316997) (lf 9150566939844758159404) (lf 125358554316997) (lf 125358554316997)) (node (lf 128108474179749) (lf 8855446081551400173658) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260715) (lf 1103503967247908926) (lf 3260715) (lf 3260715))) (node (node (lf 12148121765) (lf 7822338305145354944536) (lf 972886383511928902) (lf 12148121765)) (node (lf 7449731147) (lf 954862085505450036) (lf 7449731147) (lf 7449731147)) (node (lf 1126030764565946594) (lf 1130512367248523272) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375457) (lf 7969669054559328321544) (lf 3375457) (lf 3375457))) (node (node (lf 4228259887) (lf 6862999529118679597084) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 8486529194683838267446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 1103496267982045206) (lf 2007251) (lf 2007251)) (node (lf 126454038577176) (lf 999880487445102604) (lf 126454038577176) (lf 126454038577176))))) (node (node (node (node (lf 4630618117) (lf 131951865233436) (lf 130849266024460) (lf 4630618117)) (node (lf 1974449) (lf 8412553052910864777244) (lf 1974449) (lf 1974449)) (node (lf 14564384981) (lf 8043744288718243676218) (lf 14564384981) (lf 14564384981)) (node (lf 8121147479) (lf 138003205521434) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 116561923440716) (lf 999900282413105174) (lf 84023517438318590189256710)) (node (lf 137451705688242) (lf 8633895976193365557292) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843297) (lf 8855419056655101018196) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 138003608223786) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 7822122132363240767512) (lf 101166210433062) (lf 121506840682645)) (node (lf 15638077637) (lf 9150666019036560490540) (lf 15638077637) (lf 15638077637)) (node (lf 131407277777063) (lf 9150621011627589025888) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 1103512763877933126) (lf 3350935) (lf 3350935))) (node (node (lf 15637880999) (lf 8412679151501408124952) (lf 936857579513528390) (lf 15637880999)) (node (lf 6107586627) (lf 1008905281033994292) (lf 6107586627) (lf 6107586627)) (node (lf 69826572574823) (lf 134701314785292) (lf 69826572574823) (lf 69826572574823)) (node (lf 3285391) (lf 747672309900558344) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9887652997286160605188) (lf 126455380754476) (lf 999917870841004044) (lf 9887652997286160605188)) (node (lf 1098979476296319124) (lf 8486457122796149047324) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272217) (lf 1053944575842664506) (lf 15101272217) (lf 15101272217)) (node (lf 206716307161192) (lf 1103500666699710496) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48929945329673) (lf 128657088397396) (lf 122052099260442) (lf 48929945329673)) (node (lf 11732696719070832476190) (lf 8043699245025388494892) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709890961569) (lf 1053958869493825620) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195157) (lf 1130525564072607792) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 8043555118842196099096) (lf 127555697705002) (lf 1318945)) (node (lf 58829979639883) (lf 7822257255745224917044) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621357445551800420) (lf 9150639029324633423974) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490125) (lf 1130534362850115672) (lf 3490125) (lf 3490125))) (node (node (lf 1044936280432230536) (lf 1008889887871205400) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 119311307415701) (lf 8486340043499488362550) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 1103464382010146836) (lf 62129856913489) (lf 62129856913489)) (node (lf 3473785) (lf 7305766411889671651336) (lf 3473785) (lf 3473785)))) (node (node (node (lf 3288473609) (lf 125356405981236) (lf 6125039689778361270292) (lf 3288473609)) (node (lf 135802505322647) (lf 8634085118581622439964) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 8486484170782192386124) (lf 14832853205) (lf 14832853205)) (node (lf 2105589) (lf 1130525563267301412) (lf 2105589) (lf 2105589))) (node (node (lf 101715631349909) (lf 131956025983066) (lf 1071978764487606298) (lf 101715631349909)) (node (lf 5033730115) (lf 8043744281021662281772) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 9150611998930776129622) (lf 7181459523) (lf 7181459523)) (node (lf 3211553) (lf 134705745166440) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 8855247886883911794712) (lf 972874282441457712) (lf 2885984291)) (node (lf 1062970472298815684) (lf 8633995059783214399540) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1908965) (lf 1103472077786349576) (lf 1908965) (lf 1908965)) (node (lf 3178841) (lf 7305577260705321746440) (lf 3178841) (lf 3178841))) (node (node (lf 3020251149) (lf 7527046286976412385308) (lf 3020251149) (lf 3020251149)) (node (lf 103367511405016791359471638) (lf 963870384271835190) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445818464106941382832) (lf 1130493676490096662) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 98966247473176) (lf 720657306387382284) (lf 98966247473176) (lf 98966247473176)))) (node (node (node (lf 46732801187861) (lf 136351656640566) (lf 972878684514615316) (lf 46732801187861)) (node (lf 1515701) (lf 7896017206044386557996) (lf 1515701) (lf 1515701)) (node (lf 53332690001951) (lf 9150639015030982262860) (lf 53332690001951) (lf 53332690001951)) (node (lf 2105585) (lf 1130522264866586662) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 15301853284) (lf 1071946878649974820) (lf 50031738724379)) (node (lf 12027736546106338197510) (lf 8634085127377715462188) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003056068993060733092) (lf 8855464095949909688410) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211569) (lf 1130534361105285182) (lf 3211569) (lf 3211569))) (node (node (lf 125356406571173) (lf 8412634115505134338072) (lf 118759604551754) (lf 125356406571173)) (node (lf 1712209) (lf 8634040095779488186420) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 1130517864806744072) (lf 16175177963) (lf 16175177963)) (node (lf 3514795) (lf 747672307484540936) (lf 3514795) (lf 3514795))) (node (node (lf 7449468971) (lf 8043591149838238384156) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 1035927978309894198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 1103509462121775126) (lf 2023635) (lf 2023635)) (node (lf 83571339624455) (lf 87963077918732) (lf 83571339624455) (lf 83571339624455)))))))
set_option maxRecDepth 524288 in
private def p34725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196c32c86570caa1a346d28e651d2e01641bd8f051ace00e478785dd1d36170c68392b318713c3e32e865b0cb218142fd85f3065a0c8419585d91d46192474e83c30b8232dc4e484151a813c16009928f0066061434d800f0d0a1cac17f468d9b5a17ec301853324be38cc9588f051e1e1a32961c59916253c3e01c8f0e9e0b1954031805f00b236646a891d91e094ac6958806700b236e2346c1f90caa194c347868d00c6017c6ae8d591af6479c2b68d048d1f0ddc1bd8f128d1b4ad432b86550ca61a3473b8e191e263c242b686e9186e34143448101257d1a363478f090dda4a3c3468d7b0e664ab2347c6570caa194c7058e790ada0b8461b8d0505fe040439a80530d1e1af2947c6e50dda1a14346869b0e664a3a960c6e9026e1a2495fc6b700a54af602986b30d6e1a14344869b0e5e4a3e9478032a577014c17f86b7256f1ed439752b38cae0b0c12182170dfa1a1435986e500a6061c9594f0fa56a17ec301853303f2197432d86590c0a17cc958832d06420cac2ec83c30c923c3c2e089c9256e32dc6a086fd082a1a1473f86e51e113c3e95a8f1d1e1e3a141bd82dd1e120bfc95cc6ed0ee61cca958d2b50bf6180c299865b0cb2177495852b78cae194c69e8c390386084a95ac029005639da958c1f90cae195432992b106e2170c69e8d071872070c10986fd0d0a1acc37280531e124ace0808e0aa56339f478a8f0906f61bb4346873305fe4abe1708f229e0b018c7828f319c8a0b1c76e4f0580c601140fc8f051e1238b41638e6c9e1305940c24f0580ce018c02580450dda1a343998f051c720b1c7674f0585fe0c0416e83cf1e0a0c841958f089e0b3c141928f30a55b0b8417f52ab8cb20b6a954c65524c938ce32b8e33058549961fa849c9c6736b492f92ab1d7239a47468165040600a412181830dd21a2435b8da9255e181c2fd92ad00a6015c719926525514abe1bb8eb4a4cb36a432a86050bf6476475f837d00a601546b580d30656499405352ad8caa383c09b812b1d7e476471952ab9cd23a340b282030052090c0c186e90d121adc6d4805b06e2014c9558e0f026e3afc376868d0e660dc40148655093a0f341fa8eb30a2a0c02955c6070bf64aa613a8268a54f194c58992ab163136b692f92a924f6195c95382c70586062c7548dad03b2194c42588430b4a20fa955c5a516414a9e32c82db0cae4a9a954c6571d224a9e12982c2a54b01b470652a3805e000c04e4215842a014a950c03f041e1aa494fc7c70dfd4a7694c8052a5371ed436352998d8e4a5e3da86b6842b1aec10a92958d1a1c12949d2911c4204ec6ed5291826604dc6fe528f800e0bfa946c7c50d854a2e013801700ba02d4944c02f249f014c927869aa50f0f5c05046d98f3e1b62942c1f50052494a934d2690dc94a0e37e820ea5031f14372527f8cae0b0c13a82daa4fb1f1c36b527b8cb607b293cc7c50e5549de36b92758f8e1ad2938c06324e149ce32e86570ca6049440e81c3101549c60a3926f80a6493c36e526d805202d404e81830d921e7c375526b813a00bc36192698f8a1a6a933c6df0d7f1f1c35f5265862a0fda931c7cd0f5949860319252a4bf195c16182751dc9497634686eca4b71f3c3cac7c90f2949660328146a4af1bb4029868d0d7549560b28182a4a7083c02992518dfa493e3e286b2a49b0dd479647a98fa61724349c6930f51492e30d86712393472431e52498cba18142f982f30785491e0bd9200a39b186c8e647178c2a0bbc23583c28d2f1a5c38b52458c2210dc2a78648a4870aa44f45241876a1d4432086958d2a1f0234cc6990f9548fe0a184aaa47b028c134523b8c3619ca385c7c90e1548e630b92388d331a643db8640a47308ac11f52378c66184433d82790c9948763088677243948d630d8640a4671d341da52318c4e19ca388c7cd0e2148be254922d8e961f243bc522b810e048a914c6150746108c23680870789489e1cc9212a44b026c12552238c6210ac33d92218c220a2c32647b18f6217ba3a6c7bd0e991d9e3e68766a43f1d9c3e687b6a43b152c324521b8c221584324521982ae1342348c6910e2a092a90bc5ef0ed61ef43d852158e921d563e68754a42718b4206921181360f72907c6030bea474a1afc46b0b1a0bd41af43a187360e8417580110e461f14341520d8cde171c3e587cd0f45482e31e92098952481e3dd87bd0ef5481630984fb0cd20f0a901c3990765480630b827f047931ee065808c98e331c463d85370a7a31f263dcc830a7231ea638cc7718ea14ec63846518cf219428ffc6e50f8a1bf2151c657054547f61fa84948e331f1438c51fb800e000c000836d07a60bf404f91f98e6247de3cf86c8a3eb08b411e51f38c62125a8f8c46706c947be2fe860907f547b633d8650a3d711dc25651e981a6056a8f3c44723b247721b4c46706d1479621e8650a3c7184432851e18ca6195c61f51df870e131639583ff8f8a1d021fcc3ff0bfe0fe225dc4c5098219aa259c4bb096619aa8eecd7b0896361a25ac15b0d0212d433551db86120fe28ecc4bd0931475e31091d5882e19028e9c46f0cd5474631f84f1239f1ee43c1c7c90f05114e19e8452a39b18fc8e5c67123931edc8e3c7cd0f95471630f840f0c81470e8e18ca9080e33528e1c40b082232428e0c6210c8146fe23a839d089d) (ReplayFast.packedGroup 6 0x2d46c152e58ba216da971c39b082a490234ac6950ea14b8630d863e8ed31f243b447bb8f7a1eea96ac6bb00a54b463ad877f0fa91d2e3e4874a92e725cc96892d4a5bf15342f052dd836a3bf296dc27504c94b662e18c3ca5af09d416a52d58cb6194c0f68842a5a325cc96892d3858a384a968c2191c2a4b442f986070c0617ec32d8653163a0acc54f821f04ea2c64132818f0336062c71184fd162214dc58452d18ca6195c10c8ab2986716dc295497392e60a9c2f986070c06196c32986571c26068c0d88e0909fa30cc0b89201169525ce1538973259e194c32b827f05562d2a967c65905a94b360ab82d8a583141410b85bd0b6125ce32986571c1a384c14482c71cb64b044b98e071bb602d46ac52cb8c4a11f433952c99dde0ddc77f52c7803200ca962c53923a14b060d781a91c1e075470452b58ca617342db47cb8f9a1f2c91d52b39c1a15b470d51dda3ba3562955c6550cb2196c32991d90bc216da78ec06d0d1138a67148f1d041206b432c865b0ca64a2c2dd85b70a3a06fc952c3150bc14a2e30185fb0ca616ec2db854d0a5d4a1e0f981f51cc94a160028032a50716f42db4f1d841206b432986570586062c2dd4f0f804e3a7c74b92a502764a1a781c3751cf1396e32b8255058538a632b8e289c9309540524ddf9bbe376c0958ddc8de31f143784cfd9c9233f46d24e4f8f6a1ba2724c1e303b2394a719c6e11c031ed434f4d498ada39e2686c0b5028d24061bb8e788d13009c0299299014106b60d68dad120239e20d6c1ad1b5a343448081ad24be38cc6d6865b0cb2180c2fd82890d1206ac0d485d90a5637d46bd8f2b0b8214246a489c89a7b142428a8f1c8d1324047198dad24be196c32c86030bf61a242ec852b1cb6180c2f9865b09fa06ec7008d3c9c5309d41614d3d8cb6143469e81eb1e1d380679585c10a1234b42768d9d861e3c0a344c901035a497c71981f9036a37d472d8d7b00be005c69e820f00521c04344869f005e352605a82c71c7534f60ea8e98920338cc6d6925f12023524700856d1b3a018c02f82c71a7a06d46ae4d9da4be38042b68d9d1a9224041bb8e3303f236b4727812d1c9207541638d3d035638a2724c1650d0b072c3788685250534f632d86590ca6180c2fd85d90a5634f47244e4f83ae4a12700cd9d1a922404014925f06ee38cc0fc8e011c9e38bc09680530d6e1a24374928b1ace06d40d48ea31ca614240ae8184a51700a409680530d6e1a2437486b30d0a1a6c94580b51ca600bc0d580051d4614240c24e4f858e3522700c063058e38ba6efc12d0266381a6cecd491202497c0d68e331b5a378c0fc865b0ca615b40b28d9d036a06ac6ab8ddf03d6017c0ea86e703962c742cf86f3253e084a6cec65b0cb2194c30185fb0bb214ac7008d3d8b82142469e4d499b5a06b4686c5ab255533f60ea8d9c920336b47368dad12020b1c7164901a4be36b471981ad1bc2009c1bb81f900c604b402986b30d0a1bf44808e8519d3170410b4901825a06d40d58d652516393a2d5c6570c0e17ec1638269058514362868e78835b36b40d685ab1cf11a363e386a88b57497c6d685ab035a1a34719850919d2240479581d51cb606ac7694ce9a4be143628a8f12853b090c92a41ad8d1a16ac7198dad24be197432d86590caa194c2b681ad1c16142428a8e231c324aa4710829d062617746858d49090a11dc6748d2307d6131a14ec5c3062638720d6d25f0d1a16ac7198dad05620a742b68d0d1d024aa473b850d0a0e4ad4742856d06ee07e432b865319fa075c14b81ad187e1a142cf86fd042133f632d86550ca633f40b581d503d62bca686c65b0cb21954329844b1a1e167c68585650bb106b635986f1039607340af81011c9e014c0d6805f1ac90a7692f868d0b5638cc0eb829c99fb196c32c86550ca6343c2cf8d0b0bb2158c2ac8d0d19fa13c491d91e1a38e1e02289cf1525523cd2287cdb3255236ea14ec5090a1e144c0b2856d03f2196c32a865303961bc434286fd0422167c58e8d0f23c207ac0bc844d053a05ac69a92b189e2498e2f792630f014a5e14b8c2a8d1b16ac92f8e3303f236b432a86531cca383401485151d2e4aa494b8e991d3e0ddc09b844b00a61acc34286fd042e167c2cb8d0e8b57497c71981f91b5a1a3495485ab1cca3a7c706837d11b74aa474f81370052236c029929780ce017c74d83151acd236e01486570d6e1a24374818704860b0a2d5c68d2552497c71981f91b5a16ac480856d0dce382c46d8e808dcf00a40b28f0903961b9c3e386f291b7497c6d68e330d1a16ac480856d06ee07e432d86550ca6180c2fd81370896236c6828af30a5607ac0d581ad252e014c35b86891cda1ba4784529780be35ba480d2a91c3639e4793813706fa4a14033805f1e460c546bd45aba55207e40ec85ab041a240470d8e791e4e04dc0148f0906fa495a782d2970dd1240632a86530ada36ec48080292566236a480c3771e091e760ab82da8b574aa40fc92b106ee15b42d5879d0d121ba44808e81121700a478449018cb6196432a8653121617642a6890125823412485c6550ca6242c68592c19e124ace2258e0aa56307646da52a78b323422787c65316222c5c2cc92a69e0b36846ca8dbb25823c2261dc6570ca630ec2cc8c368d1b36b495a85fb0c0614cc92f8e3303f2)) (q (ReplayFast.packedGroup 6 0xb8417e53938caa12741e681350c0617ec32982090b6e16ec2e7852f25523a6473293731bc608041b5937980da09143444c419e8a4de40ff837b004a059428a92568b57196432d86530cae0dfc2e185dd1882169461e41038b56040c02a8dbaa7233a047a286030bf6194c32b8f19271714cc0e6c515186d040e2d58f27039a040c77c53799d024d4c6d64103820616ac9a981ac839b040c2d58f4506ee009409a820500a61ad43e386d70de63a7c2b6829b039a07440058104a6bf3bc41628ed69d9f0b147675327a64e39c2535c6530b32167c61d80ff14d53bfe92f8efea52300949638f108087004c021471b879a02aa2d5c10308963cb49268137004a195c74c81ff25223bbc161824326f2014c35b86b90f6a1e7c36386e90e364d7c2d5537980ba017c9c58e3aa5234a4474c535f9b5a09741649369269638ea948c657053619b444e4f2b9e46197432c8657099a38ec2528c308b5707fc32b8e790b563bbc1618243004a495272dc19b1e5516ae14d813703fe4d7a081d3790b563c9c081802d0ca6195c2db85d10b9a3afc74f9391026a4a4477c8e5b058609740df539183e6017c32985bb0a0a00949c78f19262e3a040b28f0924ae1ba419f87b50dea07429c7c05f06e64af29c6c5b10b7a075c10a53798b563cd403080250ca6195c2db85bd1d3e4de40268135252204ac77c8e4505860b24121825d1d7e3a048ffc21723fe49529bcc6530b7614142d58f2706d60184012865727063be41619379255a3c6498b8e8103f64d0a956c36b004a4ab29c1c6530b7614141b58061004a07f402986b50d6e1f1c3da86d70de61cbc374834127023c6498b8f091d014e0601282fea6f3090c793836b00c2009439787310f6a1e7c35b86c900a607cc0fd8ebf1d020b2412e8e4526964da2382c05f00aa36a235dc05f06f2142c95e45ab889604dc01286530b5616dc2dd85bd0ba2141474c8eb500be07cc10b87010e0a1ed43b986e90d763c240298e7906f249b698b8f128b57194c2dd85b702064e0c9bc844b026e197432c86571dde4e04791936900da16ac16484cd1c76129444545ab8cae0b0c12186590cb6178475a851f03e639e42d5816524da38ea9c5c2c91d694e1e32985b70ba23ad432d8657270d4e0e22581030cb6194c32b93830b6e174474c8eb5270f36d40f681d9105d4e0e9bc81fd089604dc01286531e4601841b780530d661adc3e287b50e821cbc37485b70b7616f4282937f1e264c5c7848e78a6ff0dbc0308025071611d4180534d879a4a1605780a69e630094942410381fe040c9c1937f1bfa195c9c38ef90586090c9a68f30a71316f410b537fa6fe112c9c1810301fe195c9b48eef0586090c9a68e3b058e3b4a9c1d383270e3be472d8edca70f0a6c74f53858c0617ec3298657256a0b0c2dd825d0a5d4e0e225937f27033bbc72d8ed2a6ff0a6c9ad537d8b764dee2829256a6f3112c74c53778ca616dc98b8eb30ba23c529bac6050bf60be420086551d26378c74f8ea507ae19b466753739d1a174474d53719c0a3bfc036936f8536042a9b6cdef1bea4dae1a09354a62b19b498a41cd853615b40e653699bfa112c6fa53679e8a112c79653659c0a0ddc6fa53639d2e4c5c9b05311a62207f40ff8eed262e3bfa988ce931d2e4c5c98853619d320ddc7525359a6224d629afc66d057d4d7677c844b1ddd4d6e74c844b1d3d4d6674981ff1dfd37ee32a865726b230bc085806d1bf54d66981829b1bc63a7c33683d709214d5e01280b5013d3b860cb819b1dc1073615781cca56725cc9598e24a6ab15b41a3531183fa4c4297fc4a525fd4d4e1628edca6a338043a2534f8ada07440e6800b055e041298bc653262d0d060fe829b001a003c085834103a14af601292bca69b02d494d534b816a0272347c68f1e420dcc79653498d66014a34fc69f0f6a1c0410b5347a63207dc74953459c1a4d0e0b29256a6830dd470d525180a6494410b533f9d861474759533d8536309299dc3751ddd4ce699c8203040a39c299cce8904023bfa99bc21f05b14cd628a8f08a66715b46155257a4ae061294bc56d252d4cbe9978186a66315b4749532fa3fe085a996c59503594cae0038032a6531f243d7c7af0bdd4c9e1628e6ca637009498d53259c021c02991d24f006d4c8602e931f804a00da98ec3cd093e125a98dc017005d4a260129288a63307f40f98eaca62f149c2dd53158ada3c9a989c025003200c2988c2051d494c3e32c865b0b7a17642938e971d663bb40fe805f042d4a8e32c82d8a4d7009495187730dda060c005800524d54a8e01286a30d964a8a926c37d24993c167828186a61b1e7c38d530b86ea37d293ac01100a649d434353098d76072437cc7730df14c0e9818e24a60f1cbc17e530587d2029a981c29b1d491c9e3da87268e6b1c7c39a53018d6a014a93bc29b00a649dc08243ff80a60ffc1c352ff80a60e2c1ffc3ff0d654bf6746829b1d594bee7198146a5f30b3c13352f784a60b626c1cd5d1b054bd630185fb0ca630ca979c02500aa00fc01892f19c021aaa04ec06d01394bbe14d81c8a5db0e7423a8450a5d711d468d529b804a01740968147013a4a6c37052e98e8e1c7c35846af8df21dcc35752e78592383a720c153024537ee6fe866d1c0935766ae8ddd0182355a6aec0b9016e35726c1cdfb1c82) (q (ReplayFast.packedGroup 6 0x4c749c28eff1b5a0dec75693870d7a07e409580c100a61acc35b87c50f6a1a6c3978031000e0bf29c2c2f90caa040c24c849d068217ec32c865b0ca618142db85bb2772141428f85e1255612dc6ef83fd270a3ab498c938f1ddd4c762d580fd0682040c012932b1dfe0dec9d2931d0e5e1ed435b8053025606b435ec6550d794e1e77884b71de94cae17c928a9877014c35986b70f8a1ed434d872f26560bf235ecef123b238da2d5c0fd0caa040c24c849f093a0f341a0802506da30ec9938eff1b5a3a4c75681ff0b860e2c3a287470f6a1c7c39786bd0602014c08085aa98770db407e86550206126424f849d079a0d0401293871dfe4c7461d810100a64ea49dd4c3b8bf60be43018533276630ea9c3c025264d4d7e329872b0e661f143b987410dda0e2c0c285bd0a0a16c207ec2f90caa040c24c849d068200942fd86570c0a03f49c3936126be3bfc34793b903fe377c02993bd1dde4edc7914ddf8cae04ac6ef8e37277f097416153bd85c20f3401286b70f6a4c1a9dcc655093212742fd86570c0a3a6c74993b7896e0b0c12e83fca6bf194c2db85d126bd4e1e07e86550206126424f849d079a0d04012865706da4c9c77f93871dde3a6416482c303fe38ec121825d02563c746fa5387868200940818655093a0f3424c849f264e3bfc1b686530cae0b8417e872b0e5e1f143da87410d6e0e1c1a6833d270e014c0808894a70f07fc6d2532786da194c2db85bb0b7a131628284c481fb0be41a08103004a173c77f837b264e4edc9d2872f0f6a1adc029812b01fa38ec9b0c65523b20b2477840fd86820be42e78eff06f64c9c9db802502064e9439787b50d6e014c07e810102561cac3e286a70cba19543298657270e4df40098041067a4d8451191d902494e961bd82f90caa12741e68025274a0b849dc53b783fe080c73253a586f64e92993c34105f2173c77f93b7277a00940818655093a0f3424c849f06820be42e78eff276e4eec1bd85fb0c0614cc9938c3aa77b0be42864c3b86f630ec262c301098a0e2a9ddc37b05f21adc3da872f2773143418053b786820be42e78eff06f617ec30185330caa040c24c849f093a0f3401282e105fa1cac39787c50f6a1d0435b838b070e0cf49da93278202014c1019326a76b16f43298657187e167c61c53a98d6e1ed439786b30f8a1d04012865505c24ab417e8515079a39a424b85c327514ece28a85ab1cd130e632b8c3b18714c760fc82031cd11aa600982e1069a010435586a90f6a1f1c397874326390d0608183411b33017402a80611b314e2e122856d1781366632a8db923b236629c3c2f90caa180c2fd86530cae173c299938723b238ec7258e2d0ada07329c3cf231e7215b49b0537d8caa36e48ec8e2e8b9f180c2fd86530b9d4d3e36b86f3269d4d8617c86030bf6194c32b938b1cf93c969c385b686834d8409a8103004a19541a0849d09320f3424f803726fa3c4c95483e71bea3c9403680b9013e1b0c3e286dd27664c5c79683711e4647640a78e3aa76737d40fe926b1cf14df69b0834105360cfc9be53b18d8647643e28e4b1b061b740a7537d8ca6195c44a40378caa126424f8135004a0dcc1b68f2323b212dc71d8f25018200dc719814e86834d840fe81350206009432a80530d6a1adc3e387b50dae1bcc363834126fa4d3c78992a91bea127403683cd07ce027c05c8f24a6fb0d049b081fd026a009402986b70f6a1b1c35987c50e821bf41588103275a4df4987c6550932127c32985b70b764ec428f930ea75b195424e83cd004a3c849d683e700da027c05c8f3ea763082432993770b6e16f41c5537d82064d840fe8135004a014c35b87b50d8e0a6c9d3816526f94ebe8ec82d89bf3144c6fc537b804a4dea9d6cf21255238129bcc13526f14df615886070bf6195c9a18f21255209b4702824510dd4d0e0128f318ca64df272dc2af03910d069b081fd026a009402986b50f8e1b5c3798341269e4d0c35987c50d360a6c79881c91cb6075c75a4e5b826a009402986b70f6a1cbc35987c50d364eac9c085071cb54eae012932aa6870d0417c936103fa04d401280530d6a1f1c37986d7269e39e42869342a69f0a6c0fe8135269d4e1e2dd851f0bc10d069b081fd026a009402986b30f8a1d0414d81030caa194c1a08f2d0b6e4e1c24c85bd1e464ea624f838aa7470cf444a45cf8b6e16ec2e7852e86834d840fe8135004a014c35b87b50e5e1ad43e386f30dae040c1a093a4a63b009432a82fd263a0e1a9b0c10327324d849d18205026a040c012865500a61adc3da872f0d8e3a649d48e972552378c24e806d079a0f9c04f80b91d394ea617093a5804a19549d253a7804a195473b92a91bc2127403683cd07ce027c05c8e7ea74b12741e682fca743081409a802500a61adc3da872f0caa3a6473293a51d2e4aa49d08de2a74b009432a82e10a2a0c0c1e6849ca747040c9cc8ea4a74312740368245273b0f343445399826a009432a86530932127c9cc93170b6e3a5c9ce85bd272a1cac39787c50f6a1d0435b838b00a607dc9b953998caa127409a939327364e649ce92a907ce399474e8de3273f02e4935c24524d54e7674b83731d314e6e0fb82011cd14e6609a802500a61adc3da872f272a3a5c9cbc655093a0f3409a92a91cca4de46f153958caa12741e680251d32) (ReplayFast.packedGroup 6 0x42c00180329b671adc3da872f27291cae09a81371df10d069a58dfc82071adc3da872f0d6a1f1c36b92ad2702040c77742fb8c0e17ec32b82fb05860b141348db306823b4c2e792a90e553b4e92f924d06ee1a3c9548f2686830dfc94c83409b670bec07e8db31e0a497c16286550ca63b4c46e856d1d213c161628ed792023b5a6d9c2fb059203f432e86550cb20dfc94c84cd1b6638b47408e95894a23526d9c2c91b660ac43298e951dfe3bd610f85b69d2b3b941bf86570586090c164865d0cb2133474a93529dcb0b141648e349d2b009410180fd0caa194c2528cfb19ea16946eecf0500a536ce09b812b1c8916ae0fd925485f70bec2d58ef101fa24046aeceff1dde1954329933111b9240632992e48b570bec07e86550c0e17ec32981350b5636cc24e84991aba127c6ee868f25520f9c13693651d2a24041228beb0b4e2f9a74ac02d0caa3ce49d893ac9bbb0be43474db38e5649347a283771e4d1cae32985b70ba23cd41ba8f228b5704d407e80250b56357499c80530d6e1ed439786c706024e949d385ab05f604d401280fd1aba4ce402986b70f6a1cbc3638301274a1acc3e286dd0caa126424f849d079a11cc01693791bf2476425b872b255237746c1814e8e5738e478b80c1029204446d943018caa12741e6802506024eb22d5c13505f616ac07e86550ca6195c3958e5b053630ac98a8c2e9cb73a7c07e86551a1319b4471472b81fa195432b848f1d4916ae32985b70ba239f474d820102ca4d0a084c1651cb6042217dc2fb0e560dc41b585ab1e591cae7728e7105f603f40128655093a12642d583cd093e4ce477f8ef50caa180c2fd865305f23a5428a85330e56342468287c50b321d041c54f118f8e1ce2772c2fb01fa3b941b8836b1aba3cb2772c13505f603f40128655093a0f346ae933900a61ad435b87c70f6a1b5c37987390e5e1b1c74a8ee5275a4e9c954937926da4e82772c655093a0f3407e8d5d026a009402986b70f6a1cbc74a86b30f8a1d0424c849f070e3c4c1a68db29d2b00941804d5d8caa195c9c9848f8536222217dc0fd004a0d0417d8ef91ce204dc777848f26723bfc02986b30d6a1f143e3869b0e724eac78a448f8ca616ec2828e9303f63c721a0c36f06d63c9a17dc2fb01fa3cfc99c92ab026a009402986550d6a1f1c39c80fd0cae3574247829b185e0d049aa8f1086830d041678ee4891f1ae43cf87710d6a1f1c39c813501fa3a9474f866d091e128474c8e9d06860c2c1a58e94a557195432b8f191e4219b4617829b1d2d3cfe09a80fd004a195432986570b9e16dc2dd85bd0a0a3cfc7408e6503fa0a6c0298c2f0d660c143e28c1f0e8211f41c54f3f826a080478ec02500a61acc3e2869b0066001492b4f15a6aa3a4a788c66d1e4d366633684909abb1acc3e2869b27550bee07e80250caa180c2fd865305f20db42e793390a660bec77c8e711dfe04dc28a80531a12341435986b70b321f143da87410e5e0e2c23e830085f70be42e7933906da009409a80530d6e1ed439783010d6e1ed439786b50f8e1ce42fd82f90c0614cc1b680fd05f64e046ae850d0a2a4d547324d5d8d6e1ed4397836d01fa17ec17c86030a660bec9c086b50f8e1ce47a28f2d1d120f3c1a1850b1e7e0d2c7a483231e210bee32a82e105f63c9c796866d1a110d061bf86590cba133407e86550cae3d147258ea5094a4cf2180c2f905fa0c04170850d1e59040e09a80fd001a0b84085829b1d3103f60818d990206196432986571aba3c5407e8dad058616ec129851f25560b6a07ecf151aba03f41a08eed1d5a4c5c9a392c926393c566ae8f1d01fa19540818499093a0d04016865d0cae4d8499682c50586097478a84b71b0603dc3f2812501fe1f6278ac65d0cb23c541f384d0a65b082407e8d5d1e3a4ddc1a092c9270935766ae932f265a4cbc78e80fd0caa040c24c849d0682197430385fb0cae4d8494c84b705860b1413483f5014638e478b8db3024a030408887d8a65f35742ca834125924cfa6aecf1d01fa19540818499093a0d0477f932f1aba49fc73e8eb903ea4c8a93fc6550cb2476493f4d5d82060d0432a849d09323c7499780fd093e0f340168e711dda3bc475693870d7a4aa48ec92871aba04ac7778def1d264c7419f806d02ca4d5c36186c90f8a1e7c36e86f7029203fc0e8532f8cba196432985cf26c20f9c2db85d109a13c7607e8341265e3b3c77f83711e3a36b475681f926393c761a081030caa127424c80fd265e3b3c77f837106fe0f3432e86590cae4ea416182c9048609746ef8df389a20f9c74b8df303fe3c729d4c34101fa4cbc7678eff06e24e16988931c9d9f0dfc32c865b0ca64c5c2db85bb1dda147c76785e0a65f0dfc0818341265e3bfc1b8933f253206b299fd33926394a6632a8499093a197430385fb0cb2195c16482c309a20b141f482689deb3bb495483e71bde3bd403681330172014c94c809ea65f0dfc07e81030cb2196c32985ab265e16dc2dd85e10a6a147499f81f51ced4cbe08183410b560dfc07e9323263a0dac7775323804a196432d86530cae0b0c2db85bb048616f42f085050a6a147499f932f1ced4c7607e81030caa12741a080251dda4aa41f38def1dea04cc05c93228b57195424e86530b9e0c142dd40fd8206195424e83cd09320d0401280fd0b56)))) (q (q (ReplayFast.packedGroup 6 0xb0c2dd8e8d0486141408493771cd249fc0fd8ebf026e3772084c6530b76195c16192b50c0617ec17c852f04a63aa207dc09d01fa0094756813501f63b1c10280530d6a1f1c36b86f30e723ad49b58e8c81f70274756813500e2042407d937682130274756813501fa00949cd8e6900a61ad43e386d70de63a3497e810881f7377c7464071813a196432d837f00e203ec2f0856501f70dc41b58dad1e5901ce14d8245177501c604e8071035a0dfc04e86590cb601c42ee84c501fa009432a865700e64d64354813500a61adc3da86c70a3a170c07d8c2d25320a6c972849c8a3b01c49ac802501fa0dfc04e86590cb6177403986a9026a014c35a87c70dae1acc3e2869b0a391aa632a86531dfe3a4c2e18c408a3b4c0c60f40fb8caa170c3368d1080e70dfc04e86590cb601c42ee80fd0d5101c6262837f013a01c46f3809d00e64a1c99140739d664c5c99180fb1d1901c61bf809d1bce131432a8071026a04cc3958eed24ca37ba038c4c506fe1ebc32980711ce207d4749816526f616ea038c37f098a1ebc2ca809d01fa009432a86590cb6194c32b81f700a61ad43e386d71b5a178429a8db3053630ac617810b001601cc038851d18521374311851726521e3228ec51d26f639da6d9c37f098a1ebc0fb8db29b5b194c2db47af8b2a027407e80250caa196432d86530cae3ab475981351d6a4c5c74692fd1cd24e6c0b28c2b185e4dec029856f0b6230a435a85e10c461f1c29a85170dae1e3408587c900e601c43d744c586fe027407e86550c0617ec32c865b0ca60be471a85dd098a36b492f85331c720bec73485151c774a9c68244c586fe027432c865b1c6a177407e80250caa1aa471d81350e563bfc24e84990b8638e41e6849f098938ee71a80fd013a0dfc32c865b0bba1aa432a8e3b1dfe170c46f4e3b9c6a4d6401280530d6a1f1c36b86b30f8a1d0434d80fd013a0dfc32c865b0bba1aa471d829b183d38ee32a8ea50b8634441c5866d093e126474f4e398b860bea71ac37f1be7027432c865b0ca616dc96f85ba9bcf196432d86531e49342e04e80250ca6342c98c80530d661ad43e287c70d361b5c60f829b1ce23c7428285ba9bbf009404e931900a61adc3da872f0d6a1f1c36b86b30f8a1a6c07e92fd02160034001806d05fa00c49a68de69a1702746858ddf273607d47384ddf9a1636ce01280530d661f1437e86531cca4b0478e4d0b813a3a32620ceef0ada342a60fc0fd004a3b4a354c6550ca6195c97e8ec7185630bc2cc8c2c86830be474f8e991bc60b8478783d70d9a1cd417e42fb8caa194c6888d0b0b4a341a07dc1fb1cd1027607e86550ca6082417d809d01f60d049b193770d1e3bfc47185a711b91a3e07e8688868303ec17c83731e46240434740fb86da0dc41b5926d1e59027617d809d01f604d46ef82c926c21caa07dc09d05f6082407e865d0caa194c32b80fb06820b24161824304ba4ddc92f86a911ba04942b688131c7604446da46a99c5e378c05a806d253604446d2434181f6027417d820901fa00949bb931100a61adc3da86c71aba4c3c1a086898caa195c24743418caa3a946848e928207195432b829b0cda30ba07dc09d05f603f432a865705f203ec15882c3058a090c12e8ed724be0d0403681031e2a12749dc83cd03fe1a22081c2f90bf61814239840102050d0607d82fb0cae0b0c12e80fd004a378c0ff8df500a63cfc78886b482071954329806d07ae332466785a90d1103ee04e80fd004a03ec9ac80530d6a1f1c39c92971b66027471a80fb8412009432985b70b7624049b985051de24abc0fe92ba813b0bec07e86550cae027409a81331bbe0b243958def093a0fd44448eed1b623bbc07d86a8813b0dfc17d865d0caa196432b810305620b24161824304ba307c04e8ecf24be0d0424e8499079a37ca1a0c0251d3e0d040ff929c813b307c08182fb0cae0b0c12e8243058a0b24158837f01fa197432a865908e602742668eff262e3a5471c4c1f82060bec32b82c304ba19542fd860505f23c5c60f8edd18823c1624e8499084a0ff276ec2c525563b7260fc1031e2e0be417d86570586097412182c505920ac41bf80fd0cba19542fd86590ca61814239809d099a100477f8c1f0b6e087446e81c31071040e17d80fd004a040c98880530d661adc3e287b50dfa1d043638f051e323574987c0fd0caa195c94c849d091e4b961e680251d2e0fd41f38de31d3a01b405c809ea533195432986571d3e3d1414d93331e4d3c6698b930f1e313c1608180fd0caa194c32b92991c6a3c1294cc2fb01fa195432b93171dda123c74b410381fa0094081929926b2014c35a87c70e724a5c6d9c6b70f6a1cbc35a87c70e721b5c07e80250caa4ab424e83cd05fa36cc006936ea55b03f47a28e9f1e7e3c9a94cd2ab25323be2955c0250caa127424c83cd093e4c9a94cce9f27063c9a081c0fd004a040c9ac80530d6a1f1c39c8e35252f3a4c77f8f3f1ddd38d607e86550cae2224471866d2605040e1bf80fd0cba195432d81031b620d9477782b5869a2282081c6530b76141407e80250caa195c44488e302060ad40294341804a0d04722409d804a3a440ff80530d6e1ed43638deb013a02d471a4f3f85c24d5278bc2c51d213c566208e9e983f195432b8c2f184a11f460f4f059d263bfc94b8eee9da7) (ReplayFast.packedGroup 6 0x195432c86530cae0c0424c849d07d213440d985130ada30dc69e8e770a0e3a12289c5fb0c0614cc32a86530cae3a247908f490a1630a461b833d071a3042180c29b0ca6195c180856d187e19b49c843018bf6180c2998f211e8a112c0d98300891f13342478f38898b4ed461e448f8caa195c14d8103184a129472543018caa195c14d810318523a242858f48839b00dc32a86030bf6194c32b8d651ae235ec6c7829b0ada30ac8ee92a90a6607346bb410b853a00dc329810b0b9e16ec9548301091e3562180c3050601123e01b86550cae47742478d708603034c30385fb015606bc132429d806e359c0d78e90821304240fe81fb1ce104260848e928217196416b8653043e06c4027d2f50b6500de0278513060200dc7058e0f006e0a74023804d009e194c32b84c51c1a0b0c121928302150a76027829d0a27195c1618253006e384a14ec29d00be0174027803725ce381a14ec29d009e00dc70581f525a6383a14ec301009e00dc70d8e0b053a0dd41b58e2124fe387214ec037009e009432b80530d6e38343da86e9053a0b0a180c04f006e4b4a027c0371c2a013c26240fb86023812027c0370a2603ec289804f0d111a3e2b285e08d134e6c01b86551c1e3864705805f0d1212741fa83e71bb6387c09c939e8d1300dc70681651c1e017c012865300e238849a0937b2719147625c83fc8a27013c01b86550ca6383c70d81f72656379c2dd8505271e04bc03891d91c0d013e02784c5806e4aca180c56d1bc5013e48080371c3a013c480803704af197432a865b1b2a0d9415a8e1a82130804732404f806e385448080371c3a00dc084804f01f74c5c70c404f8ca6240402785bb0a0a03ec0fe803712e6009432e865b0cae382c70d836506d60cf444188b3056e4d12084c6531202013c2db85bd0b76141407d81fd006e00941b692ab00e2014c35986b70f8a1ed43a0872f26fe388207ed2790d3503ee01b8e0c80e304f47104037806e1c14038803700ba3b92038c03700aa01c46d8409d9ce23bfc32a86030bf6194c2998eed0a2a3412038c6550cae03f4247803700aa36c401b805500ba01849be80711cb63a92038c03700e224043824071806e013e03080551b7100de04e8037035a00dc07d8071013a194c32b82c30b7616dc12185bd009e37cc0c5805124fe04240858f031d01042e01291fe82133ad41ba8ebe809f3a6c74c837524fe3a7a01bc0fb013a03f432a86590ca6195c0848037249a042c027829b185630bc2d38256809f03ec9648037821203ec01b93170d1e3bb41b98eee806f0c0407d804f00e200940168655006e131499d8ef91dda127435e91d907ea0f9c1e68def1b0601b49ab86c30f8a1a6c01780190d511316180809d0caa19649d785130cae195407e81090536027432c8e81098a2eec12282d51bfa0a24052451382120a6c32b80fd0caa30bc07d8481184a3c0c04e8659098a2eec12282d902b2029498544c58c0e17ec96d403781f60dcc77780fb06f20dcc01b8f26868307645554301821203ec038809d01fa195430385fb0cae3bc46f3829b1cfa0c0479183751bf2144c122826d17750c0607d807106e63c8a084c0fb013a195432c8109249a042c1808377275e3c9a180c6550cb2095e9d78f44821703ec0388f3906ee3c8a084c0fb1d263a641ba93991d3d03ee04e8109035a04243298657058616ec0c586530212027403880fb021607cc12b83010b6e16f4012927f1d0204dc92843019bce39f212bc0fb021607cc08486570586090c012865324aa1b943e286fd2506085a085c1090cae0b0c12182b100e20094085931704ba4ee41a08e96821703ec04e807102123a6c95a86530b76141432b82c30486009430185fb1cca49fc29792871bba236c949410981fa0c0408486891ab9042618080710212009407d809d268e014c35c879f0ee21adc3da86c701fa195432c865b1d4a3a4c74d8e9102163a5c12b849d253219b418985d91d46170468842579d4a03f41e692e51b324a62085c10b00e23a6c74983011d4a042401280fb013a4d1c02986b90f3e1dc435a87c70e721b5c07e86550cb2095c16c91d91bf64ab406a871b1b31095e32a824304ae4dd46f1849d00da4e72180c071021203ec04e810b268e194c180868f0b764c5c28292bd1dd90c0632985bb262e141495e8e96821701c408480fb01fa009428e933900a61acc35a86b70f8a1f1c3da869b0dfa1b5c39c86e9060213140858ef11dda3bfc777935505be1aa61848ee8821703f499c86550ca6195c14d8c2b02163524744410b80e2042407e829b0216000c32b8655185e009492a8f09005e090c35d80af014a4dc2262c30100e20424012851d2672014c35987c50d361aa42628ef08d77167c10b46a98a3a03f432a8ea52742342494c430180e20424012851d2672014c35b87b50dd20c04354829b1ce24cd477f46a981fa195432b888886033994038851d0212009499c80530d661f1437e80fb271217ec30182f90a6603f432a86530602145471d82fa860303f404e80710d52009402986b70f6a1b1c39786b30f8a1a6c07d830125223d1435d831f1e911aa62fd860305f214cc32a86590cb6194c73e85dd1e72145471d8d068a3b01c40848d0a898b3bb418492c71dd1042609a812b0d7a1caa07dc09d01f606b407d8071013a3ae401286530cae)) (q (ReplayFast.packedGroup 6 0x4e6c084805323b238741b5806700e238942ee85c31c2638947058029006e356430185fb035206d4704852b1c4605742848d4324ae0adc61c40719c1638549cd8655093212741e6849f1c1e476470e806706d600dc6ac80291c2a196416a81a91c12057403881391bb64aa41bb8e1880e309b46ca4053814201cc0298e0b1c4200dc6ac85f30c0617ec32c865b0c0a0b540d483211c12385c280832b036a387c711831509da38641fb852f0a160f3c66d40539c2a382c9cd8e1d1c2a01c470780291c42014c35987c50dfa019c01b8d590cb20b5410b85c5036a388a050c0730caa196432d80a11dde39c47568109027e0cfc77f92c90602476435e85dd00ce0e2c1a08ec887173bfc73886030bf604cc6f792a90a663bb471c8515020230e21a0c0371ae206a472c815d03ea00a492b850925b90c06180833f827e39c475680371ae20cfc35e83411cb206a476443418caa12741e68499093e019c1b581f5005205741a081331bde4aa4776837785c24d7c17e434182ba019c1b581f500523cc219fce710e563be41ba844b1d9200dc6b885f30c06196c0d4833f06423ba42808e591d5a00dc6b886550cb63a4c0f581d515de13b496e433f9d5a00dc6b881a903ea00a47788ead00ce396401b8d711d26075410a85c525b90c0601b8d711df2112c18081b51d910c0677f8ead0c0617ec32c865b0bb214ac77e85c105f50ad62e2838a853b00dc32986571ace35fc14d856d25b1040e01b8d6723ba040c6c3426d83c60164929425783aa2aaa0e6c56d1e8906160148184814301cc9cd8135014239e474c802902ca0a6c0e692a280a7019c1b78052839b3a6475a80371af6197432a865b0cae07b46da81d900b22aac0e48ab90de61f1c35a8053090e3c9c8ec8f2306ca0db45528f1306a23672050c0730caa028408491d9039a09b414d8073273604d432a865b0ca6195c0f6829d04ae076402c8aab105a2acc225833f1d02014c0b29308853b00dc32a865723ba0d046a8426d853619548ec86571d7e112c44441cd8caa47649cd81351d1a399474f802906ea112c96780371ace03a432a91d91d3e369402c80530d661ad435c87c50f8e1e7c35386d70ee207340ad849f0986123474e83cf062a3a5a0e6c059021a041c0d4800319fa00fa085c6b900a5028603980a11cca0a6c7348e651cfa197432d865703da0d946d0834d03b22a92050c0730142042c32a849d079a126424f847300524e6c32e865b0ca6195c0f6836504da0a6c0e68eb91b7207645598aab067a2a920e6c029026a0dac14e8da900ce014c9bc86b71b261ed40e6850e853b0dac014813500b60d341ff426d8caa12741e6939b026a3a346d28e9b00b20dac02993970d6e3a5c3da81cd85c24c1a085c65d0caa196c32b81ed06ca042c14d8257039a3ae479a81d908962aaa12bc65b03da195432b8da91b76112c5558cfd03524b3a0e6c6550cae0d345528c0b03b2112c75f410b8cb607b432a86070bf6195c7468da51d3e3a6c225834d157e302c6328cfd056606a41328bc4821301cc95140fb884a1342050d39b026a00dc6b28d7f1ace35ac014806706d60a6c0b280530d6a1f1c37981c903b2354204ec43f09a101ce30185fb0ca6195c03980a1256604d4099872b1dde39c47498eff1bde4aa42b685331dda027428a8101186d028607d8e15027201c40508dda81f704d4099872b1bde028695485ce80e700dc08581cd2566095c03982b50c0e17ec13681090caa194c32b829b01f639e46fa8f2d00520594036824517862f0433685a51e4e062424e86ed079a1dcc36580a081f70a6c30385fb04da1954329865706020a7461580fb0ada0914744429d85360a74180865506ee12741e683e7091e3a246f08e7f269e009c03687c71cda1b14167809f016e38b2247c245035e37aa1bbc44b26d2091474043018536195c4374073806e01cc15ac3771ae101ce2fd81cd0c0614cc12b92b30c0e042c1368657053601cc73c8df51e5a14341228bbe80e7095c0e692b3021601cc32a85fb0c0a3c1214ec0370ca6195c6b28d572716363a039c30100e5095e0e692b30c0e17ec085826d021200dc32a8d671d2639946f18ea5005201b41228257093a0f3405086c90f3e1bac0d28e5302ba060a12bc6551d3e4d6c3368bea839b181c2fd810b04da197432d8901053a25cc70a8e1b1c16376c70e8245039a095a14ec10b0caa194c14e85cf0b760ad4182849c856b240430385fb04da197432a865b06ca123c777935d1de20ad46d8448f8caa194c32b829b10de222444a888326d20cf41228e7886ef06bc76440738c0e17ec13680370caa195c6b28d571ae24774039429d9202181c2fd826d0cba195432d86531d263a647328de3048a21f443b81cd86ca0cf4438410b853a042c95981cd0b660a7408592b30a264aa40e6810906ee3bbc9ae8eff0ada0c5477c8e370cba195432c8653099a3bc42528cf486ef4aa4959829b091e0ddc793866d062a3caa1bbc29b25520be404b86550ca6195c1bb856d112630ac225934f1c8a1f1c35a805300ca0c546fc448fa5524d9c18a8f450cba19642474513839a144c2d9c0d30c0e17ec16782650149144e2fd86030a66073432985131dde39c47768eff0a2a15b448145138bf6180c29986570536144c73c8f131e5a14544484513853617ec30185330cba) (q (ReplayFast.packedGroup 6 0x379e2ab84fa848308b41204de3858e0a7a6f0c67f043e17626efc2f31bbb0e8c1e34ddb85e60f2a6ddc28901f136e634084c69b6719f43354db1807203e26d6c67d072613426d4c3a30789140617a85009b4318e405182669b3b1a046ccc6170cd5365627285769b27055c16b4d8f8ef212a26c5c6390146108c1fd4d8785e6481219dc0390675360e919876a9aff19fc10f82da9af71ad43a14d778f7219026b8c67f0cd535be3bc877b0e961eec1da85e50c8135ae1d284549acf021c1e24d6582f608f26b0c431098d357627284fc9ab308b414f46a9886e1aa26abc7bb0f2d354610c82d486ab0e041aa4d499a1e1daa69ec13f05ad343e3dd86409a17135c2ba4d098d0219aa682c46f024933f623084588dbf051c36f803e99b71a343964c6585c2310617f8c3f81fa00ca61ed28d0d4d30e600c82bd80be00ca136d2d504da0af2094c469025130de07e8030985b0e9c22a4c2b8b220d9a267c4e70b6d13262678663099100be097802e98530e9c22e849308a91ec62c087b08a4b14941b78379233d14968d3836d2341148629085250c1d3096274860e983f11b43354c1183fa49da606c2d10cd5302e3928bc38ed6113a5e0c24301492efe115823c94e3004c1a88a6b80622406978804091b7160c2bd489389ca13ea438c5d50ba619aa3e6c0550f93004c01847c788d619aa3e2c5b90b6e1ef6273857a8f6b107c1d187168f670b7417e46df8d1a1b7a3d8c4e50af51ebe36086aa8f5b139c29747ab8afe15ea3d0c01302221e7e095802e8f330d440204793877e02423c8c4a702911e3e34f931e8f1b198416d478b8762020a3c3c0330f0b49a42d5477f802e00ca3bec2dd05fd1dd61c985e08ee70bc42c6920f09f51dc637685ee8edf38040184765816a00ba342c1d903e64a8400286848ec70b3433547618df612a23adc08d0eb302443a8c46d02491d1e0fa873f80b200740f192a084d709ac053473d830e4974351803284d718e4132426384c618041354739a5720bfa37bc6f7261a0af239bce0100651a160f98684874300a492b439f873e0e82397c02b251d1cae03083868e5318448f24033804a00ca01ac025006900c60128030830700a40c142ff80560bfa17ec02b05f90c0e0158302831300a40c441878052061a04fc027013d0ffe30883fe8e4b1ef43d847218f7a1d6238ac7bd0e291b463de86d08e3f1ef43c2471d8f921cf238dc7b50ec11b063da86c08e1f1f149a446838f8a1a0a383c7c50e6d1c16390870e8da71c8436946fb8efe1df2379c77f0edd1bb63bf875a8dd71dfc3a846e98efe1cfa373c7ab0f311b963d5878e8dc71eac3c3468b8f9a1a2a36bc7cd0f251b563e6878a8d971c7c3c846c98e3e1dd2363c71f0ec91b1638f87468d871c7c39446bd8ee61e82114c79f04511aee3cf87708d731e7c3b146b78f3e1b8a343c7c70d0d1ad63e387248bdf1ecc2f7468b8f5a17ba114c7070451081e37d820680231a2c00846878d0e0042341c683002100be02e8025005d16ae01485aa891f04ac24746b38c5e4912354c6772435194630886508d1318448f644fd8c2613f2120c617048119263088648878b18541e2457b8ca615ea22bc65508ad116632a845888ab195422a44fb8c2613ea281c6130a0513fe30984fe8a03184c28043cb8c2a0f2a1e3c615078d0f0e30a83c2879318541e445798ca615e22bec6530af915de3298576847f185c11f423d8c2e08f2325c6110c95193e308864e8c9b184432642a18cae0a8214fc657053d116e32a845a8c0b033c72445f38c5e48722e7c61723e900de01b8d7a8b6700dc6bb4533806e35aa289c0371b15143e06081488a1b0354052402fa5f600ba262c0cb0149123e035810f0209121e2c881ea87ff10ac318864887170e2c088810f1fe10e2e805811520c90dde0fb8063041d0d0694f86f2867f034c05243018972056a17dc49909360e9c22c429d8b0a07b2136c7730e39095e33182d48143014c32b80a10585042623e8ade814309b402985fb0c0e042413482c90cba180c09280a112e6095c95485cf0a66497c10f86550ca60a7417d865301fe29cc5358a7085f7194c32b84c484af25cc32a86030bf6194c10f81a50366013c295925f04ae112c14ecd0f05f6167c68242579d023a7c6dd8e5f1e8607ec0ee85090dcd028602985fb0c0e042413482c90cba180c09280a12552173c299925f256615b47328e2f1b4a3a5c08885151035028632e80530592195c32c865b0142381c7108e0d2566365448083651c3a1334252834d181a070c10c8ac08143014c1648653014238bc2b68ef524bd028632e81250caa195c050844b102622240888da50386086441c40a18ca63a7c05082571b7509b6084807084af16dc088821d24e620120e6c7c50da904261628052820701640f1801d007d02860e68e9e80e300dc6b7404f8ca6013a029c03700a601c46ac819d1c2501c602980370142014c32c810900e2067416a407184da0a6c084807100a600dc081829d04ae06446b74257806e35ac32a865b0cae35840f58256853b00dc8f38de6820700dc6b58d7b0caa196432d8d8f020647642ee829c84db014c01b8d67033a3a42084c053033200dc0cb8d6e814335c40ce8ec880e3196416c807100a501ce18283fc80e319640cb82d680a7195432c865b00e6028470a8e1b1c1e) (ReplayFast.packedGroup 6 0x3cd443782cf1da6202a76bc21d1e413b4e13f8ed6859f4194769888b02d60b3c03a823b10a2088c11b87050f86475c14487e4859f048409382cf21db19a40f650cf854e433a86dc3a30c6a01ca86ac33d1fe1433e13f82ab10a14336232841d1b51432e15991cca17b188430e887aa16f0e441b2506189ae13c278ecf1d216e044408a9060a16f3c747f2810f201142ce1618052a0cb11a40ab8124a0b30cf422750518826411e1cd83b49e63117c7985033a066411c3ef807f0fd5411e03d807910ad40ce3ec880700fa203a803d0451fb604448234f498c5a48927a2c39908120ed279acf3511313d0e316809b081201ec1ee921507693cfe15388469e73135c0e1833d0ae91d663ac81209e6b09fc7784f31874a1162769c1e903de0b3c767c6690249202605282891d9e3b4c40480ad014a10bc7934f2d812e092a795c21903d13c9e15488209e4b22c41ca833d0702434a790c58b03d93c7680090af0232414278cc34d11593c260098c6586e6319243ac6691df120264048ed31d9e21d433482a71df2201234bc6970c7d3bfe15388049df308640f64ef589ae14f42784e1582ee07ba43ac2a91d9d20260528809085a02b2404c0ad1e46202443a48778c423c9a43acecf1da60aa440948099da63b3c052809710121a040ac84cb08e63bd41548621044e2094159923b0d231a443e8480990ea3b4c7678877012e02b46d4850d0552202440b880f082238541588ef89c2b18841138f2690ef02b443a8da91da63b3c77f8e150cb20b0c17d8877102e203c4128411056611dc8ca48778cc219fc3e2857901fe3c747848f1911e223b415988769e33198478c82b31e413bfe4048eff01fe3c7270ac0ad1b52029404b82891c293c7679290589c2b385478e82270552188440784111e4f092c32086978d2e1f0a792d0b70232401a43ac2c310e93c76154881690eb3c7433088749e3b131405280cf05ad3c5615482a5100d3bd6154880890eb02b479188751dea1a0446a4ef59da63b3c77a8f150d02205a78ac0ff0cfe1a0447687c511e215e4159887711d53bd6340887890ef16648674875814a13140678075015a3c8c7698ecf1e2a022477a880910ea21dc07f839b08220ed43a487671e42114623b84509deb127c7918f1d1e1e3bd440990cb21da04448194f23874e116278ecf1d0566209407f8f218cfe231c3e284110af2436c86a90bd0ada244278ecf1901fe203c2088ef89e33127c02990cb2166128c17d90cc9e2b127c0298ed31d9e02b404983a308b23c54427885b100e03fc43682fb056611dc8664f15854a3b3a77ac2b311c53b4e7818ef5014a3b4c05692291d9e054c6828efd0242049403a808508c63c5478bc2a5109d3c561138621054a215c42a885d10b60e6c20883b50e921a2c78a84d30af6219278ac33d228e0a5c86a4f13914a104444f4f0f916e104446a4f09917e10444754f0582a60b5a781c669024a13140934eff90ea104443c4efd88d205540924ef9a18a44ec14d91649deb02947678153014a3b4c0568121024a021406786631dda3bc615288689d9f02940568ecf10163b4c77880cf098a3bd444c8eed0cc6049277acecf1016029477884c500ea02b4914888510de1884092846308d22224445839b08224902778c0a51d9e202c777c15302413bb6318864c9da7034406b81209d9f21bc05280ad012e3b4c21788990c423ba4767840301a2035c32087b70e223bb470a824a9ddb0884111823f10a13b3e7698ecf1dd3198432c86630cfe1a0444b889d05f61f1444584570af2222444a8ee588ee16648c84edd8e4a1f42767ced31d9e0abc717882e9d9f3b7405680a51da610bc44c8159098a0b244458ecf082222141d183c50cd207b4157882e9dbb3b4c16b80ad014a3b4c217889902b213144458ecf082222141d183c50e2e095c441821f0432225c1ca882f070200f4815442f8c6210bc33d864c9da73b4c76bc2ad10a13b4e14280a49d9f41fc862811520593b26100813d257d3b1e31186708f971f2c3db4ebf89ae474275cc4f51d6b473c31f4eb389ae13ca756c34d06963fb2754cd570ae53a962e48c378d261efa2f3c2e106e630dc17e424f9fea02e47ed4247848e179c1274ea38c62488274fc013069a010274ec44b06851abe0ec803f0d5e072274dc52703193a6636c86ad00813a5e099806d02091e2e010878a9d2b01840184e9388c6049a748c3b108353a36343869c868307cc10783410391072e0f9815f03aa072a744c37b0a0e0bfa742c2b1053d3a0637987d50eda1b9c2cc85711cff178c3374e7d85ae047c3354e79858239de117829e9ce30d2c2544e699cb211f43a491c70cdd39965a882ab157106ce0d980f69a7b0ac469e4e5f9c72101423e8e5905621d2c16b8779027e12aa72dc4d509e139661cc84050769394e28c86d50f0138e61cc8e389c9713549584e49880a11f49658e45895638ee37d87d49c73101496583b51c6f1d343e84e358cf638be10c82da9c5b0a2c344423d82ee08f2712c283047d388e2328d089c4311941e14e1f8cee192a70ec5990ce138661e18e178c1213ea70ac2b105ad384e1d283c29c1f19ec3354e0b8afe19aa704c4ef1c0f1c7c3cb4e058cee19aa6fec5870bc137ee3dc92349bf308b41514df58e961e0c27785e9076537ce1cc8def8e960eca6f5c3a50791))))) (q (q (q (ReplayFast.packedGroup 6 0x3c5a6b5c45f1ad54c5e1b59316a2cb119c8b24441851a11029a5c5371cb530b62318c2c8087015402147298cf21ca26cac5811b29486e042921a885f0a3421750b38cae42ca9a4c5150e5d4d1e30682a2a68b19a43308d60a6870e0425453418862134299fc22f04c94cf603e8f449c5b159c71651db8612476c85184c4a67735248df5339883e0f0a99ac3c30bfe1922999c551266318bc8b543f9885a0fe26abcd570c813106305852e895f04fc257402f81760054017472f98821cba0c4c1650311308e52882a918454cbe1728eb2a65b0ab41578a8ca65711941e253278ffa1fac20387eca64718a430f86251a894bce00992f287df0fbc24e531d82ba08040c15319819a023a8e4c61b239219ba98bc2df06960d0a98ac2a305854c4601184ed05d90986296852904c218d40564e5389aa396c2cf8e529af70d4400f805b06da0b746bd87b30e5a4adc35a874505d6104c1c34d7b86a2007c02d8409081a0bac6bd8386a61f1024206840f195549ce30e84d524e618fa947c515251d4c3623583c8a61717dc2f88400a6130e6c1d94def873637ba983c6990cdd4c0e22384948dbf015c36f526ba32246042b6913c827304e493552fd88c20d923b7c76f0dc14bd62368da8a5e3006c08a80828f5f006c02b87aea5df30dc2e352e782ba060a972c59f0a2d4b7e30f8640a5bb30dc970490b83f6242a96dc7cb25c14b661a7834281434a541074037814200da969c68b0f6d4b3e27184fca4d7080493545318cfe49b2296c5310bfa14b23d7c1190f5d4b2630d866ea58f0b841a152c188be19aa95cc6fb09551ebe02087af01053106007800518814ace26a84ee99b7336c02052b18c6609e44434213a64a084a957c6b505d54ab629784cf0a613db67dd80b71ed94aae33987618ec21f52953c46302454a6e94d9212a54711bc0ad529f88c619aa90ad21507654a76271852ea5371d543bb529987324a5c90a9212a52f01f472c472f8e5e0612949ca4d0816296a948c15d251f080c0c252878122023423683c28d5f1c9c39d400b89ce15f2001c29b03b24a1c082800300161aba943c6db0db21be435692ef000a00fa357c1f30d5d4a0e06580a6831307ec0c445df85ee0efc19c45db8bb619842ef527784ea0b5a51ed27724fe249c03e8a3ca4ff01e403f898ea4ef2564501807b16d949ce3dc878309dd49b632b866aa4cb187431e525f8746495e31c860ea4ab0c1c19b5251886e1c5a926c5eb046d491626b84eea48311a4266521b84e648e2907c477241e17a42f2857124b619ba907c4771d02412a8ffc61b0c7947ce2f483af09e545ae1458886a2cf138c8b350a38c720fda704c4d71c1215c2825c477089d401e2cb84dd0ae13d0e2c881ec9e6b0b54776c2090b911e9e38f87a69dd318bc443c67b0c9522160d982cf043207b433082c305a921be41581b282fb163c0be81ee905708640bb81e8888319ec21d864c836720ac0d98899059e21bc774882f058611044459065055e202a220c89d055e202c16b813f02a61f948eb84170f821bec255847308ee110225fd13f206207648ac41b390560b3c33d81b3243618c4317920f246647cc4438891113a488444a85bb0b4a4642220d0c7111110ce3a4875507b906ce33d886f059e202483291ff1016221c0d984330882221404787e5073201ec04d8f43208a412c8038473089612fc22b888883670b3c33d91ff110e21bc40486890c9a18bc91988910b760b0c44e88950b4a428c04d87e502b206cc169482b859e20244158eed0d02419479a91ff054e20d4920864d246645ac4215241900a10cc220808f10661f741cc807b01363d0c822904b200e11cc22584bf08ae20e28b5c5690c5e20fc2dd82c310961694159916aa46717f431790c0a44b01ec7a24f359e6a3cfa776cf351dda3cfa8b3c54709f5425e23181249ddb0b3c33d90971dda0a9c41a4eed88563bb284bcef5212e11cc91090c788c6115a84bcef510560f34167867b10120b0c24d82d702a6431c8b382b30536200404d9096a443488446a847d11c5488623a848511e1487604d909ea437159c3254ef5854e3bd2907c5ff240b126c22d482b854e20aa8ffc4271dd93cd61538f34a16f119c85b51f582b203ca8f6c15905b5479e8e38670a2cb160c8b251e58bde477637583b2a3431bac2f7519f8b0e19aa8cac1530249436e19e91bea187087c2f050c18af615f42bf85b8a163165433850038072154c2168305066d3cd6167882b1e6a400a844c42d07f5400e4198ef50c42419441d9003073646542318838a007104432087b90f821d2c37d90db076a0ecc09f80750962049c237883106a20d2c8144f3590560b3c4048f3523423cc441c87dd233e201407f90032182422404d8835074642c420e8e21218a02e47c18717064220c41a690c2a16320143ee883b02b6050c858519f824e022c8cf51a19e6a0aa440290cf810e049a79ac46d1deb0aa440242cf90120a2c79a90cf059e3bd413f919f854a20a28cac3970736116441c50b78b1242da8b2c38d06c9436e092812108c601d482388389deb086476b81ed03d216142c78ef504fe0a944334f1788620f0a77ac16b051209fc78b90db0f721e0c15288651dea217a78bc6211e2d436e320863f080614f429d87f511e6471420a88cb21b622ea769c17903d10b3e867882f0516) (ReplayFast.packedGroup 6 0x1d84964538787464ce28eac61b08ee0aaca4e93870b32483c964833d0fa2526c3dd91d512714e1e155847715920cf4a418e79230251442ca92c928921f3c2f49386a8a32a84271949b0a8e251c27f91d703221eeca28852aa93b0aac23b8b19158e0e0473c8a9f2936251420b920923ad526e236808708720f2a8b8d18122e20d3c81754998c6e062c27185490a55525e23694958b1a0d9aa49c2ab15e938162c38e04a9030cf4a2f9480a9234fec27d548f855620eaa46c3970785522e75292e0a9130e8c21083c2a90f167c29d85c69ae311b42c38d70a75b16349d654858c261634a17548388ee483c9f18b129d030e742428e81089d510e21d9442a90316642b885e30ce151fe2a88ee8a8fb01d4a3dc13f024551e623e923ea8ef13549a587810dc6471c36a87bf27324b941e793b0a8eb1dac3909212a8e7026ca38c28b213d51be1558af2a8db1c843b54c038c361884601546b8abe13eaa21c0870795281ea218a06951316247024a079512281aa30c65728c151a69f1847708fa0aac56f53c188ee4f02a33c48508ee335aa31cb93173e4f0c3dc8769237e518aa03d407150d51961578a0ca8c7107c5c254518c025142298c6150b1211ac2985461845e497aa2fc2b1054151762428cd0a8b7182c14f5459a65a282aa2bd1cf0c79515615589dea68b0e4c9a245438b0e138c2a184faa8a718d4307545188ee1f44a11544f85562b72861c67f218551361558a94a89748248ff54498ae2496c96453bba7760fda75aceb524894cee205933aa7c74f8c92d942ca88f49148eed1dd0f1151161cd8399199927a615689e8a8870aac15689eca81f1584a07544184462f1aa1fc2ad055e2a3a90fc61b270a11dc208921f0de61da429a87d50ef24fc633793f1095150f61558afea8772bcc1558b8c97672ecca1cc2ab163950de1558b1aa85f195c8e9539b873613742d2862327c650bc3cb87cf0e4a4e6c338543585920a7aa19c2ab13cd50c64f982ab141950be26e839b2827504c994542d8b4a188c337542b844635de9948d76a8530aac576542785ca37d2577c2ab15dd4cfe0c5933ea84b0e6c26b861b270a11dc3b586f30e4a1f5411094239d0a48eaa10c1db1a15507e1558b04a83b0aac57c539b85624e6aa0dcaa315d6026c4a5541988222fb2a0bc07b12c550562f885f50a51504e11082a2a82316542ed526386fe176a8f9ca7d055e27ea835d06b0f110eb617284d7046a47cc99783ad24c5503e10f85daa7bb0b949ee540d888638b2a05c2af13e9502623e866ea80f0abc50254058c6609e41325403855e280aa00c6d50f6d4b1626a861d25894ffe2088b96a7fb087c16a53fb8c160a8a9fcc63704d14f66271863727b14fd633b93f48ea7026c3a986d301894fde31a830507ed4fd6319856327e709f432553f186fe16542eb53318c3a4cc29f7cad705562dc29f6c37f0b2a17729f5c2ab13e14fa60ac84caa7cf18048b553e5880e104466853e389ba16942b853e1855627829efc2ab15a94f763cb879b0e3e1ba499781e706ad4f6e50382ab13d927a615589e8a67f18dc99f4a89855e2a229ecc18b0a5d41ae37583b8a0bb417483581111ff54f5e271854309f947ce32087b90f061d2c8f983b2a66314e431f454b8a964cc29eac21b0bc1337e68c840519bd4f4e1729202a7a310b41fb53cf8c6a14a29e6c60d053d4f2e2038a4aa793101c66953c7807202329e2c09b10ed4f0e4b191d71675481e25592070c794f0623e8cc69b1f1da46c753bd844608da9ddc6090a514b8e03e92e2a773028c1fc539f976a4e7c5ce53b78dae1e8a6b8c6570c2635c29cbc6eb0f11401e5b4939716e1355e30e8d57200d4ed630d84111a924e129d9c53b27324dc69b887d0a76314ec93253af8c1217f41fb53ad85e2459a9d5c63d076614d417184faa753167c29d924aa74f17b41da53a58a7a17229d0c7b90c7d4e5e9cb8b76a73f2e449078bb8a73b1ee432153918a8a138c9c8539b84420a7a9b2c21926c94e66311859f0cdd4e5e5b9920f16d54e561568a68a72711d494c4cbd855a29ca65accb519794e463178528996b167c65a538f8b32169465b538d88ee11f46434d0788ee341a9c5c07f00fa24c29c4c5990b4a2eaa9c3c76920954e161cd904aa43f0e6c825861b243d4e0610d9380a70737d43dc53818aca176a702c6111c09487e90f863ea6ff02b407b4e0f8c22383a9bed2070c854dee2cb8cbaa6ab166429e91c896974d545a55379843207c29bbc54909f94dd62cc924aa6e72ecc9658b7ea6e31eec970536f8b3e3b1a9b6c07d00fe24929b5c1790a05381e70384f0a6d3186c8e853678f7218f29b2c17903e14d8e30f8d0ea6c3154c296535f807203c29aec6eb1cb14d6e5a682a9141126262058988923b0a9448e53599c8e3d042528f36943b4d6415682a514394d665a282a914014d369ac82a5055a2862721d34d0942129c721535993f60aa459f5357827e0ac416c5355855a0a9451153538c36188459d4b83882210145c1534fa3fe470459d534d9c7e129479d4b4b96960aa4503400383ee000a608c13518214a8602c92a09ca714dc72952738a7249ca972c62325c93b260148ec88a1f01742874e698c4a39a2342c0590d094bc603592f0a41f1664907525f8c2a497a3ccc05b0f311dd633e877494e3016c5384f1788ca)) (q (ReplayFast.packedGroup 6 0x42a286dcb8512c62cec9cf92129acb0e648f24433873210ca008c011157b431c2318f2309351d3e8e586408d674a6c2544287a8da46fa008c0110e9e37e443240118d6600443a7828710b524e63bc87cf15791ace49c86b300221d3c2ad82870cf60ffc9f3949e8d671acc49cd4850cf60042359c6b30023004411692468d671d3c359855b0cf639e4a4083ff1bf24e7c49c839b1aca2d945c28b3b12c60cf4a544939a7ce24e26b2d39f1cf20e6c86d93e71ac9436e907833d164e253c5aa921f25a2484a6b2c95f17022cdca3a90da850f08b41438d64a72730dc8ff50078b32522a738c2b11ab124e65a98b6916e20cf4803474f89c21acc1188e710cf651ec958874f055624e45798ad7153e2c7423b83ff29022b9494c8944a45f48bc9844939855624e435982311ce219eca3d92b10e9e0ffca40939312762a5456e8ad1159e11dc19e839d295351d48df5393a5624fc419e94a915d62a8c9c9894aa9530e6c9588477241e4e143b5872127ce2a844a3921315cd4fc654c8af915be520c49f4abd8c4a11f49f84abb851635fa49cc6b3046239c4a3d874f0cf6521495883ff05562aec5498acd157e2af423b929912725206221828d0d1150f623e9398a83f0e7423a9212a7f70644297539b8aba45aa3a7d41f1ce24f9c33d94851cf24fec359947b287a0aac5608ad316022a6c11186270e9e2bb423190c708e6487c3e787d10e161d2c9cd8afd0c5e192c324828d0806250403e83b9046e0b8ca5c539b89ba52a4392474f8cf60e6c19e939b15fa18bc3258649051a100c4a0807d076a1d3c3a486e7238e5202a54c39708b14f9e2aa93e7054551ee2ae8e70a7631e8c8e38e850ce94eaea2f923aa43f1664313866ea367300c58c8ac707024822738c01109c3118c151860d08b1004600884e110b5355ea438c3727613526158933689c3004427088689a1f138ca5a44e1a366004442e886509c210446878d49067a52545db838116362e146ab8bad1bdf0c1427185470b6e4f3a6a4c41107362d945b0861b08ee1664a1c92c90a761f3c3e887d516ba1d2c3dd86fb09c60ed49d584ab00ea19a4a3d4d0f8b0e19fc42a833d243e21b2270c6b310ad137e03e905088f318d4a5640118022114e155884680230044155883885cf064c19b4011a3660434a5594b3055610441cd828f1cf252a46a4833d276a212455182230c42343c32087b90e964ca41d983b509be13843b582e700ee0044229844f0db211e40824d49855610446018b1d1a1e19043bd87b91ce237ba229c2ab073635242298b1ca97305ac27f54b789c613fa738c41108ee39c49da54b5860a4f3aa59c39b287a0aac5608b05067a186c97189411cf22a6c111939b15fa138c2a394b30ed61bcc38a8d0f0faa101c57083050c6a14bc9e781810b2a0934964809708e60fe2a59c33d089e11cc2428ae1085a0c1431a934707ed52c631b94aca7af161c9eb54af8b0e140aa56c3050a5d52ae35982ab106552a61cd841105562a4c5668ac7044618849da84771a1e19043e887b90cde15ac99454a7820a1b640085209a41219026a4c4111a9152961cd8452a9470e04a50c5990b8d352630d8d48a92b0cf49da4d499a9211461cd84509d533aa431f5489995a105c4cc53c58446188412451b385e24f12879d1b321e612948db548388fa4a629e2c46f29294946155894a8d670bcc3594e2588da433a70bcb9108162de257bcb7f12ba2cd457b8e05873a484a5c6c6210c3e2caa57bcb8d08ea2dfa359cf310d65213e2db85288d67213c359822d01163892359c84f08da1acc20183c30c12156c57b866109f51ace427846d0d6614d421b8af70786198470b46b38d6611b442794890cae3814928949f273e126421b855b236d4e7e99a8b9308ea2e1299ac47d08ee2de2928d34724a1213e23693870d664cd4a419443010e022c9cf949d0546517c117822110b21f7c9e2884ea1b72e045b08b8f21b62ebaa4fcb8716f62d645cc8b9f17363a0619e8e80a93b52444ab840f16f5525e16b81a305b1524620b840b12a54e7e5d88b9116c60cf49cf54838b1a157ca48544388da049aa1cc59923914cd62c38557292146be23b85a5067a46ba977c949081a2ba2933c33d16354756041926702911ace79886b29bcf161c6f34ec78b324b22359c2f30d66125c6c7c3a308da4ce2591c33d241d2bde21b855b26691ace359948f05e62bdc6c78b23283935c62369442964711b4591840307860f2c1d1808705562bac206894a964711b46b882ab163a2c8c5908acd29120e0419e8b1b15d535c623686570b0e35c26c7caf708da195c2c68d718556383c5914af785e650e42368af71ae2525c1558b2115f22b341c0833d16364e1c5754b1b88ea363c8df4af788da100c205841707860f2c1d1808713511ace17986b295934bbc8ff4ac58b4a3a1476346b3a3aa523c23686570d660aac5798af71cf2383c33d94891c0a2a642c68adf15ea189c55f847d0b3219bc1c087d5241a1bec29a84a908064cd2359d1d5291e11b423b8d7105562c6ca4b86b30b32483c19e8acb291239e455e8a930c4a0e74111866f0f9e1f44994872109ba484c56289390c5e1102359cac9163e0cf433d86b329052c6e1558b1b28a310dc71651d5a91e35c4236949723aa0aac5798af5157e16641c09451270e2b7aa28c47d0816) (q (ReplayFast.packedGroup 6 0x2a26033834092bb14f40ed49458e0e1a9a0edccc90f4a1e0c3ca906103b6526a3e9c2ab16e91e8e1558b9c8ee31884a15476d8c7a473c8304715882a101c4ce46e7867a4cea36fc589285d1a268eb864da4261d543db45638c5a088c2f7443ba72e4cba0bac175002210ec2a5cafb1bf20aac5ca44ada3ce1e8a21dc17508762bfc6fc82ab1731110608586bb091910ee91184e102ea125c2208df90aea193421d8ae105562dea21dce7909ae0e7424284ad16b2152c19e843b015242a2256c39d05562b0454d833d095a2f0a2a5ca8316b22dac19e82e5089e4f743b58d0b0e3e076c759444189c239e40ba865708de2a246fc857509ae19342208a8316f62e6c34484850b32076c2a5856288830aac5708a9b08822c02344cb7b173612142b187cf0f064ccc9a58b968c9b50a45c34575960a0aac5cf44418c4a0e7424284408ac72cbc5cf921f1735152e92d949a887711b421d44ad844618b4392444184464872146cf03239505d69118e790cf600440ba8df9050e2f64270849727820f84220828d02a60b5c15886730f9e1d2c3b484ad05562c245718a9d073a088c99484dd26662c1a256cb7d174646fc19e8b5b08de048c03a80871cb22db2220ce790cae02a422082ab15c62a74a39894288832df45d18b3112b20e7490987570dda1da43ea904b243e0cf45d28eed16b50f865778b88850f2c3c1558ba882eb39e433d801109c2125c1f08df915e20a1c23b8175095a0a340a982d70562152c3e7874b0aea0aac5638ae5153e18941ce822326521354588862f0882193456b84030ac515d65bf8b5f166a11b45b884050ac70b9498444ad88ee39e4054894508ee2cac2b1895c82eb39e41438477021a15d4057828d02a61a2415584ad02ea439c056909f025a1b7c8174689851a19ec0a982db04120b5c15884771cf212b455d87d2895b054c55d84ac8aeb39e42ba82ab0d1211dc3738a970c4e158a373c4770c4a158a344c67b0c22164c8d0846d24d915d673c8b2b08ee2f9c2b1c67b05162aec10f8563027e0b5434482b10806391433942879766135c143857505562bac5668aa3073a0cf4111862d242e46fa2bac4d7170a2a3c5b2833d237e1dac3b6871f0dce15d40ed8eb3265e0b8c6b88b76850f1c5414382ab15d62a8c4a5839d044618b43b89212850f2e145b2839d067a0a1c86d4af189c20f846fc84971cf219ec2378af1176611dc57b828d02a60b5c158854b0f9e2cd41558ae5153e18941ce8223265213549998b10966b48ac7244af7976611dc32b846f151239e4054895d128b0aac5728a9f28e625124aec4770cf62cac5d78b7f166a2bdc4ae86ed0e42103404d87d50ef642ac25484ab26e619bc2df813f056242b432382d695e3195c2378a8909c20f846fc84971cf219ec57884771dca0a340a982d705b60ac410484ad0fa60aac8c847d3965619cc3e9869325862a2c0ed933329594b0e2cc94b8895b0a3433d815305ae0ac423b84d71cf24cd415592c315ce2a842568625073a088c76e52c38b324b0c33a5335851a19ec0a982d7056211dc73c8b2b0ce64b0e3e78783296a4182772ce7901523b928c8d3330b624b0c8c8521d9dba487a772c65708de2a2423b8e7917ce0aac14593330b623b945738aa1243a251a8d0c4771cf22f9c15591090b320a2c99985b1232144265738aa1128e4a6456c4be788ee0a2c99985b1271246425eed1e120c12bc623784e107c237e424b871517ba2bc421dc4410bfe10ea5eec65708de2a24a5584d71cf22bc40a98be722120aac119823517b9442654781db276e1544a404be7851a19ec16d9109034e52025eecaeb15ba2a8c72c839d0c5a4682578ce7915e22f6e054947095e3506c1558b851676026c4b1471588ea4e7c1558aea8a974b2c9188bda895b4b2c9188bdc87c3138473c86571bf251f499a943b09ae2f9ca498eed27e211b425682ab157e2b7c54c86250446152c5789469285a1f3c3e887d50f064ca438a87210df60e5c1f0843b127d0f86111840d013609341f084a90a160d2c27744ad95022d5c2a58b8b285a4f8c2d287cf0faa1e0c3ca86fb2936076c55d8eb3027e0d2c25653f1a7e2054c55d53f1a9661d5c3a593f127632de45b48b571e0b10149e94eed88de2a225f3d47d266a39e45f387d10e42514433d8eed056252cc1468f0497cf487c5f34eeda8fa166499a867b0cea4ec43e887d30c021c8434994b3051a054c44382db0a6a3bb2a49d493171d4ec6a3e93350cf6166433a93b10fa21c84a59828d02a60b6c10494b98b9252d629a9480a96751f499a94b327e30aac9f88ad0a9672de45b48b2d244e255299ac10905564cd2a3ecaf905562e4a724cb7f16e23924a3e8e38a95b52b42cc85a527120aac58954ada936496c33a54ab976e0aac59053b7951e2eb429b859719924edca4d4e7f9cfe15ca90ac2e5242a484a703c4770b32517c33a4cc989ae17240eb81e11c0e526a5f3cbe719922f5c2cc8e77056219d25f3c625259619bc15885991cee2f9aa54c47708fa332a5ecc6250c4e2f62084c47702112cae3128627165510ee043843b0789527e23b847d1335526e26b8572a5871694961548588c61162a3dc2ab161551d6177949aa88f0edc9cb9244a7cf11d4255529b85ca4c249cb84f4a48f0b94a2351cb89320fea854cb9f165e2dec4ab809b090a) (ReplayFast.packedGroup 6 0x5cc236816d08060f14043890f082e1fe20b6c2a3021205cc0b681e705d208bc0868c0305562bcc58e8841153e11dc32087b70f82471c3aa86fb259248ec25584a905720aec032837102161adc0a38bb323661ed47028ae485d31834236845883cf05b40848175286d05ce08482a3045a1e8c0b9841127dd05ce151822f0f460424601810d051e05b427082ab15e62c744208ad7153e0e6c23b87710c82136426d87b90f6e1d2c3b491c726120ed4228923b05d201dc09a94a682db0a8c116886502130a8c117860d23ce0424270816d03ce48a40b9841705561f720b9c2ab06a6186c0b98a9908ee4d543208bb3154105ce30d864102e620e423b8bb310890d4e914846d09ae50744a58aa30c42475c3dc871d0f2a0d645908531043e2b3419e85710b2a107c2b285db07860dfc171835286b314f475a82e32671079e0b684e123ce0a8c11781e7082e10441558add12762b4454a815308ee42ac29e9371243d079e0b684e123ce135c151822f045a17e411082ab0c9a186c0f38a99073e11dc0a9868883cf135c30d877106b205cc0a990ab0736079a1cfca99152a4b8c49a435989ae186c3b8817303ce11dc1cd90a883cf2b4457a83ad0dbe2afa0b9c61b0c821edc8e387bf0d2614f42cc93551c0e4dd4a4585c70902120c41b82b9174d05b608491e7054608b40f3922902da105c3ef416d854608b411791e7021213840f3816d15022a3c53b847726aa0e7a0b6c10903ce48a427091e7054608bc116822106b205b40b9861b17860e7e1cf8bb310cd0e7e91491d70fbd05ce26b8b9327862edc3dc87c10a621e5437d8b65043e12a419e837f0ae21594a08416d89ae14f44ae934f172621ac59d87b90f82188499486fb0eda3ad4254816d02e60e041cf4359a4520d6423b885a86b30d6426b8b9316764f0c5db86210f721e54994821f0892342ca3181d722bd0d6626b853d12ba4d3c5c98b3b0f7218843ca93290eda1124a1041e7a3ce0a8c11681e7082e104453e8b7712a225740a98d7083cf13848f382a3045e08b42fc822103ce0d645408a8f14fa11dca129355067a2f621acc15309ae0d6430d895d173235c41cd93291bf50d6626b8b9316762ddc1cd862126521ee4583921d269d079e27091e709ae0a8c117822d04421c940f38a8114ee24cc23b91d726aa186c3dc8bb326522dcc1cd8b8e83cf479c27082a3045a088411784d70e4a25742fc8359024a198c23781e71aee11dc2f7833d129e39245b045ef88ee50942f791d712a1079e4ae8b69171e35240f3472596761884392435989c20a8c116810923ce08bc30085f90442183409f80a506b212ac3bd87770f76471c9d593c286b3135c2398401060a42f4392847712ba2da45c58b8f06b249ca392cb9316ee4f0c1cd92d28d132a8c9aa8ee48bdf1edc8e393aa8213479c151822f045a088430694850bde1a241558109215a135c563861b08ee4d5457c8aa1152e14c41ce8a930e4a0cf43b591be95f311dc30d87710c820e745d98ae6958f2bac1ce8ac682132b7c57c840b02111a262f782a30c1a52148f384d7045e08b41558b391722193423b93551c8a054c772909f16fe42aa326caff15b917be151822d0c1a52149cf85ef045e479c5c6817516be33243269355177211b459b90cf0d1119362368b3b219e19325afd39f171a385c5c9935517722e3a373c153160d17be151860d290a479c117822d0bf208840ba8b5f273e17bc5408a8f26aa1b9c36f8a8a8bdf4e7c5c684d7242e48ac4ae86e708de1b7c2f746e7971a1b9a6bbcb29164e0cf4a1246e789ae1b9c1cd8d768bdf2e345b98b3717021a241cd8153024617bc03a935ca4572e345c28b3b16ee0e64326932902a61ee4583863d243b14f45db521789ae2da45c98b7912ba0e645c785ef0dbe1bac9d851e7a3ce05d422951e7854608b40ba8868a39f101c66c51a1890a2f9a8c8c2e32919442620789bea1cf49cc5cb50dba5a20f72861c53d26e23b1a856c41708162ce4712893ca1572c1c56c50a992762b647248a94a13f2c1c5734ee5960e2a82724cbb323ad391630d8bb9221135c65838b7292bb16644ae4cc996be3894a484be78f6e471ca114bd995161b7c53d4bc3966e2ee65d986408d132e044af839d0d1119365c2896327860e743264bb38cfe1edc3e091c70df648ec25582b1027e4cda373cb670dce2d4a5d8c5c70902120c5d7c1f7174f019c92943ad8c821ee43a582e5075a0ee20f3ca8103ce47fc9ba87b9292637d41acc6df05ca2d5a0f3c61b0a6a14f45c786df043e2d5c17286410f721edc3c1871d238e4cbc33881e70b2a498c1ac4109a876186c155810915be4d5457a86410cfe087c3db87c1238e1bec965935709552e665838b8e97232b4454c8adf16ff0e643b84b718b120e3c8614b638cfe4ff25afc40b17062d9a59cc40b08222b3a59ac41f1b512bfe57c839b158f2a3c3b88aa28fa705ac90047a38f4605d40088b0d1bf22b1a3d1c1750fa62c0c6fc87a28fa71f4c57f4b0f8446189c3924aff82ea211a3e9c7d31bf20a8c11785f9044218340ba8aff055605d45d88b3909ae189ca428b91073611dc392876b0fa2113c703833d176a1b7c5b14b07851235fa57fc2ab17712bde172906b265d1f4e0ba8adb1bf21f4a36fc67f0dbd2bc61558b7c95df0aac5b64ac785562e9a55dd2e9070d)))) (q (q (ReplayFast.packedGroup 6 0x4314095814c82531b8495b90fa80d34a4409f92d1025201a405e8431260e321a39bcfcd08963f2a034c0572522046c09483ab093e01a439b813f25a2054437086c125e24c1c7b14737893e015c094801b023602ec3b78150825304fc3408465268204fc94892d10252046c3408e8500261e7c39b812b0262416a39bc68100ae4a4408d8129027e4b447428013093e053439b86e08f3f1d9425b9307209a4114060879e8ecb04b43b24e85a19a04fc74284b7260e3d6c1848f5e9d0b11947424f5b9ec23d6c05b83d312414c1e86680a6a5a707640f9820ea1174c941074f87a5a63e1c05a908aa5df00f442352df87a6106a969c0c1016e3d8a968d0cd086a03e4078827701594b0e798849ca3ab057c0ea834080d301a409680b10232006c8ea46858ada1a12948c4650d0204fc190832509a149de36186b08f2301943c8453f8a124a4437786cb0a7d498e1be8371095146ce2c391b2a4b7138c9bb466f804e00a4126451b8a72146a2d0c5a1090219ba92bc74b267948f605180f6a4570ab453d521d80be084c01946958d2a4b7a90bc36b0711109e33c8426a4231804305864b0cc213f2900c465072619f46b043b980f60ee28f3c08908720f1a5d9cbb32469478630e85a50cdd3b7676e8672a3af183430083fa908321044a0841112752c0e56d8b0308262522420c417082a2b4a3bbc8410eed383e32985831c1d1e962cf87a48f4f171c3d384eea033473480c948aa37f166475a864d0696171a619c18b0c6e30ca8ddc59f26961e9c9d251b78a7651da5d7c36f027a2eba80cc2b1203146ce33f821f0ab217628d4c17b213d465e09e82b922f11bde37b89e69e6b087c33f93d70ab2176427e84e50b751e969a582990f060ac43d28f348def0aac5004299a6de47849a541c984de48e20b3c29902ce1bdc0e4517980ce0dbc929502d89ae1b8c81684f09997166466582d90412522a89dc21d0cfe0b62898c37506de0df48d451078a2a14248bc51038f061d2c27a8235076d1a463138691246143ee1b982e105f929ae1a78a6aa1b303540ad4d5d8b02157c6ae5091816a4242867c1d3007d42f62738fbaa15b189434892ca9acf11b46b343db87320f6a855c2f31bcd42a614480f6986f30dc31f509f84564802064c06100ca0322746ce8d0065423e2b392b0a05b05ac0f550218b1619fc10e85d8a033082416a5011a8b63eee2c285769eef0bcc8b34e538c46394a709c0b11eed109e31884268a4b11cc2924ce78afe339a5b8c56516e114062c6850086c7117c709436186c619a41b047398a2a1ce49474f77825a325a772c031000a06125bfcb7f0021109e21386489d0b10c42654e7fa56e0bfa724c43527d1391601c80a3085a03d23e5c7cb23fd385e23b92309c0f055c6bf4e05834a063c01b400380b2000a6fdcfbb205a45fc8bb8db380aa3c226bbc39b076d33e631b852e971b519c5c68cf895df4c8c5774d71882e311a6a4d10b2062077489f4d0ba5de2c0a299ce290a652dfe32b8b7e99cf16bc2bb4cd199a244c481081dd2205334666881d503c64062668d01103b243ea666cf230936115a665c2b123991e6600f8798955b0aac1528aac99930a9c1528a8e990f321c8338f61016a413264bc069013d321e6438f770176423a643c0b101663e32292c3750a49300e053826897b3182422c4bc3a43608ac1354bb98456495a135c26b04c50fb68aa910703aa44ea1f2c3ed07ca183a5d3d1bb232e19b48db4ba38b76176a3a7c61b0e9d2e668a69197053643625c8c61b260d2e3623e8ccc95f34e3457c4b7f88d236ca5afc63924792bfe60e82a516ed2be66448485192d2676a4f89ab090a2672579c9b308ea26a2578c46f18552bbe30e8ce695cb4dc49644ad789ca2b3e2c2857a958f11a46844a939526101c20a899a95430bdc19b4a9f890a430a54bce851c391e8e3d18407082a268a54ac40f13292a4e4c5840f190d253e66089d3081233aa420c841080e105449e4841959e103c49d47a3991e103c4c9477795b62ba420489488ed718b41ce833d090a1124a36844e8e8702941fe47258aca0cc236fc61b0c3e33b2344c2ef071a11a41b0464d89ae15c22f7c0750253055c0944449890a11222b5c39b0732332a2a8c0110d02055c16092768a9709fc6bf44e18b323a948ff4449873a48421f0d06500210f16048812681f71a040ab846901f50eb631290db0cdd0e7e14182d686a73c443a142e98c5e19e42a8843d0c9102761c6809c82eb14dc2cb81da821326d42078cd080230044084854b002204240ba8b091bf20aac5d14175a3ce0424008817505d248a41a984170fe90d4e1cf8011054608b48f3810907c20a1c23b82870c3619043db8bb3238e3b1ca3d8ba485d30044151822d0442479c0848287073e0d4c1f082e908ee0e6c1d6439f82ea0d662318f2282eb0044151822d044218348f38109290a05d423683590806102c20b83c5010e267a1acc3e1050e0d6430d93c10c820e743dc87b70ed21e5499491c7073e46fa0bac10900220a8c306948523ce08b414393c102ea0f8411082e906b20e641d6c61b0c824ed43dc87b70f2a4ca48e3839f8ade15ac73f435995e22b8a0f3c40b03cd0d4e20882e995de2b520f3c417133d05d69f281738816322a0b6c08b08da2cd2084c109291e0a8c116885d02130a8c30681750212) (ReplayFast.packedGroup 6 0x2b4217860d0c02245c1fb8477085223ba2e8c2551f71062629a8fbf04c2094c2e8833d031202b431b825504ba14b467c876f09ce387c487418984c218d40c484e70f7a14bc2c2825d1e064ccc977882084c3098498a80a5015a10bc306845b11c1098631b825504ba14b467c876f0c12116c70f88e083130b841b98505079a18d4181873324ba062498a80a50c1a182c1fb826101b6035c6bf85b68ba3094c17083731f7e14142e882ff0e6649740c49315014a02b4306860127a10626121825d03123dfc2258fa08ba30b841b986a883ff141412985351ec63de47b9844b06f20b847e281ff03e63df47b585d10d5339fc1a145d19ef23dcc7b1844b1e9a0d347ba85d10d523e144704fc59ee60b847b1813706f2112c7a685051fa23dd495d834706860d241a786a91f8a3dba95dc3791cff39fc39d46a98c5e3dcc7a68349069e3dbc17b82e90d520e527e8c02b00b64aea7e6c499084e12727dfcfb71f7d3f2e15092d09f7f14d46a886371f7d354615081b30432354433081ec9f8f0a840d94fbf831614bc30582649f6f09d47d4c2a1059d3e46422890d0386225a7c2c5b308ad3dc646188fb11620bdc172833d1f8d16ce22e8f3108c20e5417b833484a714d47b893331f6e094c33487bd1f96243a129cfd104a611644708f850b66127431a93230546182c116852f0322065c7c881e90251094e2ff86090c1a14bc1298f851f523efc14f8fcc84a7094c98a5323913203fc83288209fa34c947c24fcd853622627e5cfa91f9615b47e885b30e6e1f127b8cf711f9a0a2c9914fcd8a6a23ec29b89130e6e16ca7e2c8b105ee3e1e19e8f3111c11cde1c990b706723e1c19a45b3922e23ec2d988ef0e6e0bec24c84611e6222c417b88c305ca3f1239bcf851f9a1cdc23e88e111a20e9c22d532588ae1cdc47053239f0a3ea47e585b30a6a4c8c32586610cc619e433b87c505f6115c7e885790e6e15b446e5323a46618cc2dd818d1f3b3f442848f9c9ee314d44838f7112120a2c32786510c6223a424d88cd08fa3f327b8c44308561fdc05388cd1ee2026c43d827d1f6d17ce47c85f311f54c6e2b38f92a627163427d5307a8ae49126d8c42d1b6141661729244976b184430a8617176a416466052f18bf2199415181ed03654b4676b81b28d1f197c332868ea5830b24132529180c2017c75b520b8f0613d28f5d2790ebd477e2ca8fba81eb03d485251a3806a415607e90faa09f0aac722c067041d03e60ab84ca81eb0a2403a8403007203e40ac80f52122422c7229055209d3b1610181f51d8945de07e80349e67100c7218f331c7944be93c8722a2570db48ef90fa9e67128c2538f32a1b70c241898f0c99b7016c87d834d19b54316030931281e7056458340f181e206d40794ca5994a105c4c849b7882210544db4a45948a01f450550a580ea199c30a8617024e40ca84ec411082a26ea60bcc17054a2dba84cc289037d4246144815301f1422e2fc905ea0c7199c30986150cca0d9417b505f8546202282dc415133d416603e89d2a0ab184430a88d1082222d2827c6150c2e292c5bd807f19112bce4ce8af3137d2f765ee8e1c9d5313742cb853b1d51413613f8b628d7b0a2c6a845ad8d7a16b2822c2092059307e30a8c1e9beb37d49b34fd5860a154c9e74fcf8b1e07c27dac1790b1e13f27d6c46b05ea0f0a7c9c63327e53e1e21882f69f07422c98d4a638a7a298a7bdc3a30c72028c1fe4f6d8c2a19549604f6588ee4b227b0c61f08ea482a357c3990c4a4b2c23e840521b50d1616f83450d5e0bb26c5c3a31b153d7e1ce90589eb716642b94e85a0a248b48f54ce589ce339a1e4c58d0a050e4623683c886d30e441b44c878b0251aa61bcce51396102465c487186f64d223e4c05500651eb613a818b03711e7e3cf912b0a0e44ba3cfc50b0a12468a39fc73f1fdd1ce639c8fe28edf16dc3d685b88e7f418c08890548e73413c088905e8d5b0dec0ae82dd0e71053661b85ca825323ec423817110d1007609f8465024a0072034c013254100769488069077e00dc094879f015e046c24f873f03a60074438876e803b015c00e803f0d5a1adc0a6812b1f0d1cfe9488069077e00dc094879f0e7e321c3b7479f9eda030405a909c8e7f127c02b9291023601a41df803702521cfc00e880503ba1e7c05a80b71f591e7e7b480c1213a0b1401990a50d4204bc3e4473f825200dc03483bf02364a4424f879f0e7e04fc34082db190f01a409480af10e308ec046479f8f3e030405a90988f3f1e7c7b5473f8e7e1dbe3b780c121211cfe02b81030e7e1ab402687c98d6e05323cfc0b71f691dbe7c980b71ec91c6e009803e8dc301b404f4129893e046c02b81510dc2380401b813f0d02119403483bf09a24a44179831f06121f2485483ab093e0544370871b025204fc2328dad20ca249c496853d1c5a24ba094cf7b1faa4b7c7e7403788ca04fc03483bf0236015c948849f025205443708e01006e033c052826f024a023201bc681006e1a0423283bf09a2185416d887120ca207c179831f0e521f2440c88210a7a3ef201bc65700a64efc302803705b504a6340813f09a2127c057876f0182029c1e680a50612015c09f8125011a09bc7c18fb71f7204ac094814c8edf04fc34084d1015e029c1e680a50612015c24f8125011a09bc8bb917f0252)) (q (ReplayFast.packedGroup 6 0x37e443740378a6a0f6401b8df9105601a679f8898806f0fc443480371cf20a9444c4037806e0fc4434806908530a2483281531afe3b3c092866305b608640d9801108331f142bc403787e221a401b8069855a208201bc10d006e0fc443f80a5005a14d4061906511de1d6416382c9037e06342828419226e454481381f303b201a220cc535006e00b40e0816b07e2106484d8db31ff9106643487fd044600b405980b9013608dc6fd88d10e1a107c37588c3078a414423188e087e314d41ecd2b122d6030c300931480772424466847d11d100de01d8535256200da0c4c88903862372094c1c311120cf44414037806e0f6476988470f62243c01d8e7904ea22640e18fa5006e0f6476988470f62243c01d8e791132070c09489070a6a06240c983f10b6a244c2cb9135203e078c87f43f18b0e19fc28183210bc1062601b83d91da6211c3d8890f007639e444c81c3025206242dd91b2831304a448380370f62243c2da89130b2e06248a243d9825200ec01b87b10a6a4ac473c821f0432243c48388990b6a244c42381c30b2e3ec48a281990313142c88a4129807600dc29a93d8807700dc29a81290076062427187b105424c54300821f109d06262718fb5036500ee29a803702520f640c481b300760a8a1ecc1ff006d06260c481ff8b1e4d920c4c1a5035e06240fdcdf90365062629a81b3054648440ff4129806e14d40c481291bf23b4c98a860122d607fa01dc03b0c0207ea0ffc45310d106260ff8036807700dc3d885bb031a3e740c4850b007509f60ce852e84bb0c9428141ff854204a676981b281873edc6a84037806e030c0ff88fb007204a4483818d0a6e244c13e8fcb12264b444898df904ba3c840bf425d9bf221a43fe853503720b1c3ac8821011a01e412e427d83fe23ec09489070a6e087c489412983fe14d4094827d035e354213ec1ff0a6a04a47e382a103d222640bb8ef082534c54161827d1bf206740cc819303d2211c09490f922020764807427d8c0231020ffc1ff0cee14d4145864b23c618bc919832b0b76503a12ecf1d0e721cfc285890b0a821b2c37741ff8a6a07fc2ff863104ba3f3424d826188ba116212ec1ff0c024c5414f825d059e17fc22d92330c5e14d432891e304b21984331836506420d9a12ec601262a19146a842598b62096211ec86710ca217442d8b2310a907fe29a916a818700dc06193f50c6614d47c9827d0cc2196433186790c9e1f1417d857908ae07fc11e825984a609644548537115d096612c891511da24348d788de84b314dc47f88e711ee2c8c46b4253920a23a4481890911b22c8c455423d86560d92061c53511f6030c4898537120e18dc0ffc18b2559030e01b8535018615fc2bd86090c1607fc01c87fd043e3b5c33f8775108e05fc2f088ef06560c849438cd1078e104c46141ff9bf22264138823d1e7d030e48789170a6a39e410f8ed71132211c0e180c3025205fc3d689070b76169487f40c39cf2226476b8847038600dc13a88fb0a6a08ac2a5909f039204fc0c9807501ba2dc43fe88b103fe241c31b852d04d2165404b949b01861b443cb41ff84a63e1c0ff4253a286142c88941ff869223ec46182f705ca45042859110806f07fc01b853504a64ac4483425384a607fc29a82590a6e4ac444c89131dae3cfa12cd2b111f5094e73c81ff806e094c29a81890076142c0fdd16b120d00ee01d85b90b76430430593151f9500ee0c68f9f06e63d447bf8f97005614d40ff8fa30a0e241c48185790afa19842c285830c16192441f88ab262a07ec01e803b18223e6a0fdcf7f00d601b47ae8f6701a202920c4c5fd0c02063498a829f0312430443e89031222225428582b31f350626404818d0ad216ec0c481fb03fe142c43d8909056622420ffcf970ada3e8a0fdcfa70ada3f0a0c4c18d1f823dcc7cf879f048a21ea01bcfbf006e180431b9314806f3efc29a81fb255a00dc294860b031100de29a81fb255a09740ff8037012e3efc12987c50b6e16140c4860d04b210041f882c283f709740ff8037012e3efc158825304c218243058401262a4fd42738505122e238448788d107a60f641eb8fd31eae3e247d7837305c215b419e81331fb222c429190b71f4223bc0fd8fd12555098612e81ff006e025c7df82530a6a14bc130860d04b210041618ed707e337e4999812902fe23441eb8f9484c314d429781891f7d09767df853504c2097422d42619f7e098429a865505f6118c2d98ed726660c0e42382af1041098629a845d08b209762ff86090c1a14bc0c4c18b262900de28282530a6a062401b8f4d1ee607fc2238f3104ba126c22e84590bfe182429482611ede0bdc39b91650b6d09861708373069e1aa212ecf31088e3dcc17083731e9a0f341d3830319fa1cb417b8f1125b23dba0ffc0370932127431a81ff084a10bc21441ff874610741fe40379f7e094c29a81ff079a0fc41f4825d09323f3424f88e104c210bc21483ab078636a430285df23b210647aa80371f19106620c875f24f243ec7dc45d182220522217c535071a0ce2214c53515410986334846708ca1ef47b8890e84bb3cc467e8aa083ff02b424d849d04ba11745ec8cf883133efc29a81891f023eac7b48faf089609820c4cfbf0a6a07fc13081891ea63d3c2258f56831314d47df826103123f4c2e89315014a) (q (ReplayFast.packedGroup 6 0x113415182a11cf2004430686010c160ac405287b10afa08fc1ab85950c361d3c33884030fa2472c3dd82ab06c9113602783f187e212d20e7c04f039e056c76b8453089a12d641482a710a1114e76b82a30022182c3d5444d9dae0fc615282ab105d0d963ef91c510b1073e0e7804f1dae055c0bf808d043e0d9414782a305421834163839307e240cc1ffc43126550fc683e906d20ee41c41f1c06723a90d9610f81cf009e3b5c0bf853503660d942bf87ad07262e8a1b2c21f0a6a1dd20e7c535043e161c3ba4117806e223c29e8896809f0f6411583d9213e0f9c0b581c900ea09bc08a8037039e056c045804f0932045c2bf858905ee0d941f883ff07c6200446389111166105c57b43ff9e1e22dc46e8af711410fc63f888b911d6229420a8af687c700dc23b8bb322e23c4a1b2c7f511ae239c47f841708ee2eca08bc3d904de427c415804f07e2198416a82b10392073c0ad808b07ce01d46fc8037047e0d5c30d811707c614f42df87f511ce19c420b8698822f045409f8037089a14f43fd88df11da3a14460404f87b207240e7815b0116427c1f3811700ea09bc30b8115027e00dc29a83ff009e36643b1867f04d61f141ab8499031615e412c836506fe1134228c5390a7a2412226c7f511ae239c74288ba809f19640298533035a064c94592a5009d0ffe7028c0c87cf46a41ec41cf87b2072408b882b213e09bc6fc853502ae023c0e783f1235205ac1f343f18592063c13543e7822a00dc29a83e70b1215fc32d9345072611cc96185db24be4e1c2ca84d305c60fc42798781238e1b5c964889d11c6212c4888f3911650fc646b88ff11ee22a419e944887cf00dc11f83e30a7a0a9c44743e3854e225a1abc037122a14f447f42e9806e206c29c8818847f00dc422853d1079073e3408d9900a60b242998193035a1dd40274117823e056c232808e822b3cc408a815b011e117422c860d0546045c0e482cf047d045e08a815b08ba116430682a30c1217fc2fb8457060230a40538f310caa14d408b8d091dae16142c8858f05ee08640f4888504ea30cc134830705cd045e08a815b08ba116430682a30bfe17dc22b84bd1852029c32a81b3096a045c2bf858702fe073c16492f8839f06cc29a85db0f5a16ea08bc11702d30b1c7db4117822a056c22e84571852029c22c85ff0c1a0a8c0d98f3120660c04047803704ce09a4158818b022e41fc20784151169045e31d87f70ff6200499393a8822b055c55e4037806e0ba41ff88ef022e04544708169039e2af40ad41cf8ffa3cc4461841303be04840e781431041077e7989097011d073e090906700f620820b4cf31088a0f8c1f3845a822b05a41ff82e911de045476b891304320a747a18f25121d04561ff884705d223bc08b87fd022a20840b483f11bf206cc0e480750116230c82887490ece114448b416987fe045408b82e902d222640e7882b1e7d073e1ff82e9022e04540b48ef1113105a6410844711de0a3c6fc88691cf20a8c150875910fe088415882c9058e245c24c847724621a448ab9181205e44f43e88e9703b2113458786db02d215bc37c81ce822b111c1ff81170ffa0ba4477810d0286056c48b849908ee403485c811501fe41a444c8df90119045e17483ff11de077c79888e108a622c4291846d104214a4487833d06ae234424a8475207a045c86b435785d2077c798849907fe00dc1828529121e0d5c18481df0746479c21c8ddd062a0ba422983951e622384458833d0a4611b4410866911de14d46c5818d0bae0a8c30591d709f6033c0df81bd0c67086c0bf45d7913203fc86b8477122d14a60ef84390a4619a479882e9006e1ef42bd8499060e182c6c5905f23dd0d5e0ef843907fe148c23688210cc619a422988b105d223bc79888e10a6a0cf4294863305c60bcc47d84d706ae15c42ca85d712260e04869811720710d5e3cb879b0e3e1ba4759835702d600f40f788468c673cc447088ef1bba234424a84752336469c1a8903c8a53077c21c85230a6a0f0419d452387fe077c29188691bf2022444c81271e4d148e15691951041114e0ef845308d60ffc01b8309062251d41e58c2b10420224996445385de0d8214bc2f106c1077e17483ff006e077c329845305f6126433484630af62084305829688a7109c22985230c1617f427383072112028c82f452391de245c21388e108ee1ec447d88c32182339c46d8913072a22c417b838105ca4672229c60907520c148604427999a116c33486090af5077e1ff8535006e0ba40ef8ccd08c6114a14bc2a30a45077e48788ef122e238424c8477052e16dc21388b1067a452481e81df1dae211a213c8c3073611dc2c486331042109c2918821118637e473c82a1054621a4049887f0562088403f86271dba15bc8424427904242fc80d80ff022a226483a8df901250a5e47088ef122e11dc24c8427113214a407f8821052e22c431985911e7d0a5e19e8297229118ce237836506120d9a294d0bf21be15b486b4427918623bc470839b122e11dc73c82a1054621fc15882210c16189c76e84d711f610a47da830287ff14d401b9333060e19ec1ff42e9806e14d4294842705d20c1a2efc5850f7916ce1778c2a8a8316448e94529a0ca114e41084530a470aa444c44539bf20ab4434442f88ba1164306931501850fc6155886887b3) (ReplayFast.packedGroup 6 0xa8c19d82ad055e0924414433b900e0a9440541cf82b200f20b4cf31007a14d417b816908ba10fc22b84bd067505a61b280370716116423181cf0a7a05a21c5cf310a5200dc1d3838b006e04fc1d988f91196239c1c084b126c61dea1d9c397006e14f417288cf0d2a0eca1c5d1c30a7a4f921abc461007a056466643318b120e3c97e42f590b60cc4777803c847b0e0425841218662216a027c04f10b6048419841df9e62203c2038411102230a440b404f809e2c1c01e417d8732101c1da404f824200dc027817d0a7a073e12c885e82fb04840b4404f8242013c0b4c11510cd013e3d88f31024200dc29d804f0b6a206c48188bd10c63c741c5856d00fe4172027c5350242138c0278169007a0ab442882a31cf20a24306842f1b6248120b4c357100d013e0908f14807b00dc29a804f02d200f432287b102fa073c11e885b10ce21940ef853b0242218c40384e31e3a3ed40e18828847b05f4322803d009e00dc29a818903be194446f853b11b24b3ca5b8ecf05e6023a0e7c17d009e073c6fc82f51111073e0be86450f6200f40b4804f10b6219479881df254e40cc40381cf1e3a15b42db905c82fb013c223817d0eb608f20bec17d0c8a1ec401e804f006e14d46fc8897112a14ec448817b275a4b3ca5b88831d9e0bcc19e880b011e0e2a0bec4470c9e05f411ec04f024219143d8803d02d208f42eb417d809e193c090864502fa3bd2327c645007a05a4327886702fa0a9c422464f855219140b4804f006e14d429d864f011e0244767817d0ca24b3c153883e8ca305ec322464f8c9e201c4318ecf1eed193e045881b02f60bcca5b4645807a00dc3228df9022e193c29e86510552207a328c03d0c8a37e408b804f0ca1193e01e86451bf2045c027864f103219467678e15047f0a9c11f464f807a19146fc82a9022d191601e8169006e219c29e885e8a5300dc460853d1175114601b845111f214ec479445188a200da01ec04f0a96013c3ac8169007a201c76b844d855e20a201ec04f007a0bd60ef818983920f6201ec04f0a9600f2094c58b1c2900f601e8b7102d2013c01b808d10be175c29c8ce510c500f65b88169009e1ec401e808d0bad00f609485870f622dc40278df902fa06242be8df9009e00f441888430fba20bc19e80ff1c3642d40a182f5107500f66fc804f089a191401e85290fca225419e900b1b6a050c17a888a8a53013c07f81c312e63ffc3fc814305ea14a2322c883038622b2226cdf9089a220c3f480ff1c1a42bc0a182f51149113601e901720020cf407f8894831337e43f78813114220e401e8189201236940a188d505eb19f42328d9882531ec45b88169009e023c2eb8df902fa04a4409883903123c72094c04f02d22dc404785d71bf204a43ec880b101a2074402833d038641cc87180b1212a44e413880a4825337e40278f1d07160bd409488bf115a2254421807b007a03fc7ee41299bf204a422645d790b6201c42a8865067a0e2a2d9cdf9055e0aa4415882e8afb3bfc4054169855a05a2294c03711d61ec467288e70a7223a217ac0370fde1fa419e87f90f620bd21c5c38b039e42d408c900482d305a4027857d024214a22bec231009e1d6a2b7c4311b5914a61558ed71009148e3fb841511790bd63fa8ce50a721fda0e7c38b20ad05a6118804f006e14d40b4853b05ea073c0488121055a206c27183579f6a0a5e1558804839f00dc0b4853b052e0bd40e78f310462023419882ad0f62207440d93ad096a0bcc406881722ce0cf41c0866916364e1c4084331855a204a17ac03702d214f40278231055a1d6440c4297806e05a429d853d0462013c29a82970122048481982f506620ab43ec43318f62105420b840f117a203c45a88bf1172138c9d68c291f6a227c45b8833007a435217ac7f5082a22ea14bc03702d214f41188535039e023414b87f5082e103c47390cd11950a5e20182f508ca377c33482f3052e0e548b3830706610bd62018dda852f11ac17a8366839f08c4027875882d3013c11882ad0eb2207a08ac2ad103d013e0b48297039e148c0278169047a0aac4228115118211ac2d9411582d2073c2918037009e08f43fd811506ae237a291c04f039e05a411e8115006e14f414b85230fea14a445d846b05de30ac155823e8a5300dc1abd2e30c360d5a14bc58d052e0bc41c692a306cd08f601b88670a7a14ec42f93ad10c505a60e7804f022a00dc29a823d02d2219c42d88550a7a14ec42f88630f62138c4328fb5067a20a40ab808d100e12d401e90331fe1148e01b88df0a7a235a1b2c037115e14f44544169847a055c1b28169009e023481984b588ca10c46ed4169809e08f40ab808d022a1ec40b4905320e241ec25a82c9054241e414d84f391124e8c44144b59fd241ec83887b120ee3b4c0ec88431072113619e883086cb013c11e8157011a073c08a83650ff6237c457881f00f205a4829907b1fd2112c1a6908123b241f21b2c23d02ae00dc29e8259855a206211ec1cf009e0d9411e824904b20a9408b425983fe0d92124c03710ce14f40ff885e847b0d940ad81cf009e045401b853505460a8473c82210c02182c15882c9093243b40f4829d1da6049c0b585b706ae096403a852b0302092411b823c8493186c38487050e221f0c12492350fc6105c43c4365822a073c01b815b009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10544d444ad895a171a419c59f0b65207e2ae92b09037438484980b51f31204626a872c901f160ca17480d854a2ada405c36d0711202600f82eb24ee0102402c4d30bc642c42bb47ef80fa2b523d4c7ef024919d63d486748edf16e43b785ba829304b40a447ef88c611a424c47e387d202aa1cfc67b073d0f2617883c88f870abc1548ab6847708ec048424984921f0c03d807f12b51f0e4c8807916dd1ef6340926c8f4f1664a4d479f86f2128c1e782fd23d6106a3cdc3751d391df617294468edf19f439b4073885a01ca3b3cb8d1a511d6e01c855303811cfe29e91cc820f007c02b81111d32041a1d6c62528120eb473487d501624ae239dc3810b8d1ce63c1870b249a13c239bc6531c1516be2d790bc8e5f19fc2c593d48e5b0b942774273845609cc6d04715860a062c9b0470d845609cc5af429ba2d244fc14d90c88437086c2c587748e1317941da4705860a4a7237cc177213d1bd623284d08de301ec03e8a008daf1b5c03d807d14111b5e521807916e51aa698786a9082a105c64446d1936e3292080c1012046404c0ea901c8d97198416a46a9a61e335c987841319251a5623a8cec8d2333dca548d108cf319e44de8997080a269a33cc6790e2a263233cc411131119164bb897d082226122e6c6811b25066e33d92b1280a066c16a45b38a6e13543d345ab8cfe366228ec58b0cfe307a15ac2a71689093e1528c308397160c2c8801083070dbc09e870e8203040489981dd220904060f181d921f902b63228183020216cc7f180ad014e090c05781cb0d364a042d58fe4839714747a587050b9904063228101030719e47ed410183963fcc0c181011fde16cc7f185cd0dae14747a583eb07ea3fd47fb84a1049e3fc43a28387056a3ab2322c1830b9a16cc7f181f50a3a3d2c36b8025257e14747a585cd0b663f8c0e58ff31c02175c7f681011fde0c2c12745d7803219420e5c5d7006e072a2ebcffb02023fbc2e685b31fc614747a586d706260c441278ff90e021b420c1c6950e123fca080c5d70b663f8c0808ff3030617340fa851d1e961b5c39741d181ae029a0c1c5150a16072c7fd41019fca16cc7f1851d1e9617340fa836d0dae1cbc28286451ff605940c186791fb63f747f8813702560b847fb8fdf0d2216ec12785690dea1cec0e88101068d19e60998fdc830716cc7f1816506da14747a585cd03ea1b5c012870f257e30ec34d8e4f079a4c7c0c180af0136029c7ed45b38b6619e22e6cfe7006e1b2a2bec36d0ef9147e13d82d2849f07d436b8e011c9e4c7c37c80af1782093a15ac2b5061a3fe20e5cff90d963f9c7f481cb1fbe1b5c0da81ab1e963f841948ff501821aa47f241cb8dae17342be8fe50d361bc428f81cb1fc515f628e8f4b0066006418f8fec8a3f4a042d582430a1a15f47ed41cb8a3e06542da8fe51fc215a40e546cb8d963fe2384c0371fe23fe41b983131fdd15f6122857c8e0b1b5c98f46f9857a00140c146ef848a060a34cc1310d311ba602e80c10061001e37792810e6a1a6c17f800700691b6e122931c8daf017c28e8f4a8da307e4674435780ce17141ab451d8a3a19e2365c1b11fd11aa60f981d51f051a661b792fe830f49a40c3469586d63fc2348c0d7260919e601b8ff88ca3018401942b580ce0ad2327c51506f64adc72782ff001e4a3a322c0670c67080c43845d786e63fc22d9c19f1fd115f61638fea8a3b06d47f444018a3a1002294c91f124a1044497451b811e48e222dc415082e328a227d3312802113a228d1c117f5113e26a851a889b0174686442f90822c0a1f3c12913310ece31c83fa87170e2c1d989e100fa27621d9c07900f629f21c5c93b123201fc499436585ba3a221adcf471e36145474143578696485a174c63303dd0a5e14b85090a163c7a14bce870a0e39d2142c0e71ad909669748388849324a451f807d140904a69c594171419045e1cd8d83089d04566668498809f0e8ca29403da7ae06340dd4037822a00dc2c387b10c26013c223803d0a6a19fc8d9821f1bfa045c859842901e619ac2dd854306b60bcc2384117806e045476b91a9010b39e41f84037822a00f401b8535022e14e40948085107e0a2410f8039037e07040c583d902fd02160948115007a14d401c808502fe0a2410f81c0810b00f41428039022a14d40c483d9043e02140df818b055e0ba20b4c08b288504a676b8114822f045c42f81151dae0aac41e41179bf2223c08a8129054e20f208ac169022e00f40b48037022a14f401c84510a6a217c14b8258822b0454433803d06ae092440f4357822a16cc4334115822a08c401e81690072114429a829788520a240c581bf037a08640bf423f831606fa0b4c1ff0f6200f411f816907e109260428eee847f37e40e78efd0021013e027823f0252013c01e816987b2486c0b4423f809e0f9c08b41699bf216cc2be41179bf2045c415823e809f013c0b482490126425c027824901260a5c42d42f582fe18cc7904297807a0a944448e7908510926027803d1e62021c0904169807a054c02780931e620482027c04f05ea05a476b8e93039f073c1568296839f11344034169807a05a44338153022905a61ab81690f6214d40e783590b6e343c01b853b10c60ab440d41cf839e092219dc33b080e1044464433b916a102c45c4249999a126c231845b0c1a) (ReplayFast.packedGroup 6 0x1d0a704cbf508222f52610caaf1c1125be610840f12dd3a6621c83629d2f0ab49f04e8985562462743c2ab13b51c1631a870492170aaca0545ab8a96413433f821f1bc2242c2d54e859cd239c273ac5951ec91f1e2c887c69bd737ac5a6cb4d151538a659d82ab1545242e48585e0964b33a473a8e2894f329e415382a9054a276253ccb2514f20ab44ee4b25855e27de15589f695232c941558a90955f0a941558aae9cff055c0084e7584620aac67448838b1e220a56cc2ab15b134262c78d089ce32a1c15382af169200445024e6985560a941568ab1002227aa724cdeb151638a40088b4d854e2d32714c2af1411387e84e8ca9082e26526f5c2ab054a33a40088ab49a0f34746838d428a0719043dc874b0e164e9c11b44ff89fe140c3048dea9c3700e413d81c09c3310442038c549c2b32b42058c9494774f2c51d4e0d843e34fa646ce0d20b6322a4d0c9a1191a103c4c849a1882a101c4d04e0f949a0ab45be4a1f855a287a4c7c9b50822263a58dcb1b19e1098e94182628deb107c1d1938723b62cd221ac43502b21bd26f9cdf30f9d328e3a58f0482e705cc6514c878cba321c2904e0b8c3611dc904495392a625442078b6692a7101c20a8952907320e466cc407081e26624d4ce0b19b2105c4d44e0b881644224ddce0b19aa103c4dd4e0b882e102c4d242d785820b5a6fecdfd1c1538362078407131d382e50182a5143d38265a382a7150938161608275267d37f615482ad168d37ee0c594b09beb11f42058b90972b0c142114a5b94b60ab45ca4deb8cd20f0a6f3c7b7238e39c470e4bdf97be46121f1c3e30b8d377e1448d709bb7465c2e34997883a265a6dac681259935c634091ec9a6f16646b848d99a6e4b6a0a5c8d90c2a11b40a54db39b6636d41a6834b204936d68b68351205136ce815917d069e45ba6d2c1f9028236860a2925290f3022c0e4480f90f2203c1f04d518a7a354247cc5e90e59179617288f90bc617948ee84ee9b33509c9b34d93882a35426c3c46f1c1d360e2c881ee9ae31a4c82285c89ac30cf47044d51a84e4e726a6d45b159d352e9e694849a8f161433547a58a6e1e926a2c2dd05d50a0614086811a83056416b4d3f8cfe37f269dc69322f2171a3cec6810f3934de23980f890ef102c7b04151813204f443b414b8e6e0042023c151008e052a694c4092405346622f8dea9a234a0434d82bc9a1b14ec6864d0f8aca0cda686c61d0b2e227a67ec047006133e61bf814c92230bcc488456f88ca15ba676c9e928062a12674c9ef055a2a2a673c089050248e41ec4cd1955e0abc50f46498ab60bcc21b86490cc2198c70c4cc58ae2171a652c5fd0bfe10dc6c34b3996722b842038ad299132a0c2088a7c94a7294c525848514c12c7e9cf8b1f170d321e22e84650751319632f8667098d310632f82da98670a945534c31a1ea129c8da4c2991f622c417288c2934f0aa444e46a98c3e269a1e5c43108ca0f2a33cc6a90cf1307e68c8d3b1a6e34cc9078d00981b0ec43cf4bdfa31a170c8aa4791825a1e42392c3930e491c263a58708978318fc3dc8795113e07542b94bb98c3a3aa2505c2a9054a282a5d9d1c31a4a33ac2028cc0952b101c54a4b4587a21b82109c05f042630e258fcb9f090a2dea58dd45d1a3515c61a585708f8f18543e34b15962a43c425090f2962b128c8794b0fa326441c893492d8dae24b403f895e961b0ab44f14b0785520abc55347c38f86289c15389f0960733142098d2895ef2c5458f853716192bbe1e990fa90df0de4577486390de218a577c7b3003245da56ac2e520d61cb2295c6010c1614aa55bc5650ee914067d686090a012a861c085ca948b00e4216923c87cf1044823412994c21044523407982520f9c523807916ed110622583750881265e1d18e20925f24bc522807b00f22dd2497c997125e01fc4b0444f8c3a113a521c4151ae128fe69284131981286e10081fd221d26f69ad82a5055a28924dbc9b716820aa44fe49b7855a0a9450d49a78c42186c5ef498d971a344a02bc12b00ad2156311885491ab203c46a40738c6a01ca377c2010ddd26263129408809f1854027497d80b24b4a226c12d089904d62c38f34800704d4001497386e64b1a438c68110e103e634080f892b70db43d9493b8a4e16d2229d06508a524a6066808c86d316241b4491189ca321a3e4c0130f91108e2118f7a88cf18ec23348938b02224a485d2b5006e0b247148ec288931894224490580be3192481c6171771119e30d8aee813b119c04e45d1831a06fa02bc0570ba11b8609986e08e37076438d48f985ca10446fa48f3882e4df491f48e388da021c21c8dda91bf4e0c32148dd89aa3c1429b93970e59236e23e92aa91b3162c60f48d58022233e2c8942e919319ec75148c18c26467a45ec09b115522de31792cf03224a72089d2ed02264f9a45ac307067122ae1598227215922962a792b0895f4e0489d837f095d228621e8e2c913f3a9431f489788d24862448c635060a4eea441c55f26d50f262af83c890ff0c1431a83a307ed03e623480f8895b167c31184ac90fb0554920487b88ca358243cc59124d921c62328e4890df21bc6a085a51a8d21be2cc859f1a7d218e6a28d4d0b2e352a42cc26b0149215626e85a50a312146098812f0f95213e1c98444908b0bc46f34839992a)) (q (ReplayFast.packedGroup 6 0x38b44c6817b02ee05ac13f8617016a0b6c25d8361138d094e22c90c104a61f0c4dd89a90532042245ac98d047209fc0ad8e9d04d5186601b83d905960cd44c681770d2a1864716827f1e0605ec511469584fe3c0c4c68239014e09a40ca8193072a22d219ac27f07b20b2c781898d02f605dc20183bd086e0eec19a8a250bfa186401b816b1dca1a52512c27f07b20b2c781898d0472029c22c8269032a064c01b8497131a05ec0bb827f0c2e144c3078a250ece463a512c4670c7a1ee43c187d314490cd621b83bf080609fc1ec82cb1e0626340bd8177066a186401b8a2382d61f0c474c1e70f8b18f43dc87a18f0628949a58eac8d2b288c3e140b5834e069416480b4866b263413f83d905963c0c11c80a704d206540c98307072a0cd205ac497016a2bcc8218fd721ea1e8486e42cb87b209fc28d83d9131a056c16545b7831e4b02165c3a3047205ec13f82cb05b6198432c866312060bec3e28a6d0af213a2165c27f0c723acc0bd81770f6a107c0b581a7059632e447485931eda2c5401b8395093216dc8d68695236a3c648214b158f6a107c2398a6d006e1e941ca8b1491d31ed420f8653009e3354334803705f60e543d28b1518611e9647488f111ce1e944764cb9834e09fc6214c55882a26fa342d161235640fc8dc868522952e3662a8b8d1cb6341c3394c7f8b2e3b4a581c325064606fa4e5c9cb1972104c68f49d79606275a51fca3f13a53156657904719fd2e366a18e5b1a712b2e33182d1024902d67de90e9016a42824e3caf324d6271a4c6d09f07b11d9e5c68767131a11d4677436186c236cc62a886318fe2b2c63b81db19053156207841718a93b962c18d269d67099474ec18f05a53a362bf85e0809f194c273804e8b9f427c2e782c29447288c3b68a249bf7448c05c90928a1337ec284850b22f537ee88e85072251349e2dc857699ab16e42bc44bb8976056a611d0ef21a240d43d08fc8939f43dc80a81dd221d271e4e78c23138d329613f918a988700dc8c54c3b80be07d410787011c02393c7724c378f061d2c83083b5117514ce00a80130159053e02e814e859f14cc16a426f84de37e41674695a37a453c2b691ac803b3e3c00e8f588d231a5466a8d27090a1a4234ad4a90d2a1a42611c9c10f4a27425ecd17b2252142c8c94bd18ace1ca25d7d4010c7d1c96710920107de1c925afcce1081e2712583c61d0c363aa2535c2a510c928e6a0c8bd091f323e488145cb87021cec11e93430b96498c0fc813124e10ba62c582e903d92656623840b1885248677a8b6708162daa277c4d709de4644345438d85de0e341b0491f923e101c4904925924a102c490495192a210444ab492d8b3213849ba8ec7175e171a36bc92d0dae26520b2c165147128ee2cb873a9473075c1a04a198ab252ba4acc927055a256238ac0550e29052e32b814a934f154c6fd45e588221792407c46f101d1c6e02a871a9343155c75947058a8e1c1244bc681112d10d6340843491ff156c65248b78cd22f6235ec67b0d7921fe32d81ee905700ac61d419b84f2066a01ec55900791e260128e8c8e2b007c53546378a8a22da0fec9a1186d059e0fe816684e300dc13f827119ce0f6431b822b03161be48d4909f2472486c5af8e0504ca09a40b580750196152c5118a25056235fc83081e70f121bac0be8c230c362f7220ecb39055e0d6651d8411081628e2138c27f04e2100c1ec86370456062c13480a7083a146c83285531bf60c149d78359093110761ec822b0c6e09fc0c58269014e427c0b58e05235209c4201882b006e21e45118a2520c21e048e3871510fe165423992c9134d09c613f8037083a0f6431b822b031646a491c827104ca01d415885530e2a3bfc6fd859516e2134c47f441d82d209fc20e851b07b1152e5838a19054e278220ec3d91d3a09c42a5815b074620ac6fc8a23006e119420e83c305c60f648d48a25260e186c4d3c9a710493c0e31b822b0316300a511cf03055e0a9c5114f0395660aa44f64cf981164bd260ac549296d09c631b822b031609c460144fd8b1a13f24b4c969080e10544b5496992d2103c60a4ad5841233e247fd24b116623fc56a88c69dff16dc38a47d389a6182c3e984f084fb154c13e83349d3b09fc31b822b031609a42db8715014d18d618286351d39306e5b982a5183537ae0bc8219038130ce6198a7d054e2cfa619c2ab186533460088dea944b3344153924283cf079c51282a713dd079e15482af156904260f38108952b16644c44493884a124a536c41f10fd298e536853b14c5124e1d3849327ed027634081590139269654a8c91082a26925e9cbf108222f4a536ca6d0a72299a644cc89055e27ec2088a009dfb104415694329217242c4ed4ef58822101c5bd4dbb82b236ea526ca4d16fa103c4ac4a4d9dea0ab45264ef5881e0ab44934ddf8432377a778c14309613b4e2cc8d2e9d870bcc4414ddd883e3772759c2f3295d14fe0fa921c89db13b429f4b1ba7822c6a5fbc6210c3a2fda647c4110816323a70ace150822473a0b9d3e502e519f61c9867d0862225a65dccbb082a2732690cd21082e2732756cead13d60aa45584ead855e0a9c5104ea999761044690498fa7fe2dba22dc45b131d3a961578ab89ccb48a47514cc999923992548ca91054e0a9453b4ea38c6a0c1420f8e9d8746) (q (ReplayFast.packedGroup 6 0xf661568a8e8783104462a43b5882a27421d4c4151b310e5e523841512610d861b08ea514510d8615382a913e50d16206947884cf099c68543398b0e155c3ba433587ea0cca173cc771a020cf469942cf80420d12166c9e713ca21dc4f142cb97da2f3c6cc8bc68533172c4bb427384e625ba140c399080a491a138c925082e09c2131c26318d909fe66f8cb084e7105c205896a84e3103c525426ba792329a133c267082e102c49e42679282103c5704265957e36645684263880a317212fccd3081e26e2129ccab05ca31b211cc437246d079e179855f09fd077e19383c283b7135428c4189930e26642f289be82f726944a7409d813a4e3c65a41778caa4a7a079c39506710276661937b197d01a60c681bc8077211c0e18898803b14dc4e9400b806e0074673803b04fe10fc04e940d00d2377c07982811ae200e40ac85cf02f6002c2c983d9247a36ec0d380750a26367448788c311f622c422e94450ef901a6005801d007610fc13f803902b20a041ec923d1ae2173c0d3817b013a339c13882f724a9002e13f803b003a10fc832828107b20b0401c8159247a03cc04e8ddf1ae2173c0bd8dbb0472069c10482b1281a339c05786170ca600dc17b8ca51846495419b800b0a42165464383a908ae11cc614803700d219d40f34069918e101c469403b9bf200741ec921b0df2423c3e18069003a09fc1ec9239213e05ac01d86f9211e486c8d48ce704e200dc0bb85651afe038405a918a82ef119c0f3841d0f8901a600e8ce707b246a4847827f247201d484f816b0456486c37c803b0072185c31c842d247a09cc3868037059a16dc0ca818b194a0b3c274860f072e01a45b8854b0f863c4c20888eb0efa239a034c7a50a9610444238913121e23ec43181da807737e401d404fa5d6340a01dc01d19ce09fc30b83d90df2486c91c908f007615945b8867f1afe1cdc0708471006e329418181df0a960aa4208888a8077007413f83d92472427c847822b19ce00ec0348037016a32942a981a7032a013c66a92830f1902d619d88c311de10144684069803a09fc1ec9239213e08ac07080d1009e063c0c582db0cc23352027c26927f217f4860403b803a0f6431c842d01460994860860919aa22dc8e5401d84fe00ec00e8e0707b2146c01d827f003a159410f83930bb6165455b86690d023a343948d3f16e216f430b84311e6200dc3b7872504e217cc171890f11c23584458401d831200ec83283d904fe146c01d898d1bf200740bd817708ca013c01b80691b3a0e342c94069835a014a00ec3d904fe146c034803b131a05dc13f868107b2423c11c817b02d6007416a82db0562013c860860909a63c5c05a8913122e23ec14c8906816b00dc232816b016a11cc43d86f5063e119c8c581e704a61fb440087f5236e1fda129c037081e474446540b583ce02d40fdc2e7109502d691d87a10f9d013e1ec827f04ca3c0a00ecf31006e11940b586810412063c0d381a504d60b248c584cb093a265c027801d016a20043fa87fb0fee46ec3fe40b5818243a2034c98d02f605dc01d83d9211e05ac13f8403084a3c0c3e1803708ce23a201dc98d02ee00ec0e481fa807709fc1ec908f007615946bf815b011601a42228679188501a601b898d00ea0f64847803b16e209fc6bf867f02b6022c08f86170e6e15942d5865b00d205ec12984e912060e5c05a845b076a3c4c45c877d11d5094e4c6807507b2423c01d8b7104fe35fc33f815b0116047c30b87370aca16ac32d806902f605ac2748903072e0b2c3dc8335016b230c48788fb0efa22c2034c17b006e09c479188c3121e238447d88b107361df201dc3d900760b046ac403b806e0f648478253011601a433c844504fe3c0c03a898d02f6097c05382630b620ac4086816b0936431c05a8685244200ec34888cb0532234a131c2b1211e05ec0b590c119aa099c45b849684bf09fc8c581a7032a098c1694069806e26341ec826502f60d842748361131a097c1ec825304ca0ac4045908f02f605ac03483c1147e272c4eb890f11f6188c5ee43c19c3e1b4422d83b5053223c2034c265035a05dc045908f00ea05ec0b5806886c3263412f83d904a60994158808b211e01d40bd816b04fe430466a86690cc2160c1b087a5076a28fc4e589d711620e0425643b5882e10443f5436184ce3c8c24c406992060e5c8608069066a0b2c3dc4335a4ca47fc48442cb8e9630dc1da88be84cf09fc2138cd50cc2160c76787a5027e099c46188b111c24a6c47d426784ce186c30e890884cf18f43dc87b70f821e0c3a591c70df61f4c5c684b1070222a20d6c6530b6206b40d381a50a25099618289a70316154c267852c84bf0f6431c82530116423c4c6823900ea05ec0bb816b04fe099c1328eb3030206540c781930316047c16a86cb0cb2097c01b85b9022a15e42748903072e0fcc19b82e3059610bc19a88c3121e511c47d43358a46387c22d8e5305cf0a9c44e42cb806e2e645d3889c84bf09fc4c683d90c7208e4132818f05aa1964365818b04ce05ec30b83e519aa13a2129c3d904a609fc28d42539bf209fc1ec82cb1e06263411c833504a60bbc38b85ff18060c1c0ca82e684a70cd4716827f07b20b2c781898d02f605dc0b586950bfe17ec2fe8619116a0ac412f82530cd20f0469385b9006e117c24b86630cd2) (ReplayFast.packedGroup 6 0x2dac2d78fbb0cc62dca30cc619132e0f2c392808c8c33134c25d8b6f0b5e3eec5b98595274a082414e42cd806e0b343e1816b142e188430c91d109ae29ca30cc7c302d61c5c16687d30c32285c96286210c7e1ee43df87b70f821ce490586930eaa1bec03a82e31a3237745308a6f14a22964672840b283e1df230cc7c302d6285c310863f0f721ce430c920a8fa71f0c0b58a170c42291c1728eb88e2f0b3450646359d7e2192166c61b0f8605ac166803725c247443dc85e909ae1e0c385876910ca285427a93bd04ae0b8c03a8a411a3237741e58a57149e297c43b834b20950b363e1816b258a0b3429e863505561c5c53185df16491c5e67289eb043a0a7231aca0519ca2822166c7c302d64b1430d92e123a21ee43db84d30bd61e0c38591c709ea0b8c1728807055608dc03a86351a320f2c6ee871719ca2b3c1664717959e27aa31ac2ab13c2161438b88048be7107c8018634806b1a7401a43b785ca0eda166c9e7059a0e044f7451f8be6147a3e2c66926f11f0e79586848f5b139c7ea47a583f24982216d1ff0f821bec0058b25085a0e049a18d5708e611f43828a6d280d1e860058bb719ca2eb23beca751046172a3adc2ab1581146e28d8c528303186c20880390eb606dc633818109aa167c28c45e5973e2ddc2f28b648edf2544521841707511cde2188465011a36a2394c5530f59153610f854d0f591c960ac8289007210fc9bf47178562030a382ca7f055e27f2149c4d700164d4c382863f23a2166480387b90f7e1cfc3ca86931eb6171c149815f15111c164b18b771b262d92267cb6f099e237a37cc46500161bde0468b34856b2ab415a46cb84f62912324c8ff0c9109a60298657058a00dc30392a90bf60b0c77082688d33002c0bf4441826e110234ac0650d311a4631288da820f04ac083445788ae0aac15689e487b30f64155946487b30f644f946858016073a33ac5851df1152e2a58b608cc7165439d461985c601d41e542578f06095a2f9c2ad123916de1528a1e85af09dc16b44ff8c2a13fa12fc25f0816105c4d145ab9eca4fb470543a996d60ea44ab445f88be3a649c3895f068a2e022bbc5952021152e5cd85e516e5151e2cc8cc48a3f246c154894c89ff194c2c28e2284bb0aac12e441d882e1072267cb5d05ca2dba20ec3811c150ed633f814a867717946cc862117e909765828acd0bca2b7212bc2e511f1079e17284f4826b19fc39b40f386c61c92034c5950aed00f600580f3007a305492d82f30cd246541e2403d80d203cc01e89a11aba002c01b841d03ce100c267403d83fe0974079800b04ae00f41648758807b00f409a8d5d04ea157c12e80f3001600dc31d879d020210bc26742579aba03cc01e82750b9a002c12e825704122d8c01b833b099d095e13a825707890cee58386d11c3e0ed444f425d81e6357401e800b006e419413b815304ba157c01c8a451c3637ac104833b09fd097637380f38cc600f407982c100163f3c53c40f381e60bcc01e800b11061862079c51f1aba00f431d825d0806152c07985cf0cf103ce2a393d704ee03ca2a5c25d0a3e357401e80370a961b442af8275026a387c2d89193076b02742cf8597076909762a5803d001600dc12e82190c31097613a825d0d9607c42db40f3807203cca4c454b807a09dc005855f007237ac30c451f8a3e100c0f3803d0be60b04005854b043229e22a5cfcf001600f42a585aa8be7147c20181e70cea0864005803d0be616ae01b855f04ea02546a485aa8ceb00f434092d68673087c19c451f883a147c331c219007a196600586199cf229e22f9c68104ee350228fcfcf001600f428f82c114f116ae1c590828a3f147c01e825d8abe09d40e086cb04b9147e7e7803d0a3e0b042d5451f807a147c01b800b0b6f157c2db45cf83161c1227fc01119a2332427084ff10c9133e0088cc92726133a2dbc095229a4434820908703ba0e2a2d5c00b14f115e69618870899f00442678cd08a9709dc6b8451f82b2147a290d2dd294500f60ff803c899f133c15282ab155a39a45598a3b154900f62908d5d007a14b600881b2899f219415a84cf147639c227fc2ab09fd148e1538b428a43419401e451b882231ba289c2a5155513fe1528ab2899f29ec1538b3c895b0acc70b42b5856a2a0a22bca81055e27fa212c2ad1d0d0f961588f2c837b04c4929403d807a01a62c79378807b01a450c8559043e34fc190803c80d3002c592806907ca002c21284571dfa12ea079c1bd127603ca22bc42500d235740058037055a0aac4ed89df13ce188431e87bf0d26115a212c3e500d2002c6448424884f109c500442580d23574005803726a618f43df84250d26205c22b89f880d3002c59283e51aba002c256840300d2116420a84bb9d2e47ca034c28902b200e49bf855f007237bc03444ad9aba002c01b84ad140e0ab415589f313b6200c8ff84e128724dd42cc87bf05720aec69d44ad8abe3574005803710ca4d4c31e8425141a276427081e103ca404a1f2c9a107ca100c0f3445988b20ab4744445992660abc48d43e580162c9420e8d5d00160f9400580370c861efc3498425102e115e9ed94a3286110963db91c70f7e1a4ca1f82af055a209c212442d8dee109e15782ad150510964968864883b157c179843109fd0f961f283f3a8aa27e21f2c2af2455)))) (q (q (ReplayFast.packedGroup 6 0x4a403b820304ba030c022829305624b6c8e6936f259611cc23b859505323164616826518990a6685e90c718bd0a4e97087b7238e352c1498c45189a15dc7b24293a5c21ee43a58d4d04c9011697087b7238e1efc34987b90f2a186c803876d0f4e05bc4968045068109964c184df18c1030e97087b7238e186c2d087c10df61efc34987b9021a509c3eb80c284bb4b843db91c70c3604a403b82a105624b6c965847308ee08361068d9918b630b4631420d992230b464f420b89ae40b433082d9027e12ac258866d0ae1080e97087b70e221ee430d81d309d60b2c111866f04060a7497087b7238e1efc349861b041636644968c68841724b4653420398d6509c65441418f821bec3df86930b95030e6a88aa10e764d0c11e80c30531044e04c821903a604a410d854b02260a4c14e88648227086c094854b25c21edc8e387bf0132086403b828902a60b6c1698661056234dc96d91cd26de219423985950226100c106892082270ac48e685950a964b843db91c726de42f426740c383f2120c6d040998252086c03b80c30562082c71485750c4218fc3dc87bf0f6e1f0434987110df6044c7128cc9002215a40a082ab04464f144248b21159a252c125873b07022a8420b809924c6080c6d084b08417030c1588129043601dc97092db239a1efc3db87c108e60df434991c70df6082c7128d6b07c211dc241825d055624fc57a8abf106e105c2d18aa11b4208f212ec47700ee2e3c58f936f1cca2e2a105c0c3043601dc214820a841b263c2a9889084170ac496d84730c3604a403b82c304ba11dc863826505560aca0a0c78316ca21ac5478963176e2a8420b873b047a082c10681e124c6050496a934b0b590f8603b846d0c760f8420183a90556099c1d1842707850ea6201807708da52741d183a907850f8697087b70eaa01dc1f082ab15da250454d844915c2363c213cea305c649cc57e43e1a5c21edc3aa8077165e255c5c3844916f6363c1d4cea305c6439a161c61b0c7610bc155876e856725545b48d9316ad097612e82ab0eb62b4c6a88b0084bb0ea45ac421ba0ca01da091c605024504a603b812904360ed4442421b80ee19f4094c4eb05d204a410d852d00ed086e03b821f1b6a0f8416141298afe15942168de10b2a030c15891cd022709742f24077806e002c089821b07b2109c03b85910436117c310863f0f7e086481641138436044c65e8864822704a4159821b09fe044c1568824822701dc5069353173e18fc3dc87c10ed21bec2308b930226102c2564113822612b63da8b8482530acc2138129043632f2094c21b00ee4594230845f055a291c52c812907361dc42698ace88bf0ab450b4427843621b2159c3d90437086c97087b90f0641840b582b31b0601da1f1c21d2059086e005821b10ca0ab410d881c8567002c26c8a79051e0acc21392e10f721e0c83084d70f7e1a4c3ca83e319d1109e10d8a0685670abc10d84d905660a3c00592e10f7e1a4c3dc87950f06109c4f689ef09ae41841f1c599200e0f8c7ad4427a5c21ee43c1861b0556219450484d720c216645e042b380164b843db91c70c36242c21382b3054e27b470e89ee8437002c03b858325c21edc8e3861b08be12b40e784d904360ab4154885b10ba3d9423b85950ce60ac480889bd0b3e139c5a4421b89b2073c256845f00ee160c97087b7238e186c2d788131eca11dc2ca8673056240444de859f0436139e27380688b5f117c40b406980d23d9226ccb7100ed12b622f807708c31184666445fa2ca01da213c9f713b901de275807687e711f452442cd88fa4d0a10dca5d142629542568a2080ef002c03b40f3886203ca03bc0370436109c16687c302d617ac2f98621258a117c31f91d10f72136426d920b055a0fcc51a8a2d0c321f0c0b586210c7e1ee43858223055a08dc01087b7238e1efc34986970cde161485e8595146e201457285c70b42120c15c8385030649d4391807705d5086e2d7853d084e0b3410d82ad1469086e29a821b055620c22d7c427059a18642f58427059a16bc2f9862104461f0c0b586970cde139c8e8863f055a136426d87b90f7e0fcc51a873924161a4c27f8fbb004228ac2ca8a3700ee1cfc572948b0b8e1a1c09e82b906de019c98045eb8bd6109c16686198be618843e1816b23a20ab426b8a328be70ab450745eb99ca16be21382cd0f8605ac962845f855a28c2213c037059a2c9c31089f90f8605ac31f87b90f060abc8308a7b10ca177c16687c302d62c9c310863f0f721e0c72d8b5c859b00dc16682ad084e0b343e1816b08be0abc96285af26a62e7c5db8a8f23a218fc26984d70f7e2194349877c8b5f1f0c0b585bd0b5e1ee43c190610f4221922d7d3530c7d117e3e1816b26a6474431f84d70f7221943c184f505ca2ddc27f83d8885b15fc10f8ab6884f0b343e1816b084e186c1568634884f186c16687c302d60ab497092c523a21ee43df87b70f820abc26987830d26471c37d84f505c60b9430c87170b5e198c22f87d30be6109c2c2861b0bd64b843db87110cde471c3df869309a63eec2ca880515ca376c9d24427884e10b420587048fa72e5ca03877da3be1cea22fcb9b1516117c7dd8e75171d198e2bf867f1eda33945cb8b8b280e477c7b245af965e2ccc53b85af1f76198c59b4717a5c21efc34984bb16de) (ReplayFast.packedGroup 6 0xcac88e911b22420b741b6832f00ca449c85d806d202a04441a885ff0f32182c0838023094a1ac408b91170d8a0d5a011c0bd2126109c7cc80b722460c9488d832b22420c6488e82dd00ca42ec036832f224e0db409680270412069487b802326221c8c3939279039a1c3c341874506ca256c2be816102c6057c1c3862907aa050c9948105052a081a305c351101102f62138f990c1641bc05e9123065e18620efc1df0c31182e2138f990c16188e1938619806e449a305c0af001602340488d8f014d109e09f80af005a030440d91230c16109a2d6c00b0129109e016813f0182448c2d68427223a02ec837881b00ba02bc05383cd00161e4c88d8019187e1eca305c3eb014d181600580908bff0d4455d87988be70c6488e45eb861e447208dc11b14e1179619191228b97044485d45af861e3e622d6c0af260a206a2d1cdd71baa19aa2bbc67b0ab61dca141c28328fd15d60bc803c8ae30bc457843418c260d0228aca3d040624ba1bdc62b0c46301a17fc47d0ec22622007c2df069e1e6c4a28040800f0dec28a8007251e003c002917705fd152e02e92fb264115160a987a8800330140008bf88a67002c1f844138556104a296cc7d19064e6464242c185825162291c47728be4b6a28dc59507e512161ce8485181513f615886bc87c318bc1f04355843205e41aa44e789c6152427e803c89bf00dc9b444d9806e401a267c533006112ce09489d684c7098c62844ad80560dcc95f446f83ea4b9a230c1e3041d117e005820309d60bd42a644498ece080c027c04f16363382216c2a30c162b3a105c6550b06521486385f70966082a1d6c40508fa0e641d6441392c22e742098b7486a710a41a9931680d31edc8e3806888530dac1a5872a809f2c6c027438b83e20e2a1e4c3c90079077e19781de853317fc14c4427a23a0de489243f3806e4732124c6d700f2167c12443e5833629e201dc03b121d0f862a2864a85cf0b9c60f43c1a0ca19e21d4c47707e50e9e239920c86ab121c01e4347868a38eca1e43418ca61604563433b80220f6217dc47d059712a471d93988587167c69a42c1a65a4faa15fce59245a0d120cdc22f0582066a159d0650e6d0a663068c028527282c5a782ad144d09ae1358a8d054e2d3a135c2ab101909966f9898884bb2e745c18b7484af11bc093424f9c322652123d12f1a89086e051830500e64ee41d38498841b194c6a3420b8b0647c2101c00b00010626647826a82530f04a444001806e000203bc1531a090006000812905de01dc0008af100ee06240ab81290c2a000423781b30cae072c3b182a0831301dc3a881288303164477c412980ee10a4094415192a2105420b8b6a825301dc000846f0789044e329846f05f6431a061c523150102660b581e8808b4184004c16b1e55000603b821b0132000400480450226030c28d411380ee38944d48ea31b1e0b8c9398d208187100c03b8e090c4218fc3dc825d0312105c6c98cac808b17945cf8e25082e258a004c001116604a410d86430f821bec3db87110f7e1a4c000809903a62454004828f11e24d0c11e8aa10e760df409881f900c6083c92986fd004e00a44408719057e091a004c12904360264000800900ee011448a86430f821bec3df869303a6030c9a1823d15421cec152837d026207e4031889b24a5030e094821b013200040048077049e011632187c10df61efc34981d310d62e7c5db8e25268608f4550873b12c60df46d240098252086c000809903a6179445986430f821bec3df869300ee043419d8cc3118a32b45ea9343047a2a8439d85cb04460df40a887a48003026409480770186044c00084171c4a1fa403b8e25082e4b843df86930ff6528c33a87f8800301dc04c92e10f72044c3e086fb0f6e471c3df86930e3a186c0e9810d030216840008009008a19d44564045854a0112004c077021a02640e992e10f721c743df86930f821bec08981810f6e471c30d85a10002214c496867510c900069a1823d1542528c39d84770906018c0fc820f24a61bfc00080091e224a841a38354830304a445780770252026410c92e10f72044c06187c10df61efc3ca861b0cea243475a82e31b1e060496d84731ad652a20c0c2b10415044e03b80c308da4b843dc87830f6e186c04c812904360604201820304ae044c277820d2881095e03b8e250751080e2368bf11736088c33a84ef1a45060610d812925c21edc8e387bf0d2602640e988ed0302228c496867518d10606094821b013223b410681138cea23aa061d2e10f6e1c443df86930f72186c04c82190c7604a410d80770226030c2018181082e1044101825d0c8a0e04a51873b290e165412b425d84320a240a9803905b64244330807526f205ac39c42578cf226443d689928407100c70f8bd30512054c01c822305a60f948544181a5c21efc37287b9043201dc31d820304ae290c3228c470512054c0c08e1902d636c403a873884af4b843dc82571171083697087bf0d261ee43ca861b237d080e63582571951030e442828f02264b843db91c70f721e0c30d80990432074c094821b00ee043406180af0512054c16d82d30cc20ac496d91cd08e6165410192cb08ee0834022825d26f205ac27890c709a63eec630425d8f6e1c443dc94270282009c014824710e5030e14792e10f6e471c3dc874b03a6)) (q (ReplayFast.packedGroup 6 0x52488e808f0e8a097488f408f829244741b6808f1f320cd488f408f8292091c070808e866b00b424f8061066704dc1c3425d8266448c00192b71c0243ec1e6835d00463e62123d11d04ba091c7cc813306ca448a123c3ab223a04cc891802d093e000c1ae824684bb0eac88e8133224600b424f8003079a091e20d81638ebe49e487d911e829316bc0a483092241052680a8107069a447a083c0030f9a1a943628055005a127c0838386826700b421880e1087e16b208fc3211f31045e18e912281cb0c8489040e1a0ca00b2068c7cd00aa240204fc92104b9023e01c85ac811300e433c402d81120384016912301a2023c04f911b0112038407b8f990032447c001810d202a1f3402a834f120100b630c808901c203dc7cc809f2236447c16f802d00060c4c88e8373202a1f341a780270d360f341e78707224a4c0c1a140e1a23e00b400190930c320ca4189832d224644747cc83d3036d027e0b1802d811244840709123013e129c870802d01961812016c02d223603848918003212600dc80a911f224e0c9c1868f9900da447204fd1210006039408b9093013e041e1b5911e813f00b488d80e12246027c1e981072239027e08f911d013e04cc85d4137869a405208fc02d0237446c083c30d0c31027e07091232242000c8fd809f0d36041c74a8f98820f00b408340e581ca046a04fd279251a0bf4006809e82373e64870901500061f3435086b70775045e06587f0805b038489191210112000c016912509420dbc08b90e10236424c07b8f99218a1a9436283570e55046e032836f0942000c85d8b450d9a1b141ab8386822f42ec016912501c2448c890811721260f441b784a1000604dc5a286cd0d921234225911e822f022406580f702b6047c7cc402d85c6038489191210112000c01690e10236424c08b80dd02b638b408683c1202a42ec1e68799187a1b8208bc08901c20b8c01690e10236424c89080031f32431434d928d21761b841e6811682374a0c07b8334805b0b8c070912322420224253802d212603dc7cc833323fa111c1a9911e81ef0334302402d805a3e64072c039048d00b604b912101c2448c2538065027e0224001802d218a03dc35086b7029204342d640e183be091c07090e1224203947cc80032236046c80a4247811218120efc3230c31047e001810d14e2405208bc497088e000c7cc90c50d361c1c98b911e8113077c891808922420eac30c811f077a446c1b18117223a0ccc1ae824720290d761e9835d019a424a08bc00306363e6486286a50d8a045c214911e822f128408b43bd823e18640ef912301124484193830d1f3244741b2d01500061f3435086b706ca0f4c849928321c2129c1ddc05721750d960018364823f022430c811f223a0f3489083ab00064054123911b064e3e641b2c027223d091e4ad801f06a2091a08fd1210756000c18d830d1f32446c00c90c50d3a447c6d986b5023d0d761e980a721250a564bf89850a72260200ec5390039077e1df911b011244841d580030592447416e835d03be3e6400c82952189077e1de83bb03bd0d761df911b06af0d4480a42c9862e186214ad2af0d3902260b1911b223e0b7c1d580030222448c14a8089010e405400f834f05d61c8c36192790d4a1f347cc8315125244745779092852b058c88f829502220d8c1034295a2360b7c1d58003079a405400f834f05d61c8c36192790d4a43ec3e6911d062a3e6212cc34f2029081e001849715e644920dbc0272029058e18f861882bf4474096c3130c31047e16f82ea822f1254892406d87a6009e82a87cc80471f3480a400f88d60bbc1b34003825a445c01190e100da3e6408b8dfb004e4484001910f03e612f4892849f224602fc8379283079a405402a802502bd000e057802321c24054096911702b6043485d800f2232000c887400f804643840368f99022e448c05f906f015e37ec0ad90bb023e043494184c5202a004c02a8027224239ac7368763199a447c8ec91250dea003c88d835d01220bdc27c8bbe825b01b47cc8117224602fc837802321c2009c89080af1cd639b409683930ba617540ad82c91cf904b601190e1025a0b2401391210046438425e9125093e01b47cc81171bf6448c05f906f25060f3480a8055004a446450d815fa176110488f412d804643840368f99022e37ec89180bf20de4a0c2628027224202bc0ad82c917860e543da8090822f009c89081118652186205bc00b011901b6013912100870cb430c40278222010c88d80271bf6188c7cc4027815e008c8708043223602dc0889093064a3e64059906f05920efc01385cd0b59009e05b802321c2044484980af0086446c1649119004e40540ad810d217601b402d830b223a0db4608910e82234a1405780a50c32010c88d811120de0c9c7cc80bf0bc904461e6802321c202dc021911b202a02bc30c8327223e0444086808d059208ac42c41119f32016c74f86ab256e0c3487d911c820f188c88d40b78086446c31180b6820b387c51f40bd80b6096402040b78086446c005901500b6008c8708f99036e06fc009865109ee1a7434680b7224637ec05f906f18f604348678698816f010c581911a8087405405b8f9906a2175c34e868d0f320abc02140b7a02a1864197831b224635ec88e4023884e3e6405e9093016e02c48918319064a) (q (ReplayFast.packedGroup 6 0x1f456d41338b320bfa096c00b0eb104ae2ca82fe823f1394855411b854a1f9208cc7df055624dc0088458822f427c3ef41118486080a087c00b08b1041e4da899f12fe270c16689c481f300dc32187b7238e1efc34987b90f2a1e0c26b924520c205ac3e1909f021a1f7c15581070a8e03e44df41078fce24b44c340f98f7e1a4c3dc87950a8e1ffc0a040e5912e03e41bf83a681c3108446440d19cf2080a05ec08d096902de1a0868102ae332c43240a79f260632052c907122e1694487408384863ef4818913f003a000a040c509161d01b6219933c80d7184c684406190ca016e01b8eb480af00dc43b837f06bd01262cc8ac8804f138c01384fa808718745d78518806b2b3c0bf4027861618da011c4450cf23cf200ec7850f91006e30e837a801b006c8838bd88007003408d802320de006c7cc8015000600d4011906f004e448c1d8801b1f32447c16f80150039009e164800c8037003418d8618801b00340218f99004641bc00a8049223e447400191a2801b006c086800d2029006e0248027223a006c870911f004641bc00180572242016c8f48f99002a01842f3405b80ae4484024911d223e127c80a805b069a44aa02bc049004e447400d90e1223e000c0358057014901ae00d90e100da130c013808100d6006c870806d0102008c0e484c3098241bc6d490328103006c8708049004e447488f800300af034c02b406d8092006c8708027223e447400191e900af06dc7cc4049a23a0f3402b9123079e449424d911d00ae448c1e7912500920f3400d90e1004e447c1b9849f097a44840368f9901a602ac035c29900d501b688f802320de000c00a806100621a94362833280d7008c995912320de000c0558e79246e072485d8261125e247c54980ff12d1015e1e6801b21c207440134049879a006c87080270092054c0558299290a081a024c01b21c2009c0aa80a6804f447400d90e12126009c02483d707a6449489180eb0602043480a832b00190126849911f223a43ec00180e4804f424c88e911f004641bc0018f99002a009c02490fa804f3e640139093223a0f341eb83d3224a448c00d90e10972008c8378015223e4474001811122420184018869b0e0e4c0c4b94027a23e009c12c911a804300843d980498e621cd48fb86a519fa325a013d093004e448488e9015023e447c001831d00da448a013c137223d006e013801b0262447c011906f000601ac88d80210092015c19583111f32447402e80311c0212b202bd123223e01ac88d801b06ea04c402480571f32008c83783b105be000c18a879f22390126024801b025a44741e781112245012602480811f32008c837806b2236008488f801b06ea000c018869b0d4249e435c87b3223a0c4489184a31d21020688f806b22360b7c00d802320de000c18a832b223a3034891406b822e01ac00d8131004641bc251811f002a1ba4719850e80d7008c837810f2175015e012805d249e033200ec6b504b20baa00dc02320de0074891801b22360ec488f8003202a0d3c05e87ae8037009c08f805d004641bc00a910f003a448c374869d0d1a405408c803f0e36273c88b80370035009e0139014803b00748924027804641bc08c800c803b01ac88e911f004641bc0ef801d01020f341f490fb00ae424a00ec02320de077c88d8021223e01ac88e82e106e6000c24f84b7087a10fc89080650696009c1c38f990e8a0cbc95b8727224e15f4176850509d600741b482948103044488d911f0006448430c832f1f32431434d870726064c5a035d11f004641bc001830b2236008416f8311224201941b583191f32431434d81cd217601ac095848f25121e240e2910e80af47e4709401b834e449a006c02320de02f402b912100b6008c837801b0006447c1a680410d561b04041800d0006008c837801b2242448c88f834d01a23e6402d80410d621b141b58387080a336c2f5405781023e64890805b004641bc00d8003099e015c9794081864a0036890911b0f321aac360800314e23e64011906f003602dc891800d075e038404085f30f321aac39392b70d4e0d44015808f05ba256c2be82ed0d0618a40b78537044a392a070c02320de02f603590ba801b1e6435586c100b6006c305800d010502de3cc86ab0d82016c1d8878b001a182a047c36d06a202f202bc69d0d7e0aac040402d80c6051a013d0c526a210a2011c02d01c204cc047911b004e4474011909300ae44841ab80b72632041a05bc465132e0f0c1b1928307de132202bc02702bd008e07090bb0046015c7cc800b278d015e870808f223604cc891802d093e000c02b80cc8047023c88d80e1005a008c89284bd22420d5c05b81079f32041c80a40b781ba02da011d0bb0266448c070802d093e000c1e88b450d9a47dc36386a108360eac0118f9901ba16b2011c0030045033600c86e8804f04cc891802d093e000c01383ab019a424c1e9816325bd03360168027011e265c88d849f00064a0c87090bb014e03347cc801900ba00c402bc6a10d6e015c80a4027811e446c0708003202a447c0a4909326323e6438a8027079a4a0c2e590e08293447c1b9808f223604cc891800307a61ecc072c73123ee1b8485d408f8266448c016849f0006052488e808f2242405488f80e51f321f3401386a1079e1adc89284bd07764382072c0e5011f) (ReplayFast.packedGroup 6 0x2cd2041c22b020200dc0c48759011a2cd433490ed010607ba0c4c6cb0203181c0c487c7031e19d443a841f1e6208bc1d1938709320ecc851825b04a20c34080418f8456433483281590119062633082d103d9020e0d1818f034a069c041416790ca0a9444a4101806e0a6c279918281e7066433f81a10202176c746819301e61ca42dd410182ce06840c98e2d0312055c0ce8ed7006e04048c588471076105c3ee418982ce0e4c0ad4177812a00dc819908282cf19fc07992f705b503ce0c680f303320674005819303d205dc0b38669024d059ea21906524b6059c101845b20fe0fb44a187ef1509059e8328e2d02ce104c1f641799b8e3724335417783261f0a0b3c137085e41fa079c19901e6064c15181e9036503ce0cc800b032638b43068091250e0684179803703d204040bb40bd95d2080c5714087879a294c23e821c80d7026c4558b4680b71cb42f483b6807b1034348400980b600f42bc8008807b002c004806b080e00f402d868102b2021c5b6872505ae41942db408780b600240ac8681001601ac203820305ae41949a6406b8016002483280e50012377c02d403d807a1f0c035800b01e501ae004803d00b6101c0058ddf097500f6832800980d6002c31d809f001205cc04380bd007a0aac0bc8b38817b15c41558b38810f002c31d806b013e0ab41ac400980d6062426b800b0c76027c70a82ab09be002459c406b80b638940358203010e102c05e800b14b502f600580870816217402d806b03be088c30f8403006e07140b582a50c7e222c3dc870b046e01d417980bc810f002c02d808711c6100c0e280f382f2039638282ab161902f69a383c6810f01ac101800b00b62df41568e25252501ae005805b010e39e4035846d1c81021e02d800b010e39e4035ca1d081626da02dc25900b608cc0798259044a00dc0b3800b017a100c232924900d502f619c840305e602f4710860d048e103c12f886701ca2e1212fc2ab1069091e3ef82ab054a252c49e893f0fca4684970416780b60964112824702ce12749004247806e096402d80f316be091c0ab8599149a1a0401b826f203109760058cec848f1a042b78ccb02cd08ce00584030c760424a4e81c5055605e413341679386103c66e405b80b603ce12f800b10ca0ab4079840f20ca293a079d0651255016e11981d304b203cc232805b09ae080c1218403006e091c30d92e10b32430c3dc87b707e61e0c3ca84ef027a059c7ad424791a6103c400423380b608cc4ae825901e611942de820309d618541c685930f7a332443c8360846700dc112825900b603cc11984650806091c207893f153e252a123c03715d629fc30d92e10b32379c3dc87b707e62aa43c1829109dd08ce20182ab055a08cc57589e301cb186c2cc80e48467103c3ee40f3801652741018e79048d016e26b8259080600dc02d89bb01e611b422f89a908ce4b8426f87b90f6e1e0c277816904665272079c05b04e20ab4005949c80b7135c12c8403006e119402d86df0c7e47443dc87b70f0613bc119800b10cd016e12c80f300b6117c23340f385c603ca12cc00b04b232341018953054a39e44b442598c76002c1e4895302f20aac3bb42259e6218ec33c8839044a1174201803725c21ee43c1825902f60ce46d68c8d20c205ac0ab87c284b34b843db91c70f7e1a4c31d86790806166476385c708e60dfc6dc4247854a09ca112cf310f45087623a8a588417433490083ff074a1272103c38103a1077e0ef940d17e5077e1018bed11c6284467382ad10b9074620686b2839b219401b906082ef20f41018846822f08d43ef40f98b0e184c3d88b7e80cb00dc31f4045808a00dc03292e10f7e03e42c583e281f3077c3c18569006e0194830816b0406074407c909f08b103e624f8011126e0a9408b4065808a07442b48037093e03e44a186130b0e081c008867f02ee07340324207821e03e607c857500161f7c022858b006e0ab4152892712e219fc29189ad023305dc2fb948481f3002c02280370fbe0a9407c857125c21edc8e387df0b1618ec24f82ad0a3e0cc433f821d0a62248c29485aa81f3162c24f897125c20cc43db89ad238e25641da867f043a116c2d540458ad200dc24f820700161f7c97087bf0d26011426c94a304120a9408c80f91e8625fa07cc045001615a401b92e10f7e1a4c3db91c70b323b1c2e384a10fbe0a9424f8119040634dc2c880f8808b00dc10381df03a21e0c4a380451385081e00582070fbe089410582a51cf225d2105c7df0ad200dc97087b7238e1efc349849f0b32528c7638a95054a3d9423982ad0232082c3ec4225806e4b843db91c70f7e1a4c30d87e112ce166426c8ec70b4219c415285c700ce07dc241826c840f002c01b92e10f6e1c448e387bf0d26074430d87df040e088c2cc8ec70b9219c43378bb0841715c44bd8c2d12f1081e0e88355128d077e30d803727410746153856903a6127c0e84065926e1f6c24f806503be2102032c61b2392512c3e592070b52169c03282b70e1e1b74154925883bf18ec24f840304ce0aa4152891919f21f7a0e8c00b0231073623b893f054e25b20e2c501007906de3758562805b04bc016416f8a7a171a0b1c5591c19044e1058112811f007c047415f802e34442374155854a222a013c6470b02009a0a4c59f0a76522a09bc949151a))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c1f8401d8cca00dc00e803b034e07ba01dc01d0cca17d42bd85f9054600dc10486130c22185c0bf8edf1d1e36ac72b85650aa600ec0ee8f91107e3434421401d8cca17d42bd85f9054600dc3098611032e06bc0d881a31d0636247508dbd1cc207bc01d81dd003a044441e40dd82e609fa069c0d306360cbc06e8de91d9a3b641e980508047184430a8022834f069c76f42118c2a184c308845b0da2387c259804304050836309861508b60214420420b841616942cb8d3884170b0c69841678bea17e43328617006e0a8c2bd8ea11e5216d47a3856d02cd077e03d82be83b71f4454b405980b211820e3c00b038b09ac00882c08383093c13141b38aa611e20c9c2031841029e10f86770aaa161c2f08e2d065638b42c385550cee178418885870aaa19dc0c9828b014d064e31b83e0814f19dc05381be810f021c52983a914a1038614580e08293019c1b792d48087167c29b84d50486019402193b302924b141f987bf08de1b943498e4f25ca521c1b680671d91056623a81d0805b04bc0fb926f005903fe64e8599193d02de0ab8cca81270cec66440738672219c05b845680cb019401b92e10c3e234c049803725c203fc039884a81ff024c07f90cd00e600dc97082a7055e39e4514808b199103fe0498073006e4b8407f81590382138ca30800b0569056607f809300e600dc32192e1082e05645ca894b010a27120acc5cf01ff00dc051c0650c3a4b8448440938146024c01b864300ca1874970821b1d51028e04980370c864b84094409384ea00dc97080650c3a190c0498cbb092603ac73c906503660e5c07f800b012a01e48294093806e190c201815904ee028c83291f5247a07140c9909f0125071638680928383346c0428b04837320ec04288e68367307420a87e480a3014476c411f823e23020ccc43b1e09030e0cc80c28243002c09041ad80fa140a0ccc2ab0a2503ae0758d131c5a002c5c9819917d6088c0758d13080610ac21e8443086e333c67d89b319424a5c316809b073201f494c92570dd611fc23d86cf0e261d5c2b180c5018e09347a483df00ba080428892bc8333002c0d68b9281d703aca0e81b31a0606640d985751a0506662b881988367080c0d6c2a51cf230ba0ccc2ad14b103ae0058b92815302a40ee81e31d1502a672881d91ca9014607a8dc680970dd41bc804b00a202a4075917e81530b147db405186ea0de405480508203197c16c40eb862245d2054c31122ba450c0ec903680a30dd48af914703b240ea025c37506de429c1ba836f234a1494898837506de45f418583eb06ea0dbc025805101b603ac2828527233244b4054801904861cf2075c3eb060d007e0058ba4801b19ec7178101043207a444382190cf6002c95886311c5a03ac00f8ee90c223b5c0c9832b17a210dc18c90ed041a16c4006818f175632dc6718bfd1a863474a4189c8831f063c8ad85c5230d063e2df85c122a5007e0808e35031e4ac47168ee9064a45cc10c9031003e45640e99031031a000c0fa8bd1254204340ad418f8cf638bc71680eb02034ac47748100830b22e46228381193d05de1c08132823f0ce4272811f108a11c20b6c00b16a50216005820303a60212079cdd11b8a170c6ec40e1815e03840798d7f08a6056a079c0af1c0e15940bb8e07011a082a070c0e10cfe1ec410f80af02da159474682f5065603cc0dc416d81c2087c3d8856505ea0702070c5651dae03840b6818525a205fc2a6418582c60c842a1416d81c2087c11f92d081c3038476b821f02da16ec6f0416d8382161c0bf40e1843e02bc07081b901e60cac5d140e1843e3b5c07081931dae05b40b1817e82db0c542dd808081c300dc8ac9031227e12fc0f9897d15622c4438086ff038e393c34681850006064c8858103021a1f0a052c2a71681020e0aa885c803701cc0b68ea30036002c0b688750ded006e041851d031201cc0cc82030f6a063c1798f310746107c171816d00360c340528742803701cc0c780e10332080c43185b10432241c00d82e3079a074c01b84d52566458c8d887810daa076c28b81f521f61ccc94a820f0422019c2d941998c2a06640d6846d026a06220d6c199085a063c179800b1bf9066676b819910ea2cd20ccc219035a03840c782f30f6a3cc417381b3035a107c03983a303320a340f6419983da06cc30082a30f6a063c17981ad006e01cc5fb800b02da18fc3dc870b00ea16c420f86610ea206647d482d483330b1c1ca81e9033205ac15293bd177906ce005816d011906b6005816d0565068668b89c111e629920ccc7df10ba219c20b8bde82db05b40c7c875270d06262c28418814b00dc31880a5116223ec4708d61121d05b60b68a6d1e62063a0b6c18902da0c7c79884350931063e6ef84988313107c0c483a307f20fdc300807320bd05b6039803902d90626187830d060a01cc0b6c289020308642e84083a16601ce761810100e6014c0c4800b05ea00dc0d640738cea020c76181010c720e8c30a8c2500e605b417a8efe80e7185433a80831d8601cc31c83a3184a3cc453686f9093101ce6c5842301463b0c04186750c720e8c30a8073184a09a493d41019d86020c33a86390746185408080a300e613a443f860e820319d443f808302023b0c274925e8313180c4d34101820229b484f8f31011a419424c41018f8a) (ReplayFast.packedGroup 6 0x4a4402080550c2e008c002801500661a8c94a8017037614d42a9802f1c7a397405d8116805f0074948801500661a8c94a802f1c56389c0fa8058805f170c30986110c2a185c05d87fd0fbe028c3dc8783007e271493f802f239900fe30a86110ffa185c3ef801d05560ddc8e68999139a252c4088487130d005e30b81ab03e617147238e83017607d482787de800b004c00080070082185430b80050356005c0488dd0802f199c32f86150cca185c2e280f0800b008c0098001003a001c04792910082015430a86170376154c00b80051c9a370c01980950d3a043434681031b3d005e00e86150c2e005c04a85b901e5005e00b85c3003a4a4401f85b91cc500fe086801d0cce1dfc3a386a10d6e0404091803f089a365a01fc5b91c05005e00e86670c2a185c71e8dd11cba025400b810d0202048c3b28df68047004c0208055000e185430b80231cf642946e88095030e043472e87471b6d008e000808f0082015433385f50cbe185433286170b8a00fc28281b30aa6008c74180a901e3168c076c3c5012902a630986110c2a185c00a817f0486055c28a403f808200042e185c50026001c047805501da03c400e929100661a7434686150c2e00fc72690a51b3e370c081810d012900fe00e929100661a8c94a80a9007e366c0fa801d252201660f0820e807f07d401986a3252a1a7434680591b8204740ee803e815300cc34e868d0d364a0400e86150c2e025408680fb015200fa07dcd9b02ba057c12182c701f503b60d581d88027000400e8007008201540df85531daa170c0d740018002004c00e8c408027007413a92f0800b004c6cf4001803a001c04792910082015430986110c2e03b413a82c70002001473781f7042e1c0470087c91b3d00160fa82170e02380472787c90066001400a80fb1b9609142868dbe81f713146c886ef1b5d03c600980171b3503b600e8007011e4a440208055000607d407680af0f1d03b630b88670cce197c33280bf02f20054155853e817f185430b8090811f35b4144800702e603b46a986150c2e0254308808f01e236040bd80fb0209023e0038d7d017e35cc0b980ed1aa6185430b8095021a35d40478d4e81e301540768d530c2a35b400e8317047606ea076c61702e6219c02080551ac607d401480071afa019c30a819f080603b45da80f104020dbc0d3874f027a0aac10a41a79ada067c05f8055034d080630a81730c2e219c0768bb501e235b40cf8403017e01545c881a7806e362418b81ab034d03c64ea807d198503b60cf80f101da35b20cfc173017e35cc2fa86110c2a19946c083b101ea33041e6857b001103c603a80bf1ae6001c6be80f1069635e2078c055003a42640b980071afa01546b18029008207d46ad86951b0a199c32f86110c2a154c0cf8d75062e360407884d107ea2eca0cfc173000e35f402a8d630082019c40587450c9e16e46c641738082001c6be85c50b8636240b98d8c817f001c8314041800e007475b8d692522067c35086b70d3a1a3402a8e670c22010410080bf021a3a9c10d87fd043a06ec2a9821f1d76225c108421f803a0c8c75787991b4d087600e8ea7035600dc760421b803a039c06780df1d7637943c88e30817f080430a8617017e0252100c007003a3adc6b480551cce4a4402086150cca185c6e28201017e00dc3ef8ec105563a9c0d5838a8403199c09340bf803a0a2475340b3880e03d2020c19f0d3a1a3434d8025003a02bc75380411b8a02fc05d80b31d7638c46f282c71d5608040c18ebd04ea1f8a020c0af003a184c30a8617012a04346d380130f320104757834905ed067e00e87c91b4d01560038055033e07ce01b8f36833f067c76a40558436077402a41d5803a3b0473081d51d41015610e819f043600740038055252200dc7608e6103e63a8210ec21b003a001c02a9291043a3a9c72b8e8f03e71dfc0f986a3252a391210ec01d0436395c75381d51d1d086e0c8819503df00dc76f41e9806e362202ac03700a9077600e80a91b4e366c0ea8da280ab36240cf8d6c807701540194007800e00ea0d8c0090ecd069e6b98d751abe1ab46b14055803a017c02a8da6807700742fc861703d200ea088c29706b5001e0888007032217c40d585f5061214bc00e81a7006e16c478d8f291b123b047418f471d8a0dcc02f9348832f373c2858dc2800f00dc00341878c2a08ea003c1110cce197c30a8665000e0c4c0c385a3051208ea0c3d0a505120442003c1110cce197c3328187032e0cdc78680190362168c0038dff01b6064400e8ec100be199c30986110c2a185c7418ea10f0e090c28681250a2906c630a80e70475001e78d81b1000e064474140078166001c0ecc5b91e8d06c62fa85f127f5065e0d58110830f04440d58d88822304446b68ecb030e065476f83091d9a065c2828507035f3b8c2da81a78bea19942bd41979d960c24766801d1d4e017c6d58f091da1061e0888ecb003a0c7c0df417f83ea061c15e4111822200747538d6d1dc607e400c817f1dbe170490e8dab03b23a3a0bfcd6d022206540018313003a3a9c02f8ee30c663b32088c01d022206fc0b9c5530b7104460ca811102e60634282801d1d4e35b47668ed1003224120b9c2e30cce19941b386130c22062c76f8dab1da20d3c6384111803a184c30b8313037e24ec14e817e8077)) (q (ReplayFast.packedGroup 6 0x7433281ea800f005400b80f5006e004c0028001003a184c30886150cca185c00387fd08122dd465881b51cc205c40f58136802f00dc0028019000100560028017002a009405f8001000a067400986670bea17c432f86110cca168c6e9832b06320c9413e8197120d005600080ef0029009600281b50001005e0028001036a001c05f8665003a07c40038013000a000433386130bea197c30886150b46005c2178777033a1dd40d98af6802f00746e08dc503c602b2009c0370002001400980e9004a06d400b8f41005e00c401682c71df500c630a86670cbe100c2638128805f185400085f10bee0cac18a8f3d07ee20e2012c005002616540128b910e9e00dc016c13d000206a400e81b5033a3cf47608e611d060cac0fb80291e6e052492e86db25ce37fc121833e804b005c0028001002603a42ca803725c21efc3498025000a000400981a901d2007433281f10419009620180010c2617c430886150bee31941bf8393062a0fdc0bd816f1919005e2ca8473002e00dc5724017803a19940028001002606a40f580e90c2a005c01b8025036a0752012c94b082a2b7200bc0050002005c0da8022802f004c33384b90229004e30a85950c2e004c2398017006e2b9400387a900f100660da8f3c802f004c2398615000a165400086670cbe199400b802d0032374c01280370b462b9419684d102510096002802d0032005c0128000805b1ea400940178026001400086150c2e03bc19780170f52025200bc65f0cca199c01040138026199c092401581c6374a009c013000a00042f885f700320054196832b062a0fdc00b80371e823cf478d83cf01e9009606c935e802f000430886150112374a00ac0050032004c00086670cbe199400a80ef065e005c010c0370b45005e30a8617006e4d6445c936d10b900560028019002618542ca801d0c2e005400b80211d7638fc79d8f2f00ce0dbc72188b910ba1bc403f881514c200b43a740218c2a0ec479988b8802f006400080391ba6000433385f10cbe184430a86650bee19e41fb80370636168a00ac615002a3ccc45c80170166373200cc0010c2a185c0718094802f185400085f10c2217dc18783f7011100560008f07064e008a009c0010cce197c266832b09950016000801d0c2218547538005002a3b7c009832b06320c9476a8ecd1d96019c2e28039088a0f344ad92b70e8a202c1a88daa8027000401c8ed90c22185430b8012802b000430886150c2e0cbc76c8007002719e41e6809100a1001e01c8000800b001476a85950002199c32f8611006e3b7c18d832f064e3b342688ed9098e3b2c0698473000e1ff46bd8daa800f000476c85f10c2a17dc572883919b2100407b8050800b000419681ee800300040028393000e199c08a4007802600540028001000e0ca400b80371e81005e00e831d0622100c2de86110c2a005c42783cd2616025c01980211d5e3ac400c82dd06f20bf439a86a5007500860108379004a3b9c3d980fd187100961bc805f027a07dc415402180be00947808eeb187204f40fb8e010426012c95f401786520c7418880af01b6039c01b86670cbe199478d8f0d1bfe168c1bc83d70041001e0038001002e0b8c68740178bee17c400383f70c2a000400283930c2200dc05a8f07063e3cf2003c0050002001c00b802f056217c42fb83fb003a199432f83130bb216541c783930c26184430a80371e7a3d046ff80dd03820f441728c93239a385200bc5f10bee001c1fd8005061200041c783930026005430986110c2a00fc0188ded1dce3bcc1e880dd002e0704172827b0406324a018c5f10bee001c1fd8001003a199432f8005062617641848013002a00c46f88eaf1e0e017c05c8017027209ec74d8e7280630004002801506120c4c003803f027a17c42fb83fb071e0e4c012801d0c26184430a8019006e3cf46ff8ec107a202e406e81c100be07dc1728031192a22e434d84810e1d00fe2f885f707f618541c985bd003a184430b8ebd1e763c2c77b81f7013e0aac1094007800200740028309002600542de8033000e3af47858ef700be07dc34f8c38806709548454007800a00540038001000a0c4c1c980130cce185430b80371c8e03541e290d8800f0c4c003802f806e436a003c007004700dc79e40078946030406686a10d6e001a009c0050002008c76d801d0cce17d430885f718820e4c3d5802f0026035c0288ed9079a11540d8402f8726007462086670c2a185c1e2815a804717c42fb802f00460fea017cedb1bd2001401783d107ae3b641888ecc805f005401780b91b561f3434d928d168a3842017c001000a005401780af1db20c4418e8ecd10de3b2a017c6110c2a213c76c4015800a17c42fb8d85002a35540178d8107f60f4407a8d530002005c30986110c2a0e4c06e8d6d01be356c2518cd704f6080a017cd85002a355409d80050002184430a802f109e02bc188831d1aea35cc1eb83790f661cc48fb8c97050a354a017c01500470014188930a802b001400a80231b020ca40f440238002185430b8017079a03d40488d52802f184430a83930cf100566b68d85000a199c32f861501b603540678d811ab6132c6a984a301ea22e41e783b11aea0c246b94013803a033c0658c40800f04c40a7400580020074347400180020a2400940018026000400e8007011e) (q (ReplayFast.packedGroup 6 0x1b9c022894080ff01fc04280d1054a20ba03fc085001620a203cc61b0c422a8a039cc2d002d01c66028c0116462f2a029c65b26f2196c02981a503d9014e03880530cba0b1c092406da5b634ba034c07b244a10243a94049879a00dc034804917f623f463c862100da18f43dc87bf0f821d2c3b486930df61cec5509343047a31fc2cd859d08e604c40318a6d2602042c659927d0d761244823848f294901b62018411082e32cc4e2801b0746359c67383d8809301b403988a70b3200dc270804923924dd40fb838508e611dc0c180170dfa30b451782af1c8901ce2018411082e3124022801b0746339c6b38cec80db00dc290406980d20a94009406980da0a9c034406d8b3200dc8654069806e127c5e48a9d00360e0451c8048809f005c0278f5e80bb166401b8df50012315c1c08048800f4d0c39d8aa106fa07e40034001800204d202cc00111a9015e00088ce80ab00042a0400f800219aa002d4510f6a3cc400b800f00aa0e3402c800b000a020c02b89b6800b001402c820300aa002c0078dfc80b3002c02a800f05250156344825705de11ac1b3800f0b22160c045858d00a9003e23582ef001e01640e5836680b31a24007c38d1e62005c00287b5001e16342c885830b12017410186a9001200dc027863d00b233b202ec00f0b220c0a02cc7c10df61edc8e380370012339c11681a100b2468468d8a69247e271202cccdd1d8e338202ac00503260712028ce0b19910016177846b06ce160c005859104720e340e2800503161ed42c18009006e015400582ef04ea462c21c8299261a014404640058b1216442c18661071a1ed401b858d00b2160c01b85910cc20e342c4858d0f6a0214002827500b901562c885830cc20e342c4858d0f6a14d42a9805504ea0164042800500bb34ac6988d3504164062002c08500ca1edc8e387b90f2a001426e820b0ae6070c73c888e800b23340028d2d152a34ba02cc0650f6e471c02c805d119a00145898a95162d017613a80650f6e471c005805d0b2e4064049405d96422b9c580847d23c101665888b191612010c58e40558b22160c1c68239038d01461778f1708d60d9c61581cb0a65012e1558aa8808301a400b403b80fa1c242814033810e0ab458f4031812629e45038ac51d09009e91a8450800f4d0c11e8007037900763f9897f028226d200bc01d244603ac00e8121006219242ad881f0aee38b4a06843d002e002c5bc801d006203ac324855b103e04842bb940d1c5a10f400b82ab03fe2b7a00bc01d1c5a100c01980a7002e009c1d6818505fd009e00e8e2d080600cc09088b917c2009c679800b10ba00ec15584dd15da2b5c67a403b873206dc99e40279c5a0a0c774802710ba05540ff8010802f00740538595002e33dc2cc8d9519e9005e312801d1c5a100c053847d002e1d5c37687210e961f543bd8673095612a4158813f030a0e7c99e8b8f26862d5a00bc47d003a029c275803b0082167c00b8c9f0ad6484a020cbe5244e326a01dc5950c4a007405393911b2a0be41ed80fe8067007405389ab133626c44bd838105fe04cc2ca8d95135d00c600e88a10016000401880eb003a04840198e2d0cf65034201843700762de442e8b1f0fbe2da45958b2d117a026c1cc8b4307ba203c3ab8ca316ad00ee000801d1c5a10dc201940d0cf600cc075812100762f845eb8965179a11f41d6929700fa0a9415585950e9638e45dd8a990ef20ac440784a9095e2f141c08be8807700747168437281a00cc01880eb00760aac56f828b007f159c006403b8c4e088c00e8e2d080600ec4ce848b09122be404d933d00fa0e6492b87490d9e1c4c34580c5018e3d2412684db09aa017415c83a08077189c00e8e2d0806125c01d88b91356026c036403b803a38b4201867b0076520c08d80012906189c1118121101e25ec172802d04ca359415882ab0b2a135c49f9011135d00ee00e898b01362f6a019d08f003900c6075801d198e38b4a06843d086e26b46788c9900162e24a4182a517c6066c613402f8ab6160427d402da59638dc78240258562146a011c2091e85007600e800b10b60a94444401d803a238406888d680434b843db91c70f7e1a4c30d8e1d09b252848cb921e803b1ec4470812106aa002c00e80c301f2524a00ec8e106aa002c470803701d6048406180111cfe1a040398ccb28dd006614486810f3a151456a887c802f2f8c0538be8802b19fc08f401380162ea2003c067028a12c2002cd15010a2bf2000c5f70cca185432f85f10cce0004003840300260cb418a80150002004c1968005062a505400e86650cbe176401c80070c2218540bd81fd022206747718ea70b823b7a009c0010072199c30a861701da000401c8005003a184430a865f0cca17740038013079a05ec85280f28027000400980070806001400e86670cbe199407a80511bb2373407981a9033a06d46e08dc309da168a009c001064e0c3c00384030cce17c432f86150cca17dc0098015879a0ff407a80f70041004e0008039064e00141879415003a199432f85d90642001c308861502f607f4088819d031e3b7a003c013000e008c009c01500260014a0a801d0cca197c2ec8166802b0cbc000401386320002003c001036a3b62002c001000a06a40008007065e001407780150026184430a8617006e005c0ea8136802f) (ReplayFast.packedGroup 6 0xa1c1558b0b1286107456140038a660d540058025111e0a9442f400180020d5400082191e86006408680250006008422d802b004e00dc0328031003a270a018c027004200ac01880250006116c00081d31cf201943e086fb0f7e1a4c01b80251116303c44680071869009e01580250006008422d80270f7200d44e18033195d00d601280030042116c01387c10df61ee40158019006a00cc4e289b512fe01740834035804a000c010845b004e1f0437d8019196622e4624805d268611f46454033800208640248099007500c6152804880573b5c0004021a0ca0062001c00106aa000c00cc049055a009440c4003800219d400082190512054c16982b10f1a1b9c01b8049055a006405781d3004a01dc9bc80390042154c0ca80a30b62000c3e086fb00563ecc872915b0a96082c098806c805700dc00081d3004a07d401590eb1f16082c61d402b80920ab400081d3004a018c10787030d6e011c0a384110262214401a40219f7a456487493210a96017c351804d0141006601288bb06aa000602d804905560004208801910750006000802b079205ac02482230c42006400582ab054a19040d687b70e2219bc0188037012600cc0108e49008a073a018c02b0c4201243208001079205ac2818075035a0aac00c800b0b021394018805108b22504749804080a30aac15680370512157c01c8fbd25e640c2018c04900160f647779250805700dc028807f00ca1edc8e38019001600ac11780111c0a00c2015c06500920a9400c800b00660aac03c805b0f6e471c3df8693000229e4041882d005610444968e4880ff1ec4000407980021ec400c800b0125016e00c8001001612ec3d8805a80a30124a268001079205ac00c804900a20aac5518a9b00f24b8420887b90076140c49a80751ddd01462128048803300043d8801900a2000402482a5055600dc19c800b0d0201fc73c8a79156a02dc559407f8d0200dc30d8339079205ac0338157292e0ac446c84030bde140a033c2ab055a00dc0058425164a281c40180208033012400581fb00ce00641ec82ab0aa22a8a00cc001067200dc0288049001618841e4863f02d61ee438583d905564ef4590807d0032252a033c00b00020d041ec40518092513c000800b00a20d0425d40518002019c27385490016014415883f30b2a01fc0c8852b054630ca03fc03700a20ac496d847300020ce4340861b009201fc0ab92410f3a0dfc104814d15b101fe00584ba80a3019c00580510b9a12ea028c00109ce002c0284067806e000419c800b0b6202741f982b10792157c8c98051834636d425d4001809200949ef805120ca0124033805100fe18ec0128049155e0aac0088afb0822009c6b787b90e96411c0be8017017a118c0898c2d00022b0c2399343161501fe0288049004a01d403e82ab1dde250a033c0251cf22aba028c049004a27a2024c04906aa01443424061806e19640058a79051e2c9426c8061280e152403381d703ca4072033c037001629dc413802080c300dc97087bf0d26528426c80670dca21540b28bb880a30124030834100c211a4005804906aa01446648e7f02490186005805100920d543d8809280a3002c028885680b7002c0088c3280a3012402880610016219c1a0805a80c3002c028886710ba0184039cabd002d018630d8411246a1edc8e385a10f821bec3dc87690e96009423b83e7270a4c249a18ec7059d017691a87c10df60e049a18e0b08e601ca02dc8650b3213641f98209056236d2028d0650016217433f86e702a201242c3835501f2058c08c837f00a2005a024c00b004a217a021c02508fa0d149048a2f0702299a01acc79268634e2019c865140e0aac0088ab2805719fc76b85870aae39e408c8773002e020c1528ab3154e2ae4a4a8aa48053009447b401f804a299c156801e80471364011802500920172012c00b0052182403f8acf040600dc03287b90f0600ac3e1816b09ea0b8c830802500520e941d1860d039a1ce403a8b4b055a0f2c0198be714e500ae10180650f721e0c01b8025005201fc2368035005605a40e6873900ea049a01ac609159d00a603f8f2b001601fc275816b005200dc01a85df09a613c437187bf014500a60058025006e080c03287b90f0613d483081cd05c61ce403a82ad07222072012c203004a01943dc874b0f0600dc021802900b60b9439681e700ea178c11a81c900c100a603f8f2b010a00dc03287b90f06010c014816b20c239e460940438cea01fa014c0870052062403f4029810a009401480650f721e0c01b804320c241640b5909f054a2d92021c0650f721e0c01b8043190205ac0f34029810a009403287b90f0600dc014804302d6079c4564043a13e29aa014c28f004a021c03287b7238e1efc34987b90f0600dc03f81d320c205ac3e1909f20ca086404182a50e5210444338029125900960448085010e313c0128c09054a05b2012cc530086312c30d80650f7601fc11781db189a39dc01290bc811339e4045800b0112021c03287bf0d2600dc03f8c1b20ca22e439d8595011a2ddca5190bd10c9023603287bf0d2600dc043800b183601fc044906511721cec2ca808b054a3074a5190bd1831022e0058c17010e002c60d804315fd022600580d12699021e76b807e805705ac795807e805300a4015844f10c102160c0807e808b)))) (q (q (ReplayFast.packedGroup 6 0x10c3ef400f8002008c005940d0fbe228442e800f0036029c9fa8ba9004e2cc400b801100d5006e000801b0016228472480010016219401188a110ba38b420181770125006e0008025001e002c4328023281a1f7c450885d1c5a100c33d801b070205dc9338ba90092207c2c78019000e283200dc001004a003c0058865004650343ef88a110ba38b4201867b176e2e940ef881f0ab6163c5048b3700361dac00340258002003c00588650046228442e80151c5a100c5b680a716e605dc5bb400f8002002c4328023281a1f7c450885d002a38b4201800f16ee05dc5b9801714fa0abc9fa89fb1652004445e8b3e802f00042b080230016228442e8e2d08061cbc810837f0255003e000800b10ca135c011940d0fbe228442e8e2d08060e64172828127a614d43a492b10eaa003c012862d283e4794110822716a2005c00c8a0c802f00044508017002200346f18124804b000429a92b100162cea007c001004638b420193d30e961de43a487550016228442e82810a6a4ac417281990732135ca0687df0c4a11f40168045001e12a490984ab07ba081409785a7052201bc0b082290706213408540238002002ca0687df008600040058015003e2d9c0048b55114221747168b810702008c17182e516fa207c2ad889310ca00944668597051616c48c38311031a0202011c0010016007c5c09333003e2334000801f001650343ef88a110ba00545b3800916aa0e047168403007627f433d85670516006c0068b8514fe20cc1658b7d08ee001c2c080110149002600080090046002c33d88a100b200ac5a68001005200540058009281a1f7c450885d0046361c432803114fa00945438597075a2a3a018c001001622840048577004619ec02c8c210002002c450867b001201646c3886502ea0a9c9998b4880530004004802b0aee008c0058d8710ca007c5be8a7f00522e02015c0011dda158400d40298002007c0ba93331199008e000867b00a60152004c009004e0bc401140278002002ca0687df1142217400f801516fa2db4501814300d2423c5984025a6660002011c001273615742fe9312803b2284000400996e2002200cc14303be01a459d40098002007c00580151142503442e87df00122e045b98a09028601a48478b368013008c00e800128fe002ca0687df002a0254450885d003e00244fe8a050ace14dc8418a0d04920eb2004c00128fe002ca0687df002a0254450801f0cf601ec2b3931b210602ac24d85372092420400c800880470004005801513f6008614580010016005400f8b67281a1f7c450885d28fe2dbc1a38b76803f488c000401d8516000200dc0010bf645aa00cc09b11990056a28800080270004316809b044638b4201867b00fa495c3678713018a34f41254009919a2fbc23e8bfe800b159c000400388fa081a000c04d00120ab4002801d0006000400440038462000c01c400f873218943454007802e003a002c0010065000e155801900034194039842d1dae000c0098001005600540028e79000d0016010833d08ee07fc02084d70c4e00142f6822120960a7c37982b10faa385a009c001009e00c2000c0010b22016456581ec800300ac0ff80410052000c2cc8001003e0cf4740864d004e1e5c00d871f0e9a00dc45c932f1aee05ac03a8235048200d2000c00303fe010426b8b230026008c00d8025073611dc2de82a105460ac4110822f1dba189c0004013964616f41ce86250026504c3e740298b7a0622002c021067a302c023839b0052006c002404f8cfe015a00ec2ab055a0072004c2a5001101360058034802f118c00b40498caa005a023c625090901162028264805f139401740438016038201dcef1245a0ee2009c021002611f44c48a950076165485e8002800300040384041800223ea01dc0010a5900e6000826a806f00041294035800221a2019c001104100c600089128057000448b4029800233aa013c00119ad00960008c508047000462e40218002320a00fc00118d9007600089f080330004423401580023492009c001190900260008898800f0004602400580023302001c90f000300040018005000e0d544888e7f0ea1001e0018e79000e0014000800b06aa24441ec8a0700ce0182003c0050006195c00083390cfe46cc2c383b51eda3ddc00a85ba800b001400582e9000a000c0008007004a0972003c67f0cfa052a002c0031cf2000400c8009003641940e98025000a1aa471281090c821efc3e086930df6041c01b801311fa346c63c80071a71004e00c8219053a000400c80090036419401280051c4a042435486410f821bec08387bf0d26074c00980251a62345c47a800718e5004e01280010032002400d86a920ca389408486410f6e471c3df86930f721da4002801318ea3374798804e8027074c012892d00462392004c0190006000400e84ff006e39e400d80290d52002431e87b70542471c15880131c3a007a009c0250025007600c80250002007400d80270042004e9ca8012804f000400d82190c760a2479884390892125c8c4829d0011008600080050016009435481090c821f0437d8a5b020e010c707401d9cf2000a00cc025001633b48328001000639e4712846d199a000400280250016005c0dc80191662219c0098b5b0fbe188423b8381082e482200cc001000a06e400b800b004a) (ReplayFast.packedGroup 4 0x400588a110ba005c1c08011004650343ef801516ee13f401e40178022002c00a801b00322ddc00b8b7280371ec400740198022002c00c8ba9002e2e9200cc00100460e64008800b281a1f7c450885d1c5a100c33d93d30e921d2c3aa87790032006c5db80210c4a11f413c83dd095602c472f401b8002002c9fa801716750066000800f002216143298023001650343ef88a110ba19ec121941f0042001c01240118002008c00588a110ba00547168403002200645bb8b7307020bec9998b6e8033000400c88a1001600440078653004650343ef885d1c5a100c33d801b0052156c449858105c6001c69484750e9248bc3aa8381283e2cda014c0010036008c1cc88a100160044a0687df10ba00841c0802b266600a2013cba9004e2cc2015c0010016228442e8381004638b420182fb11ba2ea2014cb33175a009e23e81d0804300040118399001650343ef88a110ba38b42018bb7174a2cdc23e92148037423c00040198002002c008802107ca000e000802307322284005940d0fbe217400d8019141a000c504402180020044005801513f600845b940258002029c013800f0afe4fd42b08023001650343ef88a110ba38b4201867b27a600643a589391419006e0008023001650343ef88a110ba0054594801913e90046000800b281a)) (q (ReplayFast.packedGroup 3 0x24450940d10ba1f7c011800316a62d941d6800728fe2d742cf804316c1001e000800b00060024a0687df1142217400a8b5300462d941d6847d0732214c00f8e2d0806191c13c8b27013622f40e892130d5e0dc43ab875d0e420ae415d874b0da61dec064870f02161d0436c83891e8a12ac24785bf01564232001c001001e00442c286530046002ca0687df1142217433d80170b7a0e0400c8399003600840018b3b02b2001a010c0010036006400b800b2562207c2a7802b1759006e000802300320e6400588a110ba005c1c0800f281a1f7c716840308fa0bec9a187790e963c1469482e3005e009c4528ba08033) (q (ReplayFast.packedGroup 2 0xfc0004007800200542b380050016003425d40058002001c0048005110e1804a1a80010012221c300819b0cf64c5416a40098002423c00085670002221c3188003001a0024152804a801300040068015001630cc000800d00060a9400381530006002c3f280131521001e000940d0259000e000800b002a) (ReplayFast.packedGroup 1 0x20a2c0008003001619ec002801d2446001c004800d00fa0ab440b83d91cbe0392006c00100125034002810e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34725 : (runProg 6 (evenMask 217) (s34725,get4 s34725 0) p34725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h84 h96 h100 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s34725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u69 Z4048 69) u127 127),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u1 Z3 1)⟩,⟨(R u7 Z1146 7),Z4945,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,Z5504,Z2241,Z2241⟩,⟨(R u121 Z2957 121),Z6228,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z461,(R Z4365 u127 127),(R Z7134 u28 28),Z461⟩,⟨(R u96 Z1432 96),Z5200,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2409,(R Z5749 u127 127),Z2409,Z2409⟩,⟨(R u126 (R u96 Z3306 96) 126),Z6440,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z615,Z4693,(R Z7512 u28 28),Z615⟩,⟨(R Z1790 u36 36),Z5295,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2611,Z5826,Z2611,Z2611⟩,⟨Z3547,Z6602,Z3547,Z3547⟩⟩,⟨⟨Z917,Z4854,(R (R Z7756 u28 28) u101 101),Z917⟩,⟨Z2044,Z5387,Z2044,Z2044⟩,⟨(R u126 Z2803 126),Z6014,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3775,(R (R Z6767 u77 77) u85 85),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u69 Z4116 69),(R Z6988 u70 70),(R u1 Z44 1)⟩,⟨Z1235,Z4974,Z1235,Z1235⟩,⟨Z2271,Z5552,Z2271,Z2271⟩,⟨(R u57 Z3022 57),(R Z6284 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R u69 Z4524 69),(R Z7255 u28 28),Z519⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5219,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨Z2459,(R Z5767 u127 127),Z2459,Z2459⟩,⟨Z3355,(R Z6486 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z4742,(R Z7592 u28 28),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨(R u100 Z1857 100),(R Z5311 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2651,(R Z5846 u127 127),Z2651,Z2651⟩,⟨Z3620,Z6652,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z1006 84),Z4871,(R Z7820 u101 101),(R u84 Z1006 84)⟩,⟨(R u57 Z2102 57),Z5403,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2833,(R Z6052 u70 70),Z2833,Z2833⟩,⟨Z3824,Z6815,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4237,(R Z7032 u70 70),(R Z269 u5 5)⟩,⟨(R Z1339 u94 94),Z5017,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2287,(R Z5585 u127 127),Z2287,Z2287⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6336,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R u69 Z4580 69),(R (R (R Z7356 u28 28) u77 77) u101 101),Z564⟩,⟨(R u96 Z1580 96),Z5261,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2495,Z5786,Z2495,Z2495⟩,⟨Z3415,Z6526,Z3415,Z3415⟩⟩,⟨⟨Z765,Z4777,(R Z7660 u85 85),Z765⟩,⟨Z1888,Z5331,Z1888,Z1888⟩,⟨(R (R Z2691 u20 20) u36 36),Z5866,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3689,Z6702,Z3689,Z3689⟩⟩,⟨⟨(R u84 Z1022 84),Z4890,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2180,Z5427,Z2180,Z2180⟩,⟨Z2885,Z6114,Z2885,Z2885⟩,⟨Z3863,(R Z6850 u101 101),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4293,(R Z7070 u85 85),(R u7 Z341 7)⟩,⟨Z1387,(R Z5041 u127 127),Z1387,Z1387⟩,⟨(R u126 Z2382 126),Z5728,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3201 126),Z6394,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z585,(R u69 Z4644 69),(R Z7413 u28 28),Z585⟩,⟨(R u1 Z1672 1),Z5278,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),(R Z5806 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3471,(R Z6564 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z819 1),Z4797,Z7727,(R u1 Z819 1)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5370,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u100 Z2709 100),Z5976,(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3727,Z6744,Z3727,Z3727⟩⟩,⟨⟨(R u30 Z1087 30),Z4927,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2214,Z5481,Z2214,Z2214⟩,⟨Z2930,Z6184,Z2930,Z2930⟩,⟨Z3989,(R Z6887 u70 70),Z3989,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u69 Z4064 69),(R (R Z6934 u70 70) u85 85),(R u1 Z11 1)⟩,⟨Z1182,Z4949,Z1182,Z1182⟩,⟨Z2246,Z5532,Z2246,Z2246⟩,⟨(R u121 Z2961 121),(R Z6240 u77 77),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z482,(R u69 Z4392 69),(R (R Z7178 u28 28) u77 77),Z482⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5204,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2418,Z5754,Z2418,Z2418⟩,⟨Z3322,Z6448,Z3322,Z3322⟩⟩,⟨⟨(R Z623 u5 5),(R (R u69 Z4708 69) u127 127),(R Z7528 u28 28),(R Z623 u5 5)⟩,⟨(R u100 Z1845 100),Z5299,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2620,(R Z5831 u127 127),Z2620,Z2620⟩,⟨Z3563,Z6616,Z3563,Z3563⟩⟩,⟨⟨Z943,Z4859,(R Z7763 u28 28),Z943⟩,⟨(R Z2053 u36 36),Z5391,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2812 126),Z6022,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3782,(R Z6776 u77 77),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u69 Z4192 69),(R (R (R Z6995 u28 28) u70 70) u101 101),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1256,(R Z4978 u127 127),Z1256,Z1256⟩,⟨Z2275,Z5561,Z2275,Z2275⟩,⟨(R u57 Z3032 57),Z6296,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R u69 Z4532 69),(R Z7280 u101 101),(R (R Z543 u67 67) u73 73)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5226,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5771,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3373,(R Z6496 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z4746,(R Z7596 u28 28),(R (R Z704 u70 70) u94 94)⟩,⟨(R u100 Z1861 100),Z5317,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2660,(R Z5852 u127 127),Z2660,Z2660⟩,⟨Z3641,(R Z6666 u101 101),Z3641,Z3641⟩⟩,⟨⟨(R u84 Z1010 84),(R Z4875 u127 127),(R Z7836 u101 101),(R u84 Z1010 84)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z5407 u127 127),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2840,(R Z6060 u70 70),Z2840,Z2840⟩,⟨Z3829,(R Z6822 u85 85),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4249 u127 127),(R Z7043 u28 28),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),Z5021,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2306,Z5711,Z2306,Z2306⟩,⟨Z3118,Z6344,Z3118,Z3118⟩⟩,⟨⟨(R Z571 u28 28),(R u69 Z4596 69),(R (R Z7360 u28 28) u77 77),(R Z571 u28 28)⟩,⟨(R u96 Z1640 96),Z5265,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2502,Z5792,Z2502,Z2502⟩,⟨Z3427,(R Z6536 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z780,Z4782,(R (R Z7675 u85 85) u101 101),Z780⟩,⟨Z1924,Z5335,Z1924,Z1924⟩,⟨(R u84 Z2696 84),(R Z5870 u127 127),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3707,Z6712,Z3707,Z3707⟩⟩,⟨⟨(R Z1044 u5 5),Z4895,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2187,Z5458,Z2187,Z2187⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6132 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z3875,Z6861,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u69 Z4308 69),Z7079,(R u1 Z389 1)⟩,⟨Z1391,(R Z5046 u127 127),Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z5734,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3207 126),Z6408,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z589,(R u69 Z4656 69),(R Z7451 u28 28),Z589⟩,⟨Z1732,Z5283,Z1732,Z1732⟩,⟨(R (R Z2556 u81 81) u97 97),Z5811,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3501,Z6572,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z830 1),Z4816,(R Z7739 u28 28),(R u1 Z830 1)⟩,⟨(R Z1976 u70 70),Z5374,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2719,Z5986,Z2719,Z2719⟩,⟨Z3735,(R Z6752 u85 85),Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z4931,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨Z2222,Z5485,Z2222,Z2222⟩,⟨(R u57 Z2945 57),(R Z6194 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R u69 Z4008 69),(R (R Z6891 u28 28) u70 70),(R u69 Z4008 69),(R u69 Z4008 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4088 69),(R Z6955 u70 70),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1204 u20 20) u32 32),Z4959,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2254,Z5537,Z2254,Z2254⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6254 u28 28) u77 77),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u69 Z4404 69),Z7211,(R (R Z490 u66 66) u73 73)⟩,⟨(R u30 Z1448 30),Z5208,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2427,Z5758,Z2427,Z2427⟩,⟨Z3333,(R (R Z6456 u28 28) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z654,(R (R u69 Z4720 69) u127 127),(R Z7570 u85 85),Z654⟩,⟨(R u100 Z1849 100),Z5303,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2629,(R Z5836 u127 127),Z2629,Z2629⟩,⟨Z3572,Z6628,Z3572,Z3572⟩⟩,⟨⟨(R u84 Z998 84),Z4863,(R Z7767 u28 28),(R u84 Z998 84)⟩,⟨Z2070,Z5395,Z2070,Z2070⟩,⟨(R u126 Z2818 126),(R Z6034 u70 70),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3800,Z6799,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u69 Z4212 69),(R (R Z6999 u28 28) u70 70),(R Z163 u36 36)⟩,⟨Z1288,Z5007,Z1288,Z1288⟩,⟨(R u100 Z2279 100),(R Z5571 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z3047 121),Z6306,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z547,(R u69 Z4548 69),(R (R Z7297 u28 28) u77 77),Z547⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),Z5777,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3380,Z6506,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R Z4750 u127 127),(R Z7639 u85 85),(R u7 Z714 7)⟩,⟨(R u100 Z1865 100),Z5321,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2664,Z5857,Z2664,Z2664⟩,⟨Z3647,Z6676,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z1014 84),Z4880,(R Z7842 u101 101),(R u84 Z1014 84)⟩,⟨Z2151,Z5413,Z2151,Z2151⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6068 u70 70),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z3837,(R Z6828 u85 85),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4260 69),(R (R Z7056 u77 77) u85 85),(R u7 Z316 7)⟩,⟨Z1370,(R Z5028 u127 127),Z1370,Z1370⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3123,(R Z6354 u85 85),Z3123,Z3123⟩⟩,⟨⟨Z576,(R u69 Z4616 69),(R Z7375 u77 77),Z576⟩,⟨(R u96 Z1652 96),Z5269,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2506,Z5796,Z2506,Z2506⟩,⟨Z3434,(R (R Z6546 u28 28) u101 101),Z3434,Z3434⟩⟩,⟨⟨(R Z784 u32 32),Z4789,(R Z7690 u28 28),(R Z784 u32 32)⟩,⟨Z1937,(R Z5339 u127 127),Z1937,Z1937⟩,⟨(R u84 Z2701 84),(R Z5956 u70 70),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3713,(R Z6718 u70 70),Z3713,Z3713⟩⟩,⟨⟨(R Z1049 u5 5),(R Z4900 u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2196,Z5467,Z2196,Z2196⟩,⟨Z2914,Z6150,Z2914,Z2914⟩,⟨Z3883,Z6868,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z404 1),(R u69 Z4328 69),(R (R Z7108 u28 28) u85 85),(R u1 Z404 1)⟩,⟨(R u84 Z1422 84),Z5051,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2396,Z5738,Z2396,Z2396⟩,⟨(R (R Z3233 u61 61) u64 64),Z6416,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z594,(R (R u69 Z4672 69) u127 127),Z7481,Z594⟩,⟨(R u100 Z1750 100),Z5287,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5817,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3517,Z6584,Z3517,Z3517⟩⟩,⟨⟨Z882,Z4820,(R Z7745 u28 28),Z882⟩,⟨(R u7 Z1987 7),Z5378,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5996,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3754,Z6757,Z3754,Z3754⟩⟩,⟨⟨(R (R Z1128 u70 70) u94 94),Z4935,(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2228,Z5491,Z2228,Z2228⟩,⟨(R u121 Z2949 121),Z6202,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R u69 Z4024 69),(R (R Z6895 u70 70) u101 101),(R u69 Z4024 69),(R u69 Z4024 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u69 Z4100 69),(R (R Z6978 u70 70) u85 85),(R u1 Z39 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z4969,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R Z2263 u36 36),Z5547,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3018,(R Z6268 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z499,(R u69 Z4416 69),Z7244,Z499⟩,⟨Z1458,Z5214,Z1458,Z1458⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z5762,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3341,(R (R Z6472 u85 85) u101 101),Z3341,Z3341⟩⟩,⟨⟨Z663,Z4734,(R Z7588 u28 28),Z663⟩,⟨(R u100 Z1853 100),Z5307,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2635,Z5841,Z2635,Z2635⟩,⟨Z3606,Z6644,Z3606,Z3606⟩⟩,⟨⟨(R u84 Z1002 84),(R Z4867 u127 127),(R Z7803 u101 101),(R u84 Z1002 84)⟩,⟨(R u57 Z2086 57),Z5399,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2827,(R Z6044 u70 70),Z2827,Z2827⟩,⟨Z3806,(R Z6808 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R u69 Z4224 69),(R (R Z7022 u70 70) u101 101),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1322,Z5012,Z1322,Z1322⟩,⟨(R u100 Z2283 100),Z5578,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u121 Z3060 121),Z6324,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z555,(R u69 Z4564 69),(R Z7304 u77 77),Z555⟩,⟨Z1571,(R Z5234 u127 127),Z1571,Z1571⟩,⟨Z2487,Z5781,Z2487,Z2487⟩,⟨Z3386,Z6516,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z4773,(R (R (R Z7646 u28 28) u85 85) u101 101),(R u7 Z722 7)⟩,⟨(R u100 Z1869 100),Z5325,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2668,(R Z5861 u127 127),Z2668,Z2668⟩,⟨Z3663,Z6688,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z1018 84),Z4885,Z7850,(R u84 Z1018 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5417 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z6084 u70 70),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z3859,(R (R Z6842 u28 28) u101 101),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u69 Z4280 69),(R Z7064 u77 77),(R u7 Z337 7)⟩,⟨Z1378,(R Z5035 u127 127),Z1378,Z1378⟩,⟨(R (R Z2346 u77 77) u101 101),Z5721,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u126 Z3195 126),Z6368,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z580,(R u69 Z4632 69),(R Z7393 u77 77),Z580⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5274,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u57 Z2515 57),(R Z5801 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3446,(R Z6554 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u96 Z803 96),Z4793,(R Z7695 u28 28),(R u96 Z803 96)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5366,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u84 Z2705 84),(R Z5968 u77 77),(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3719,(R Z6729 u70 70),Z3719,Z3719⟩⟩,⟨⟨Z1079,Z4921,Z1079,Z1079⟩,⟨Z2209,Z5475,Z2209,Z2209⟩,⟨Z2926,Z6166,Z2926,Z2926⟩,⟨(R u69 Z3976 69),Z6882,(R u69 Z3976 69),(R u69 Z3976 69)⟩⟩⟩,⟨⟨⟨Z452,(R u69 Z4344 69),(R Z7128 u28 28),Z452⟩,⟨(R u96 Z1427 96),Z5194,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2405,(R Z5742 u127 127),Z2405,Z2405⟩,⟨(R u126 Z3302 126),(R Z6428 u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z598,(R u69 Z4684 69),(R (R Z7502 u28 28) u85 85),Z598⟩,⟨Z1765,(R Z5291 u127 127),Z1765,Z1765⟩,⟨Z2605,Z5821,Z2605,Z2605⟩,⟨Z3524,Z6592,Z3524,Z3524⟩⟩,⟨⟨(R u84 Z903 84),Z4850,(R Z7752 u28 28),(R u84 Z903 84)⟩,⟨(R u7 Z1995 7),Z5382,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2769 u85 85) u101 101),(R Z6006 u101 101),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3759,Z6761,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z1139 7),Z4941,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,Z5496,Z2237,Z2237⟩,⟨(R u121 Z2953 121),Z6216,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R u69 Z4036 69),(R Z6899 u70 70),(R u69 Z4036 69),(R u69 Z4036 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4053,(R (R (R Z6922 u28 28) u70 70) u77 77),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),Z4946,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z5505 u127 127),Z2242,Z2242⟩,⟨(R u121 Z2958 121),Z6230,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z462,(R u69 Z4380 69),(R Z7135 u28 28),Z462⟩,⟨(R u96 Z1433 96),Z5201,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2411,Z5750,Z2411,Z2411⟩,⟨Z3317,Z6442,Z3317,Z3317⟩⟩,⟨⟨Z618,(R u69 Z4696 69),Z7518,Z618⟩,⟨Z1791,Z5296,Z1791,Z1791⟩,⟨Z2612,(R Z5827 u127 127),Z2612,Z2612⟩,⟨Z3548,(R Z6608 u101 101),Z3548,Z3548⟩⟩,⟨⟨(R Z938 u20 20),Z4855,(R (R Z7757 u28 28) u101 101),(R Z938 u20 20)⟩,⟨Z2045,Z5388,Z2045,Z2045⟩,⟨(R u126 Z2806 126),Z6016,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3776,(R (R Z6769 u28 28) u77 77),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4117 u127 127),(R Z6990 u70 70),(R u1 Z45 1)⟩,⟨(R u57 Z1239 57),Z4975,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2272,(R Z5558 u127 127),Z2272,Z2272⟩,⟨(R u57 Z3029 57),(R Z6288 u77 77),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z529,Z4525,(R Z7256 u28 28),Z529⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R Z5221 u127 127),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2461,Z5768,Z2461,Z2461⟩,⟨Z3357,(R Z6488 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z4743,(R Z7593 u28 28),(R (R Z701 u77 77) u94 94)⟩,⟨(R u100 Z1858 100),(R Z5312 u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2652,Z5847,Z2652,Z2652⟩,⟨Z3632,(R Z6656 u101 101),Z3632,Z3632⟩⟩,⟨⟨(R u84 Z1007 84),Z4872,(R Z7822 u101 101),(R u84 Z1007 84)⟩,⟨(R u121 Z2112 121),Z5404,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2834,(R (R Z6054 u70 70) u85 85),Z2834,Z2834⟩,⟨Z3826,Z6817,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u69 Z4240 69),(R Z7034 u70 70),(R Z270 u5 5)⟩,⟨Z1341,Z5018,Z1341,Z1341⟩,⟨(R u100 Z2288 100),Z5708,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6338,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z567 u28 28),(R u69 Z4584 69),(R (R Z7357 u28 28) u77 77),(R Z567 u28 28)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5262,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2498,(R Z5787 u127 127),Z2498,Z2498⟩,⟨Z3422,Z6528,Z3422,Z3422⟩⟩,⟨⟨Z771,Z4778,(R (R Z7667 u85 85) u101 101),Z771⟩,⟨(R Z1893 u5 5),Z5332,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2693,(R Z5867 u127 127),Z2693,Z2693⟩,⟨Z3690,Z6704,Z3690,Z3690⟩⟩,⟨⟨Z1032,Z4891,Z1032,Z1032⟩,⟨Z2183,(R Z5430 u127 127),Z2183,Z2183⟩,⟨Z2888,Z6118,Z2888,Z2888⟩,⟨Z3864,Z6855,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u69 Z4296 69),Z7075,(R u7 Z342 7)⟩,⟨Z1388,Z5042,Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z5729,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3202 126),Z6398,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z586,(R (R u69 Z4648 69) u127 127),(R (R Z7428 u85 85) u101 101),Z586⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z5808,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,(R Z6566 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z821 1),(R Z4798 u127 127),Z7732,(R u1 Z821 1)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5371,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u84 Z2710 84),Z5978,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3729,(R Z6748 u77 77),Z3729,Z3729⟩⟩,⟨⟨Z1088,Z4928,Z1088,Z1088⟩,⟨Z2217,Z5482,Z2217,Z2217⟩,⟨(R u57 Z2939 57),(R Z6188 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R u69 Z3992 69),(R Z6888 u70 70),(R u69 Z3992 69),(R u69 Z3992 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4068 69),(R (R Z6940 u70 70) u101 101),(R u1 Z15 1)⟩,⟨Z1186,Z4950,Z1186,Z1186⟩,⟨Z2248,Z5534,Z2248,Z2248⟩,⟨(R u121 Z2962 121),(R Z6244 u77 77),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z485,(R u69 Z4396 69),(R Z7184 u77 77),Z485⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5205,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2420,Z5755,Z2420,Z2420⟩,⟨Z3323,(R Z6450 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z625 u5 5),Z4709,(R Z7529 u28 28),(R Z625 u5 5)⟩,⟨(R u100 Z1846 100),Z5300,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2623,Z5832,Z2623,Z2623⟩,⟨Z3564,Z6618,Z3564,Z3564⟩⟩,⟨⟨(R u84 Z952 84),Z4860,(R Z7764 u28 28),(R u84 Z952 84)⟩,⟨(R Z2055 u36 36),Z5392,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2813 126),Z6024,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3784,(R Z6783 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z4196 69),(R (R Z6996 u28 28) u70 70),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1265 121),Z5002,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2276 100),Z5562,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u57 Z3033 57),Z6298,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R u69 Z4536 69),Z7287,(R (R Z544 u67 67) u79 79)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5227,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5772,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3375,Z6498,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),Z4747,(R Z7612 u101 101),(R u7 Z707 7)⟩,⟨(R u100 Z1862 100),Z5318,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2661,Z5853,Z2661,Z2661⟩,⟨Z3642,(R Z6668 u101 101),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z1011 84),Z4876,(R Z7837 u101 101),(R u84 Z1011 84)⟩,⟨Z2136,Z5409,Z2136,Z2136⟩,⟨Z2848,(R (R Z6062 u28 28) u70 70),Z2848,Z2848⟩,⟨Z3830,(R (R Z6823 u85 85) u101 101),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R u69 Z4252 69) u127 127),(R Z7047 u101 101),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),Z5022,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z5712,Z2310,Z2310⟩,⟨Z3119,Z6348,Z3119,Z3119⟩⟩,⟨⟨Z573,(R u69 Z4600 69),(R Z7366 u77 77),Z573⟩,⟨(R u96 Z1641 96),Z5266,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2503,Z5793,Z2503,Z2503⟩,⟨Z3428,(R Z6538 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z781 u32 32),(R Z4783 u127 127),(R Z7682 u85 85),(R Z781 u32 32)⟩,⟨Z1925,Z5336,Z1925,Z1925⟩,⟨Z2697,(R Z5871 u127 127),Z2697,Z2697⟩,⟨Z3708,(R Z6713 u70 70),Z3708,Z3708⟩⟩,⟨⟨(R Z1046 u5 5),Z4896,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2188,Z5462,Z2188,Z2188⟩,⟨(R (R Z2904 u54 54) u64 64),Z6134,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z3880,(R Z6863 u101 101),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z4309 u127 127),Z7081,(R u1 Z392 1)⟩,⟨Z1392,Z5047,Z1392,Z1392⟩,⟨(R u126 Z2391 126),Z5735,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6410 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z590,(R u69 Z4660 69),(R Z7452 u28 28),Z590⟩,⟨(R Z1734 u36 36),(R Z5284 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2560,Z5814,Z2560,Z2560⟩,⟨Z3503,Z6574,Z3503,Z3503⟩⟩,⟨⟨Z864,Z4817,(R Z7740 u28 28),Z864⟩,⟨(R u7 Z1981 7),Z5375,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2731,Z5988,Z2731,Z2731⟩,⟨Z3737,Z6753,Z3737,Z3737⟩⟩,⟨⟨(R (R Z1124 u85 85) u94 94),Z4932,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z2224,(R Z5487 u127 127),Z2224,Z2224⟩,⟨(R u57 Z2946 57),(R Z6196 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R u69 Z4012 69),(R Z6892 u70 70),(R u69 Z4012 69),(R u69 Z4012 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u69 Z4092 69),(R Z6957 u70 70),(R u1 Z36 1)⟩,⟨(R Z1205 u20 20),Z4961,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2255,Z5538,Z2255,Z2255⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6256 u28 28) u77 77),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4405,(R Z7217 u28 28),(R (R Z491 u66 66) u73 73)⟩,⟨(R u30 Z1449 30),Z5211,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2428,Z5759,Z2428,Z2428⟩,⟨Z3335,(R Z6460 u85 85),Z3335,Z3335⟩⟩,⟨⟨(R u30 Z655 30),(R u69 Z4724 69),(R (R Z7572 u85 85) u101 101),(R u30 Z655 30)⟩,⟨(R u100 Z1850 100),Z5304,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2631,(R Z5837 u127 127),Z2631,Z2631⟩,⟨Z3574,(R Z6632 u101 101),Z3574,Z3574⟩⟩,⟨⟨(R u84 Z999 84),Z4864,(R Z7768 u28 28),(R u84 Z999 84)⟩,⟨(R u100 Z2073 100),(R Z5396 u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2821,(R Z6036 u70 70),Z2821,Z2821⟩,⟨Z3801,Z6802,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R u69 Z4216 69),(R Z7005 u70 70),(R (R Z164 u20 20) u36 36)⟩,⟨(R u30 Z1293 30),Z5008,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2280,Z5573,Z2280,Z2280⟩,⟨(R u121 Z3048 121),Z6308,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R (R u69 Z4552 69) u127 127),(R Z7298 u77 77),Z548⟩,⟨Z1566,Z5231,Z1566,Z1566⟩,⟨Z2482,(R Z5778 u127 127),Z2482,Z2482⟩,⟨Z3382,Z6508,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z4768,(R Z7641 u85 85),(R u7 Z716 7)⟩,⟨(R u100 Z1866 100),Z5322,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2665,Z5858,Z2665,Z2665⟩,⟨Z3649,Z6678,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z1015 84),(R Z4882 u127 127),Z7844,(R u84 Z1015 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5414 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6076 u70 70),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨Z3840,(R Z6829 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4269,(R (R Z7058 u28 28) u77 77),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1372,Z5029,Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5716 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6356 u85 85),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z577,(R (R u69 Z4620 69) u127 127),(R (R Z7383 u77 77) u101 101),Z577⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5270,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2507,Z5798,Z2507,Z2507⟩,⟨Z3439,(R (R Z6548 u28 28) u101 101),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z796 96),Z4790,(R Z7692 u28 28),(R u96 Z796 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5363,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z5958,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3715,(R (R Z6725 u70 70) u101 101),Z3715,Z3715⟩⟩,⟨⟨Z1076,Z4901,Z1076,Z1076⟩,⟨Z2198,Z5470,Z2198,Z2198⟩,⟨Z2920,Z6154,Z2920,Z2920⟩,⟨Z3884,(R Z6871 u101 101),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4329,(R (R Z7112 u85 85) u101 101),(R u1 Z405 1)⟩,⟨Z1423,(R Z5053 u127 127),Z1423,Z1423⟩,⟨Z2401,Z5739,Z2401,Z2401⟩,⟨(R (R Z3234 u61 61) u64 64),Z6418,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z595,(R u69 Z4676 69),Z7484,Z595⟩,⟨(R u100 Z1752 100),Z5288,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5818,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3519,Z6586,Z3519,Z3519⟩⟩,⟨⟨Z883,Z4822,(R Z7746 u28 28),Z883⟩,⟨(R u7 Z1990 7),Z5379,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5998,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3756,(R Z6758 u101 101),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z1132 7),(R Z4936 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2230,Z5492,Z2230,Z2230⟩,⟨(R u121 Z2950 121),Z6208,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4025,(R Z6896 u70 70),Z4025,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4104 69),(R (R Z6979 u70 70) u85 85),(R u1 Z40 1)⟩,⟨(R u84 Z1221 84),Z4970,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2264 u36 36),Z5548,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u57 Z3019 57),(R (R Z6272 u77 77) u101 101),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z503,(R Z4417 u127 127),(R (R Z7251 u28 28) u101 101),Z503⟩,⟨Z1461,Z5215,Z1461,Z1461⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5763,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3351,(R Z6476 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u30 Z666 30),Z4735,(R Z7589 u28 28),(R u30 Z666 30)⟩,⟨(R u100 Z1854 100),Z5308,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2637,(R Z5842 u127 127),Z2637,Z2637⟩,⟨Z3610,Z6646,Z3610,Z3610⟩⟩,⟨⟨(R u84 Z1003 84),Z4868,(R Z7805 u101 101),(R u84 Z1003 84)⟩,⟨(R u57 Z2089 57),Z5400,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2828,(R Z6046 u70 70),Z2828,Z2828⟩,⟨Z3808,Z6809,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z263,(R u69 Z4228 69),(R (R Z7023 u70 70) u101 101),Z263⟩,⟨Z1328,Z5014,Z1328,Z1328⟩,⟨Z2284,(R Z5580 u127 127),Z2284,Z2284⟩,⟨Z3071,(R Z6328 u101 101),Z3071,Z3071⟩⟩,⟨⟨Z557,(R u69 Z4568 69),(R (R Z7322 u28 28) u77 77),Z557⟩,⟨Z1572,Z5258,Z1572,Z1572⟩,⟨Z2488,(R Z5782 u127 127),Z2488,Z2488⟩,⟨Z3388,Z6518,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4774,(R (R Z7648 u28 28) u85 85),(R u7 Z723 7)⟩,⟨(R u100 Z1870 100),(R Z5326 u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2671,(R Z5862 u127 127),Z2671,Z2671⟩,⟨Z3665,Z6690,Z3665,Z3665⟩⟩,⟨⟨(R u84 Z1019 84),Z4886,Z7851,(R u84 Z1019 84)⟩,⟨Z2166,Z5423,Z2166,Z2166⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z6092 u70 70),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,⟨Z3860,(R Z6844 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u69 Z4284 69),(R Z7065 u77 77),(R u7 Z338 7)⟩,⟨Z1379,Z5036,Z1379,Z1379⟩,⟨(R (R Z2347 u77 77) u101 101),Z5722,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u126 Z3197 126),(R Z6380 u101 101),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z582,Z4633,(R Z7394 u77 77),Z582⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5275,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u57 Z2516 57),Z5802,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3447,(R Z6558 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z4794,(R Z7696 u28 28),(R (R Z806 u72 72) u79 79)⟩,⟨Z1961,Z5367,Z1961,Z1961⟩,⟨(R u100 Z2706 100),Z5970,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3722,Z6731,Z3722,Z3722⟩⟩,⟨⟨(R u30 Z1081 30),Z4922,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2210,Z5477,Z2210,Z2210⟩,⟨Z2927,(R Z6172 u77 77),Z2927,Z2927⟩,⟨Z3981,(R Z6884 u70 70),Z3981,Z3981⟩⟩⟩,⟨⟨⟨Z453,(R u69 Z4352 69),(R (R Z7131 u28 28) u101 101),Z453⟩,⟨(R u84 Z1428 84),Z5197,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2406,Z5744,Z2406,Z2406⟩,⟨(R u126 (R u96 Z3303 96) 126),Z6430,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z602,(R u69 Z4688 69),(R Z7508 u85 85),Z602⟩,⟨Z1779,Z5292,Z1779,Z1779⟩,⟨Z2607,(R Z5822 u127 127),Z2607,Z2607⟩,⟨Z3538,Z6594,Z3538,Z3538⟩⟩,⟨⟨(R u84 Z905 84),Z4851,(R Z7753 u28 28),(R u84 Z905 84)⟩,⟨(R u7 Z1996 7),Z5383,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2770 u85 85) u101 101),(R Z6008 u101 101),(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3760,Z6762,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z1141 7),Z4942,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,(R Z5498 u127 127),Z2238,Z2238⟩,⟨(R u121 Z2954 121),Z6220,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R u69 Z4040 69),(R Z6900 u70 70),(R u69 Z4040 69),(R u69 Z4040 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4056 69),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u1 Z6 1)⟩,⟨(R u7 Z1149 7),Z4947,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z5506,Z2243,Z2243⟩,⟨(R u121 Z2959 121),Z6232,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z478,(R u69 Z4384 69),(R Z7160 u101 101),Z478⟩,⟨(R u84 Z1434 84),Z5202,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2413,(R Z5752 u127 127),Z2413,Z2413⟩,⟨Z3318,Z6444,Z3318,Z3318⟩⟩,⟨⟨(R Z620 u5 5),(R u69 Z4700 69),Z7520,(R Z620 u5 5)⟩,⟨(R u100 Z1799 100),(R Z5297 u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2613,Z5828,Z2613,Z2613⟩,⟨Z3550,Z6612,Z3550,Z3550⟩⟩,⟨⟨(R Z940 u20 20),Z4857,(R Z7759 u28 28),(R Z940 u20 20)⟩,⟨Z2050,(R Z5389 u127 127),Z2050,Z2050⟩,⟨(R u126 Z2807 126),Z6018,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3778,(R Z6772 u77 77),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u69 Z4120 69) u127 127),(R (R Z6993 u28 28) u70 70),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1244 57),Z4976,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2273 100),Z5559,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u57 Z3030 57),(R Z6292 u77 77),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R u69 Z4528 69),Z7261,(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5224,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2463,Z5769,Z2463,Z2463⟩,⟨Z3359,(R Z6492 u85 85),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z4744,(R Z7594 u28 28),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R u100 Z1859 100),Z5313,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2656,Z5850,Z2656,Z2656⟩,⟨Z3633,(R Z6660 u101 101),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z1008 84),Z4873,(R Z7833 u101 101),(R u84 Z1008 84)⟩,⟨(R u121 Z2115 121),Z5405,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2836,(R (R Z6056 u70 70) u85 85),Z2836,Z2836⟩,⟨Z3827,(R (R Z6819 u28 28) u85 85),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 Z303 7),(R u69 Z4244 69),(R Z7037 u77 77),(R u7 Z303 7)⟩,⟨Z1358,Z5019,Z1358,Z1358⟩,⟨Z2291,Z5709,Z2291,Z2291⟩,⟨Z3107,Z6340,Z3107,Z3107⟩⟩,⟨⟨(R Z569 u28 28),(R Z4585 u127 127),(R (R Z7358 u28 28) u77 77),(R Z569 u28 28)⟩,⟨(R u96 Z1637 96),Z5263,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2500,(R Z5788 u127 127),Z2500,Z2500⟩,⟨Z3424,Z6530,Z3424,Z3424⟩⟩,⟨⟨Z776,Z4780,(R Z7672 u85 85),Z776⟩,⟨(R Z1894 u5 5),Z5333,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2694,(R Z5868 u127 127),Z2694,Z2694⟩,⟨Z3691,Z6708,Z3691,Z3691⟩⟩,⟨⟨Z1034,(R Z4893 u127 127),Z1034,Z1034⟩,⟨Z2185,Z5456,Z2185,Z2185⟩,⟨Z2897,Z6126,Z2897,Z2897⟩,⟨Z3866,Z6856,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R u69 Z4300 69),(R Z7076 u101 101),(R u7 Z343 7)⟩,⟨Z1389,Z5043,Z1389,Z1389⟩,⟨(R u126 Z2386 126),(R Z5731 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3204 126),(R Z6404 u85 85),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z587,Z4649,(R Z7434 u28 28),Z587⟩,⟨Z1729,Z5281,Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z5809,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3498,(R Z6568 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),Z4805,(R Z7737 u28 28),(R u1 Z823 1)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z5372 u127 127),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z5980,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩,⟨Z3732,Z6750,Z3732,Z3732⟩⟩,⟨⟨(R u30 Z1090 30),Z4929,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2219,Z5483,Z2219,Z2219⟩,⟨(R u57 Z2940 57),Z6190,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R u69 Z3996 69),(R (R Z6889 u70 70) u85 85),(R u69 Z3996 69),(R u69 Z3996 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4080 69),(R Z6943 u70 70),(R u1 Z16 1)⟩,⟨Z1198,(R Z4951 u127 127),Z1198,Z1198⟩,⟨Z2249,Z5535,Z2249,Z2249⟩,⟨(R u121 Z2963 121),(R (R Z6248 u77 77) u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4397,(R Z7186 u77 77),(R (R Z487 u66 66) u73 73)⟩,⟨(R u96 Z1439 96),Z5206,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2423,Z5756,Z2423,Z2423⟩,⟨Z3326,(R Z6452 u85 85),Z3326,Z3326⟩⟩,⟨⟨Z652,(R u69 Z4712 69),Z7562,Z652⟩,⟨(R u100 Z1847 100),Z5301,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2625,Z5833,Z2625,Z2625⟩,⟨Z3569,Z6622,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z4861,(R Z7765 u28 28),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u100 Z2067 100),Z5393,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2815 126),Z6026,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3786,Z6789,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z141,Z4197,(R (R Z6997 u28 28) u70 70),Z141⟩,⟨(R u121 Z1268 121),Z5005,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2277 100),Z5563,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u57 Z3034 57),Z6300,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u69 Z4540 69),Z7290,(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5228,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5773 u127 127),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3376,Z6500,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),Z4748,(R Z7618 u101 101),(R u7 Z710 7)⟩,⟨(R u100 Z1863 100),Z5319,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2662,Z5854,Z2662,Z2662⟩,⟨Z3644,(R Z6672 u101 101),Z3644,Z3644⟩⟩,⟨⟨(R u84 Z1012 84),Z4877,(R Z7840 u101 101),(R u84 Z1012 84)⟩,⟨Z2140,(R Z5411 u127 127),Z2140,Z2140⟩,⟨Z2851,(R (R Z6064 u28 28) u70 70),Z2851,Z2851⟩,⟨Z3833,(R Z6825 u85 85),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4253,Z7049,(R u7 Z314 7)⟩,⟨(R Z1365 u28 28),Z5023,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z5713,Z2313,Z2313⟩,⟨Z3120,Z6350,Z3120,Z3120⟩⟩,⟨⟨Z574,(R u69 Z4604 69),(R Z7367 u77 77),Z574⟩,⟨(R u96 Z1642 96),(R Z5267 u127 127),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2504,Z5794,Z2504,Z2504⟩,⟨Z3430,(R Z6542 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z782 u32 32),Z4785,(R Z7683 u85 85),(R Z782 u32 32)⟩,⟨Z1928,Z5337,Z1928,Z1928⟩,⟨(R u84 Z2699 84),(R Z5872 u127 127),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3710,(R Z6714 u70 70),Z3710,Z3710⟩⟩,⟨⟨(R Z1047 u5 5),(R Z4897 u127 127),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2189,Z5465,Z2189,Z2189⟩,⟨Z2910,Z6138,Z2910,Z2910⟩,⟨Z3881,Z6866,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R u69 Z4312 69) u127 127),(R Z7085 u28 28),(R u1 Z398 1)⟩,⟨Z1393,Z5048,Z1393,Z1393⟩,⟨(R u126 Z2393 126),Z5736,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3231,(R Z6412 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z591,(R u69 Z4664 69),Z7457,Z591⟩,⟨(R Z1735 u36 36),Z5285,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2576,(R Z5815 u127 127),Z2576,Z2576⟩,⟨Z3505,Z6576,Z3505,Z3505⟩⟩,⟨⟨Z871,Z4818,(R (R Z7742 u28 28) u101 101),Z871⟩,⟨(R u7 Z1984 7),Z5376,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,(R Z5990 u28 28),Z2735,Z2735⟩,⟨Z3738,(R Z6754 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z4933,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨Z2225,Z5488,Z2225,Z2225⟩,⟨(R u57 Z2947 57),Z6198,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R u69 Z4016 69),(R Z6893 u70 70),(R u69 Z4016 69),(R u69 Z4016 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4093,(R (R Z6961 u28 28) u70 70),(R u1 Z37 1)⟩,⟨(R Z1206 u32 32),Z4962,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2258,Z5542,Z2258,Z2258⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6260 u77 77),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z492 u66 66),(R u69 Z4408 69),(R (R Z7232 u85 85) u101 101),(R Z492 u66 66)⟩,⟨(R u30 Z1450 30),Z5212,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5760 u127 127),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3337,(R Z6464 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z657,(R (R u69 Z4728 69) u127 127),(R Z7577 u85 85),Z657⟩,⟨(R u100 Z1851 100),Z5305,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2632,Z5838,Z2632,Z2632⟩,⟨Z3575,Z6636,Z3575,Z3575⟩⟩,⟨⟨(R u84 Z1000 84),Z4865,Z7791,(R u84 Z1000 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5397,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2825,(R (R Z6040 u70 70) u77 77),Z2825,Z2825⟩,⟨Z3803,Z6803,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R u69 Z4220 69),(R Z7014 u70 70),(R (R Z165 u20 20) u36 36)⟩,⟨(R u30 Z1305 30),Z5009,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2281,Z5574,Z2281,Z2281⟩,⟨(R u121 Z3058 121),(R Z6312 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z551,(R u69 Z4556 69),(R (R Z7301 u77 77) u101 101),Z551⟩,⟨Z1568,Z5232,Z1568,Z1568⟩,⟨Z2484,Z5779,Z2484,Z2484⟩,⟨Z3384,(R Z6512 u101 101),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),Z4769,(R Z7642 u85 85),(R u7 Z719 7)⟩,⟨(R u100 Z1867 100),Z5323,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2666,(R Z5859 u127 127),Z2666,Z2666⟩,⟨Z3651,Z6680,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z1016 84),Z4883,Z7846,(R u84 Z1016 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5415,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R Z6080 u70 70) u101 101),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3854,Z6835,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u69 Z4272 69),(R Z7061 u77 77),(R u7 Z335 7)⟩,⟨Z1373,Z5031,Z1373,Z1373⟩,⟨(R Z2342 u101 101),Z5718,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6358,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z578,(R u69 Z4624 69),(R (R Z7384 u77 77) u101 101),Z578⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5271,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u57 Z2509 57),Z5799,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3441,(R Z6550 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z797,Z4791,(R Z7693 u28 28),Z797⟩,⟨(R (R Z1948 u46 46) u54 54),Z5364,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2703,Z5962,Z2703,Z2703⟩,⟨Z3716,(R Z6727 u70 70),Z3716,Z3716⟩⟩,⟨⟨Z1077,(R Z4902 u127 127),Z1077,Z1077⟩,⟨Z2204,(R Z5472 u127 127),Z2204,Z2204⟩,⟨Z2924,Z6162,Z2924,Z2924⟩,⟨Z3885,Z6879,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z440,(R u69 Z4332 69),(R Z7115 u85 85),Z440⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5055 u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2402,Z5740,Z2402,Z2402⟩,⟨(R (R Z3235 u61 61) u64 64),Z6422,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z596,Z4677,Z7486,Z596⟩,⟨Z1755,Z5289,Z1755,Z1755⟩,⟨(R (R Z2586 u54 54) u58 58),Z5819,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3521,Z6588,Z3521,Z3521⟩⟩,⟨⟨Z884,Z4823,(R (R Z7748 u28 28) u101 101),Z884⟩,⟨(R u7 Z1992 7),Z5380,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6002,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3757,Z6759,Z3757,Z3757⟩⟩,⟨⟨(R u7 Z1135 7),Z4937,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,(R Z5493 u127 127),Z2233,Z2233⟩,⟨(R u121 Z2951 121),(R Z6212 u101 101),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R u69 Z4028 69),(R Z6897 u70 70),(R u69 Z4028 69),(R u69 Z4028 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4108 69),(R (R Z6980 u70 70) u85 85),(R u1 Z41 1)⟩,⟨(R u96 Z1223 96),Z4972,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2269,(R Z5550 u127 127),Z2269,Z2269⟩,⟨(R u57 Z3020 57),(R Z6276 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z514,(R (R u69 Z4420 69) u127 127),(R Z7253 u28 28),Z514⟩,⟨Z1464,Z5216,Z1464,Z1464⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z5764,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,⟨Z3352,(R Z6480 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u30 Z669 30),Z4737,(R Z7590 u28 28),(R u30 Z669 30)⟩,⟨(R u100 Z1855 100),(R Z5309 u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2645,Z5844,Z2645,Z2645⟩,⟨Z3611,Z6648,Z3611,Z3611⟩⟩,⟨⟨(R u84 Z1004 84),Z4869,Z7809,(R u84 Z1004 84)⟩,⟨(R u57 Z2095 57),Z5401,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2829,(R Z6048 u70 70),Z2829,Z2829⟩,⟨Z3821,Z6811,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4232 69),(R (R Z7024 u70 70) u101 101),Z267⟩,⟨(R Z1336 u94 94),Z5015,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u100 Z2285 100),Z5581,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6330,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z559,(R u69 Z4572 69),(R (R Z7339 u77 77) u85 85),Z559⟩,⟨(R Z1574 u32 32),Z5259,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2489,Z5783,Z2489,Z2489⟩,⟨Z3390,Z6522,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z4775,(R (R Z7649 u28 28) u85 85),(R u7 Z725 7)⟩,⟨Z1879,Z5329,Z1879,Z1879⟩,⟨Z2677,Z5863,Z2677,Z2677⟩,⟨Z3672,Z6694,Z3672,Z3672⟩⟩,⟨⟨(R u84 Z1020 84),Z4887,Z7852,(R u84 Z1020 84)⟩,⟨Z2175,Z5425,Z2175,Z2175⟩,⟨Z2878,(R Z6094 u70 70),Z2878,Z2878⟩,⟨Z3861,(R Z6846 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u69 Z4288 69),(R Z7067 u77 77),(R u7 Z339 7)⟩,⟨Z1384,Z5037,Z1384,Z1384⟩,⟨(R u126 Z2377 126),Z5723,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3198 126),Z6382,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z583,(R u69 Z4636 69),(R Z7395 u77 77),Z583⟩,⟨(R u1 Z1663 1),(R Z5276 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z5804,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,(R Z6560 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),Z4795,(R Z7712 u101 101),(R u1 Z814 1)⟩,⟨Z1962,Z5368,Z1962,Z1962⟩,⟨(R u84 Z2707 84),Z5972,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3724,Z6735,Z3724,Z3724⟩⟩,⟨⟨Z1082,Z4923,Z1082,Z1082⟩,⟨Z2212,Z5478,Z2212,Z2212⟩,⟨Z2928,Z6176,Z2928,Z2928⟩,⟨(R u69 Z3984 69),(R (R Z6885 u70 70) u77 77),(R u69 Z3984 69),(R u69 Z3984 69)⟩⟩⟩,⟨⟨⟨Z456,(R u69 Z4356 69),(R Z7132 u28 28),Z456⟩,⟨(R u84 Z1429 84),Z5198,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2407,Z5745,Z2407,Z2407⟩,⟨(R u126 Z3304 126),Z6432,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z603,(R Z4689 u127 127),(R Z7510 u85 85),Z603⟩,⟨(R Z1787 u36 36),Z5293,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2608,Z5824,Z2608,Z2608⟩,⟨Z3545,Z6596,Z3545,Z3545⟩⟩,⟨⟨Z908,Z4852,(R (R Z7754 u28 28) u101 101),Z908⟩,⟨(R u7 Z1997 7),Z5384,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2771 u85 85) u101 101),Z6010,(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3762,Z6763,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z1143 7),Z4943,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,Z5500,Z2239,Z2239⟩,⟨(R u121 Z2955 121),Z6224,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R u69 Z4044 69),(R (R Z6907 u28 28) u70 70),(R u69 Z4044 69),(R u69 Z4044 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4060 69),(R (R Z6928 u70 70) u77 77),(R u1 Z7 1)⟩,⟨Z1151,Z4948,Z1151,Z1151⟩,⟨Z2245,(R Z5508 u127 127),Z2245,Z2245⟩,⟨(R u121 Z2960 121),(R Z6236 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z479,(R u69 Z4388 69),Z7168,Z479⟩,⟨(R u84 Z1435 84),Z5203,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2415,Z5753,Z2415,Z2415⟩,⟨Z3319,Z6446,Z3319,Z3319⟩⟩,⟨⟨(R Z621 u5 5),(R u69 Z4704 69),(R Z7527 u28 28),(R Z621 u5 5)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5298,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2619,Z5829,Z2619,Z2619⟩,⟨Z3559,Z6614,Z3559,Z3559⟩⟩,⟨⟨(R Z942 u20 20),(R Z4858 u127 127),(R Z7762 u28 28),(R Z942 u20 20)⟩,⟨(R Z2052 u36 36),Z5390,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2809 126),Z6020,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3780,(R Z6775 u77 77),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4189,(R (R Z6994 u28 28) u70 70),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1248 57),Z4977,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,Z5560,Z2274,Z2274⟩,⟨(R u57 Z3031 57),Z6294,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z4529,(R Z7278 u101 101),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5225,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2472,Z5770,Z2472,Z2472⟩,⟨Z3372,(R Z6494 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z4745,(R Z7595 u28 28),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨(R u100 Z1860 100),Z5316,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2658,(R Z5851 u127 127),Z2658,Z2658⟩,⟨Z3635,(R Z6664 u101 101),Z3635,Z3635⟩⟩,⟨⟨(R u84 Z1009 84),Z4874,(R Z7834 u101 101),(R u84 Z1009 84)⟩,⟨(R u121 Z2121 121),Z5406,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2839,(R Z6058 u70 70),Z2839,Z2839⟩,⟨Z3828,(R Z6820 u85 85),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u69 Z4248 69),Z7038,(R u7 Z304 7)⟩,⟨(R Z1362 u28 28),(R Z5020 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,Z5710,Z2295,Z2295⟩,⟨Z3117,Z6342,Z3117,Z3117⟩⟩,⟨⟨(R Z570 u28 28),(R (R u69 Z4588 69) u127 127),(R (R Z7359 u28 28) u77 77),(R Z570 u28 28)⟩,⟨(R u96 Z1638 96),Z5264,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2501,Z5790,Z2501,Z2501⟩,⟨Z3425,Z6532,Z3425,Z3425⟩⟩,⟨⟨(R Z779 u32 32),Z4781,(R (R Z7674 u85 85) u101 101),(R Z779 u32 32)⟩,⟨(R Z1897 u5 5),Z5334,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u100 Z2695 100),Z5869,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3696,Z6710,Z3696,Z3696⟩⟩,⟨⟨Z1041,Z4894,Z1041,Z1041⟩,⟨Z2186,Z5457,Z2186,Z2186⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6130 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z3868,(R Z6857 u101 101),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u69 Z4304 69),Z7078,(R u7 Z344 7)⟩,⟨Z1390,Z5044,Z1390,Z1390⟩,⟨(R u126 Z2388 126),Z5733,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3205 126),Z6406,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z588,(R u69 Z4652 69),(R Z7450 u28 28),Z588⟩,⟨Z1730,Z5282,Z1730,Z1730⟩,⟨(R u121 Z2544 121),(R Z5810 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3500,Z6570,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z828 1),Z4810,(R Z7738 u28 28),(R u1 Z828 1)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5373,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z5984 u85 85),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,⟨Z3733,Z6751,Z3733,Z3733⟩⟩,⟨⟨(R u30 Z1093 30),Z4930,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2220,Z5484,Z2220,Z2220⟩,⟨(R u57 Z2941 57),Z6192,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4005,(R Z6890 u70 70),Z4005,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4084 69),(R (R Z6949 u28 28) u70 70),(R u1 Z17 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4955,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2252,Z5536,Z2252,Z2252⟩,⟨(R u121 Z2964 121),(R Z6252 u77 77),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u69 Z4400 69),Z7198,(R (R Z488 u66 66) u73 73)⟩,⟨Z1447,(R Z5207 u127 127),Z1447,Z1447⟩,⟨Z2425,Z5757,Z2425,Z2425⟩,⟨Z3328,(R (R Z6454 u28 28) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z653,(R u69 Z4716 69),(R (R Z7568 u28 28) u85 85),Z653⟩,⟨(R u100 Z1848 100),(R Z5302 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2626,(R Z5834 u127 127),Z2626,Z2626⟩,⟨Z3570,Z6624,Z3570,Z3570⟩⟩,⟨⟨(R u84 Z997 84),Z4862,(R Z7766 u28 28),(R u84 Z997 84)⟩,⟨(R u100 Z2068 100),Z5394,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2816 126),Z6028,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3789,Z6791,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u69 Z4200 69),(R (R Z6998 u28 28) u70 70),(R Z162 u20 20)⟩,⟨(R u121 Z1274 121),Z5006,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2278,(R Z5565 u127 127),Z2278,Z2278⟩,⟨(R u121 Z3046 121),(R Z6304 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,(R u69 Z4544 69),(R (R Z7295 u77 77) u85 85),Z546⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5229,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2479 u64 64),Z5776,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3378,Z6502,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),Z4749,(R Z7622 u101 101),(R u7 Z713 7)⟩,⟨(R u100 Z1864 100),Z5320,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2663,(R Z5856 u127 127),Z2663,Z2663⟩,⟨Z3645,Z6674,Z3645,Z3645⟩⟩,⟨⟨(R u84 Z1013 84),Z4879,(R Z7841 u101 101),(R u84 Z1013 84)⟩,⟨Z2145,Z5412,Z2145,Z2145⟩,⟨Z2852,(R Z6066 u70 70),Z2852,Z2852⟩,⟨Z3835,(R Z6826 u85 85),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u69 Z4256 69),(R Z7055 u77 77),(R u7 Z315 7)⟩,⟨(R Z1366 u28 28),Z5025,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5714,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3121,Z6352,Z3121,Z3121⟩⟩,⟨⟨Z575,(R u69 Z4612 69),(R Z7369 u77 77),Z575⟩,⟨(R u96 Z1649 96),Z5268,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2505,(R Z5795 u127 127),Z2505,Z2505⟩,⟨Z3433,(R Z6544 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z783 u32 32),Z4788,(R Z7685 u85 85),(R Z783 u32 32)⟩,⟨Z1931,Z5338,Z1931,Z1931⟩,⟨(R u100 Z2700 100),(R Z5954 u70 70),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3712,(R (R Z6715 u70 70) u77 77),Z3712,Z3712⟩⟩,⟨⟨(R Z1048 u5 5),Z4898,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z2194,Z5466,Z2194,Z2194⟩,⟨Z2911,Z6142,Z2911,Z2911⟩,⟨Z3882,Z6867,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z401 1),(R u69 Z4316 69),(R Z7097 u28 28),(R u1 Z401 1)⟩,⟨(R u96 Z1421 96),(R Z5050 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u126 Z2394 126),(R Z5737 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6414,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z592,(R u69 Z4668 69),Z7466,Z592⟩,⟨(R u100 Z1749 100),Z5286,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5816 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3506,(R Z6580 u101 101),Z3506,Z3506⟩⟩,⟨⟨Z873,Z4819,(R Z7743 u28 28),Z873⟩,⟨(R u7 Z1986 7),Z5377,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2738,(R Z5992 u28 28),Z2738,Z2738⟩,⟨Z3739,Z6756,Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z4934,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2226,Z5489,Z2226,Z2226⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6200,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R u69 Z4020 69),(R Z6894 u70 70),(R u69 Z4020 69),(R u69 Z4020 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u69 Z4096 69),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u1 Z38 1)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z4965 u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2261,Z5546,Z2261,Z2261⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6264 u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z493,(R u69 Z4412 69),(R Z7235 u85 85),Z493⟩,⟨(R u30 Z1455 30),Z5213,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5761,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3339,(R Z6468 u85 85),Z3339,Z3339⟩⟩,⟨⟨(R u30 Z660 30),(R (R u69 Z4732 69) u127 127),(R Z7578 u28 28),(R u30 Z660 30)⟩,⟨(R u100 Z1852 100),(R Z5306 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2634,Z5839,Z2634,Z2634⟩,⟨Z3579,Z6640,Z3579,Z3579⟩⟩,⟨⟨(R u84 Z1001 84),Z4866,Z7792,(R u84 Z1001 84)⟩,⟨Z2083,Z5398,Z2083,Z2083⟩,⟨Z2826,(R Z6042 u70 70),Z2826,Z2826⟩,⟨Z3805,(R Z6806 u85 85),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4221,(R (R Z7016 u70 70) u101 101),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5011 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u100 Z2282 100),Z5577,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z3059 121),Z6316,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z553,(R u69 Z4560 69),(R Z7303 u77 77),Z553⟩,⟨Z1569,Z5233,Z1569,Z1569⟩,⟨Z2485,Z5780,Z2485,Z2485⟩,⟨Z3385,Z6514,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),Z4770,(R (R Z7645 u28 28) u85 85),(R u7 Z720 7)⟩,⟨(R u100 Z1868 100),Z5324,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2667,Z5860,Z2667,Z2667⟩,⟨Z3661,Z6682,Z3661,Z3661⟩⟩,⟨⟨(R u84 Z1017 84),Z4884,Z7849,(R u84 Z1017 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5416 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),(R Z6082 u70 70),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,⟨Z3858,(R Z6841 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u69 Z4276 69),(R (R Z7062 u77 77) u101 101),(R u7 Z336 7)⟩,⟨Z1375,Z5032,Z1375,Z1375⟩,⟨(R (R Z2345 u77 77) u101 101),Z5719,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6362 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z579,(R u69 Z4628 69),(R (R Z7385 u77 77) u101 101),Z579⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5273,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u57 Z2512 57),Z5800,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3443,(R Z6552 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u96 Z800 96),Z4792,(R Z7694 u28 28),(R u96 Z800 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5365,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u100 Z2704 100),Z5964,(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3718,(R Z6728 u70 70),Z3718,Z3718⟩⟩,⟨⟨(R u30 Z1078 30),(R Z4903 u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2207,Z5473,Z2207,Z2207⟩,⟨Z2925,Z6164,Z2925,Z2925⟩,⟨(R u69 Z3934 69),Z6881,(R u69 Z3934 69),(R u69 Z3934 69)⟩⟩⟩,⟨⟨⟨Z450,(R u69 Z4340 69),(R Z7118 u28 28),Z450⟩,⟨(R u96 Z1426 96),Z5193,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2404,Z5741,Z2404,Z2404⟩,⟨(R u126 Z3301 126),Z6424,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z597,(R u69 Z4680 69),(R Z7491 u28 28),Z597⟩,⟨(R (R Z1763 u66 66) u97 97),Z5290,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2602,Z5820,Z2602,Z2602⟩,⟨Z3522,Z6590,Z3522,Z3522⟩⟩,⟨⟨(R u84 Z901 84),Z4849,(R Z7750 u28 28),(R u84 Z901 84)⟩,⟨(R u7 Z1993 7),(R Z5381 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2766 u101 101),Z6004,(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3758,Z6760,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z1137 7),Z4938,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,Z5494,Z2236,Z2236⟩,⟨(R u121 Z2952 121),Z6214,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R u69 Z4032 69),(R Z6898 u70 70),(R u69 Z4032 69),(R u69 Z4032 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z4112 69),(R (R Z6981 u70 70) u85 85),(R u1 Z42 1)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z4973,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u100 Z2270 100),Z5551,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 Z3021 57),(R Z6280 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z515,(R u69 Z4516 69),(R Z7254 u28 28),Z515⟩,⟨(R (R Z1495 u85 85) u94 94),Z5218,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2454,Z5765,Z2454,Z2454⟩,⟨Z3353,(R Z6484 u85 85),Z3353,Z3353⟩⟩,⟨⟨Z691,Z4741,(R (R Z7591 u28 28) u101 101),Z691⟩,⟨(R u100 Z1856 100),Z5310,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2646,Z5845,Z2646,Z2646⟩,⟨Z3613,Z6650,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z1005 84),Z4870,(R Z7818 u101 101),(R u84 Z1005 84)⟩,⟨(R u57 Z2100 57),(R Z5402 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2830,(R Z6050 u70 70),Z2830,Z2830⟩,⟨Z3823,(R Z6812 u101 101),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4236 69),(R Z7031 u70 70),(R Z268 u5 5)⟩,⟨(R Z1337 u94 94),Z5016,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u100 Z2286 100),(R Z5583 u127 127),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6334,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R u69 Z4576 69),(R (R Z7340 u77 77) u85 85),Z561⟩,⟨(R Z1577 u32 32),Z5260,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2493,(R Z5785 u127 127),Z2493,Z2493⟩,⟨Z3413,Z6524,Z3413,Z3413⟩⟩,⟨⟨Z758,Z4776,(R (R Z7650 u28 28) u85 85),Z758⟩,⟨Z1885,Z5330,Z1885,Z1885⟩,⟨(R (R Z2689 u20 20) u36 36),Z5864,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3677,Z6700,Z3677,Z3677⟩⟩,⟨⟨(R u84 Z1021 84),(R Z4888 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2177,Z5426,Z2177,Z2177⟩,⟨Z2884,Z6102,Z2884,Z2884⟩,⟨Z3862,Z6849,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R u69 Z4292 69),Z7069,(R u7 Z340 7)⟩,⟨Z1386,Z5038,Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z5727,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3200 126),Z6392,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z584,(R u69 Z4640 69),(R Z7396 u77 77),Z584⟩,⟨(R u1 Z1666 1),Z5277,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),Z5805,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3470,(R Z6562 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),Z4796,(R Z7719 u101 101),(R u1 Z817 1)⟩,⟨(R Z1971 u101 101),Z5369,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z5974,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,⟨Z3725,Z6741,Z3725,Z3725⟩⟩,⟨⟨(R u30 Z1084 30),Z4926,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2213,(R Z5480 u127 127),Z2213,Z2213⟩,⟨Z2929,Z6180,Z2929,Z2929⟩,⟨(R u69 Z3988 69),(R Z6886 u70 70),(R u69 Z3988 69),(R u69 Z3988 69)⟩⟩⟩,⟨⟨⟨Z459,(R u69 Z4364 69),(R Z7133 u28 28),Z459⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5199,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2408,Z5748,Z2408,Z2408⟩,⟨(R u126 (R u96 Z3305 96) 126),Z6436,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z609,(R (R u69 Z4692 69) u127 127),(R Z7511 u85 85),Z609⟩,⟨(R Z1788 u36 36),Z5294,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2610,Z5825,Z2610,Z2610⟩,⟨Z3546,Z6600,Z3546,Z3546⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z4853,(R (R Z7755 u28 28) u101 101),(R (R Z915 u66 66) u81 81)⟩,⟨Z2030,Z5386,Z2030,Z2030⟩,⟨(R u126 Z2800 126),Z6012,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3763,(R Z6766 u77 77),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z1145 7),Z4944,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,(R Z5502 u127 127),Z2240,Z2240⟩,⟨(R u121 Z2956 121),Z6226,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4045 u127 127),(R (R Z6917 u70 70) u77 77),(R Z4045 u127 127),(R Z4045 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34725 ok34725)
