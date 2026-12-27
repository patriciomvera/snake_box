import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39186 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260715) (lf 8191102043237306908684) (lf 90117)) (node (lf 8633913991695816810634) (lf 1117024658043895920) (lf 855785089639366712) (lf 8633913991695816810634)) (node (lf 48933166948361) (lf 1026920777310273590) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 1130488178931875862) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 109960357789828) (lf 3539285) (lf 1044916484390387732) (lf 109960357789828)) (node (lf 1466419) (lf 117659287601196) (lf 999917870841004112) (lf 1466419)) (node (lf 1062970472097415308) (lf 8486466154184659615816) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 129207851638955) (lf 1130512369932877872) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182981046450943836164) (lf 116557292929052) (lf 8560199059796312801302) (lf 10182981046450943836164)) (node (lf 16711622837) (lf 136354072559706) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 1117009264277127252) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 7231790284410349322248) (lf 2007219) (lf 2007219))) (node (node (lf 6375596055) (lf 918844284206678088) (lf 7305703377987562766374) (lf 6375596055)) (node (lf 55531042086981) (lf 9150485879449511854132) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224371956382669815962) (lf 1103458883646619656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 991345) (lf 7305793433487435923464) (lf 991345) (lf 991345)))) (node (node (node (lf 1335429) (lf 3522869) (lf 8781478918390379118604) (lf 1335429)) (node (lf 95119232770189) (lf 819754091852234780) (lf 8191264197013148352568) (lf 95119232770189)) (node (lf 128107668906121) (lf 8412616119798322495546) (lf 128107668906121) (lf 128107668906121)) (node (lf 131407143297191) (lf 1130496975293464602) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 7231871356900223533078) (lf 81000833945388945089052676)) (node (lf 1387139475112869924) (lf 12080627764) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 16040714439) (lf 8855473093253559795784) (lf 16040714439) (lf 16040714439)) (node (lf 8855504637150434525356) (lf 1130512370872401982) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429905047) (lf 13691347020) (lf 7010510430214329516058) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 15436071014) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653068487) (lf 9150639020528540401750) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523817079) (lf 8191029983444245594120) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894341157) (lf 1026932874287022156) (lf 882796791798988838) (lf 55528894341157)) (node (lf 117111747289221) (lf 1116991671688233012) (lf 117111747289221) (lf 117111747289221)) (node (lf 105785658223678075989245982) (lf 1103490769484300296) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260681) (lf 1044909887320621064) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 675621313334919188) (lf 2483101701)) (node (lf 3288719403) (lf 112158642372636) (lf 8560181067388035842110) (lf 3288719403)) (node (lf 120410416455883) (lf 8634058113476532584506) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738633) (lf 1130512369127571492) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 647215) (lf 3457387) (lf 7453277321781414592534) (lf 647215)) (node (lf 31339772698647) (lf 12483280954) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 981896875395989580) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 1130534361642156102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12416360585) (lf 16644104312) (lf 7969876230037792391194) (lf 12416360585)) (node (lf 96114251522628260181950494) (lf 900814489917128748) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526426882121) (lf 9150666044325327929434) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 7231871349203642138632) (lf 2039929) (lf 2039929))) (node (node (lf 1026919682631049348) (lf 1117009264881107028) (lf 8781505956480817807402) (lf 1026919682631049348)) (node (lf 98531217821732469624815622) (lf 7896044233139708969014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772459235) (lf 1130496974353940492) (lf 15772459235) (lf 15772459235)) (node (lf 3195157) (lf 7305577262904345001996) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7305739396888977145876) (lf 7231862348606289805445)) (node (lf 16040452267) (lf 136347495694364) (lf 8560262135479863541828) (lf 16040452267)) (node (lf 44535388872717) (lf 1080966173606936634) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 1130531060959739942) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1812111379) (lf 3449251) (lf 855766397941694486) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 13691240524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257522516036) (lf 1117004866230616140) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 62129454063665) (lf 1130534363252768862) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897410068490) (lf 963870384875814966) (lf 7305739405685070168100) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 94566456492076) (lf 5033730115) (lf 5033730115)) (node (lf 1794139) (lf 131949851967584) (lf 1794139) (lf 1794139)) (node (lf 2056413) (lf 7969786148149640167432) (lf 2056413) (lf 2056413))) (node (node (lf 1400875) (lf 125353386082400) (lf 7305793455477668479024) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8486421108292781178934) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474425509) (lf 1103473178103300116) (lf 128108474425509) (lf 128108474425509)) (node (lf 3375389) (lf 6051225687487578062860) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286727) (lf 3522861) (lf 7969759128750899150860) (lf 286727)) (node (lf 26941055131685) (lf 11543085084) (lf 7305793459875714990136) (lf 26941055131685)) (node (lf 57729796874249) (lf 1116992771199860790) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608643271) (lf 1130500273559961622) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 352267) (lf 3490135) (lf 6272586621870053474326) (lf 352267)) (node (lf 12282405043) (lf 126455380754476) (lf 1071984262045827152) (lf 12282405043)) (node (lf 6376005711) (lf 981894676372734024) (lf 6376005711) (lf 6376005711)) (node (lf 9224435015574619766954) (lf 1130522265537675312) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12147925125) (lf 128652189450268) (lf 1071939182068891670) (lf 12147925125)) (node (lf 34638576050203) (lf 15704342624) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641372183) (lf 9150566962934502342742) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 8781316786604770230280) (lf 2023603) (lf 2023603))) (node (node (lf 2885984291) (lf 109960223260744) (lf 7453313359374526644262) (lf 2885984291)) (node (lf 112713432342723) (lf 8633995059783214399540) (lf 112713432342723) (lf 112713432342723)) (node (lf 121510666338508) (lf 1130485978969063432) (lf 121510666338508) (lf 121510666338508)) (node (lf 3187075) (lf 8191237149027105013768) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3277113) (lf 7453367388276404027404) (lf 1335431)) (node (lf 130304007577765) (lf 98964502642716) (lf 1071957873766563896) (lf 130304007577765)) (node (lf 1044953874296258696) (lf 8486421110491804434490) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8781695141208057757862) (lf 1130511268944838682) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 94567463469188) (lf 3457381) (lf 8191102048734865047574) (lf 94567463469188)) (node (lf 103916265447603) (lf 119858981978166) (lf 103916265447603) (lf 103916265447603)) (node (lf 62128917192783) (lf 1053952272424058952) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574823) (lf 1130522266477199422) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659209) (lf 14362435670) (lf 7305703371390492999706) (lf 10134659209)) (node (lf 12685107381) (lf 136355548954736) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571270) (lf 1026940568519573594) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 6789095448238279049224) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413499043) (lf 112159515197516) (lf 7969885243834116915238) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 9150611980239078457396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967062734) (lf 1130522262853320712) (lf 14967062734) (lf 14967062734)) (node (lf 3195149) (lf 8781623031379431981064) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 7305649324896429572116) (lf 4630618117)) (node (lf 3154468903) (lf 981902372551442460) (lf 8191327250706466537534) (lf 3154468903)) (node (lf 129207314784459) (lf 1116994970223116346) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860028488) (lf 1130534359360454692) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1433735) (lf 3260783) (lf 8560081966206000955414) (lf 1433735)) (node (lf 101717107859607) (lf 13422559304) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 1053954470105055308) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 1130531063375659082) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1777849) (lf 954857688331354156) (lf 972862187813601306) (lf 1777849)) (node (lf 105015844192430) (lf 918828888426643500) (lf 105015844192430) (lf 105015844192430)) (node (lf 66526963769417) (lf 1053967664244621408) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543862660726840) (lf 7969741112153366380552) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10846928735012479320070) (lf 1080981567373705302) (lf 8781532978078582079530) (lf 10846928735012479320070)) (node (lf 127007083520195) (lf 9150422830154240180278) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007363) (lf 1103490769752735756) (lf 15504007363) (lf 15504007363)) (node (lf 3162391) (lf 8191020978444014092300) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3457357) (lf 7231979442191768993812) (lf 319495)) (node (lf 8781505959783715651750) (lf 125352782102556) (lf 972886377069412422) (lf 8781505959783715651750)) (node (lf 1495239061920055308) (lf 8412634141893413404744) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1925227) (lf 1130507971483648042) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3383707) (lf 7305793441184017317910) (lf 10134659219)) (node (lf 171527639580724) (lf 131955623329876) (lf 171527639580724) (lf 171527639580724)) (node (lf 121510599237843) (lf 8855419056655101018196) (lf 121510599237843) (lf 121510599237843)) (node (lf 132507124990184) (lf 5682227753418909384712) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 119859250946186) (lf 1035927978913873974) (lf 855774094523088932) (lf 119859250946186)) (node (lf 14161584323) (lf 9150638997438796218412) (lf 14161584323) (lf 14161584323)) (node (lf 1558295504352788506) (lf 1080989263351119972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2007229) (lf 7453313342881852227592) (lf 2007229) (lf 2007229))) (node (node (lf 58827831894059) (lf 126450683084811) (lf 7969885249331675054128) (lf 58827831894059)) (node (lf 57729259987013) (lf 954863183003811894) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132901) (lf 1130500273425743892) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522845) (lf 7010501415318493364236) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 8191147079233580695564) (lf 548875)) (node (lf 1351106279510458404) (lf 786460) (lf 8781532985775163473976) (lf 1351106279510458404)) (node (lf 128106595147973) (lf 1035927978309894198) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805324288199) (lf 1130514567211335702) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1400971) (lf 3440987) (lf 693636811356061718) (lf 1400971)) (node (lf 12550856883) (lf 11543756844) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 1053952271081799752) (lf 7449731147) (lf 7449731147)) (node (lf 15906726093) (lf 1130507972423172152) (lf 15906726093) (lf 15906726093))) (node (node (lf 1237015) (lf 12080701492) (lf 8560289131788860375062) (lf 1237015)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110882003) (lf 1080981565830070358) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859795) (lf 6493929528659879837704) (lf 1859795) (lf 1859795))) (node (node (lf 12013838499) (lf 1080973870792310856) (lf 8781478932684030279718) (lf 12013838499)) (node (lf 125907840311491) (lf 954862085505450036) (lf 125907840311491) (lf 125907840311491)) (node (lf 69825498701911) (lf 1130494775062216712) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260675) (lf 7969885227341442498568) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3506491) (lf 8781532961585907662860) (lf 1597579)) (node (lf 130303739076749) (lf 100064014286876) (lf 8560289150480558047288) (lf 130303739076749)) (node (lf 58829979623499) (lf 8855392020763685584954) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908841) (lf 1130522264061280282) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3408231) (lf 7969759134248457289750) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 12214845494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 954875277631717452) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 1130512371275055172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1515671) (lf 15301927012) (lf 828746999200677914) (lf 1515671)) (node (lf 12685058221) (lf 810742499382820908) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061472918) (lf 119855223930970) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 8781343808202534502408) (lf 7986667575) (lf 7986667575))) (node (node (lf 125906229502117) (lf 981901276328181844) (lf 8191327237512327004198) (lf 125906229502117)) (node (lf 8412670172896167501956) (lf 1035926878798266420) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6510338137) (lf 1103463281961631756) (lf 6510338137) (lf 6510338137)) (node (lf 3326221) (lf 5682263784414951669772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 747678907372978196) (lf 11074084997)) (node (lf 7449468967) (lf 119853210615836) (lf 7969885260326791331908) (lf 7449468967)) (node (lf 8634004080183119200394) (lf 1026922978078392378) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 1130507971215212582) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140957193) (lf 3482023) (lf 7453313350578433622038) (lf 1140957193)) (node (lf 100617327796375) (lf 131954818023496) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698602707) (lf 8855464088253328293964) (lf 14698602707) (lf 14698602707)) (node (lf 1076488969238724782) (lf 138003608223824) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 32437673631771) (lf 954862086109429812) (lf 6272640672762163413028) (lf 32437673631771)) (node (lf 1564857) (lf 954857687458938924) (lf 1564857) (lf 1564857)) (node (lf 136903762043081) (lf 1053968763756265568) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933496) (lf 7231889363602151653384) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120685952352403462) (lf 119856096346202) (lf 8191327239711350259754) (lf 88859811120685952352403462)) (node (lf 118211393151171) (lf 8043681236124437119030) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 137998105182220) (lf 1876069) (lf 1876069)) (node (lf 3293463) (lf 6272568601973985820684) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3211601) (lf 7305793440084505690132) (lf 1368199)) (node (lf 11216124826914795126800) (lf 128651317035036) (lf 8560262136579375169606) (lf 11216124826914795126800)) (node (lf 121509793849485) (lf 954873078608461896) (lf 121509793849485) (lf 121509793849485)) (node (lf 1630363545429098570) (lf 138000118448170) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013723795) (lf 112159246352395) (lf 8560172038198548529174) (lf 12013723795)) (node (lf 12416639157) (lf 125358687682646) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406084) (lf 1117009263874277460) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506990739632) (lf 7305541231908302716936) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 156132597514260) (lf 918836587893719098) (lf 8781532974780047196196) (lf 156132597514260)) (node (lf 15235342531) (lf 7527091336166825705524) (lf 15235342531) (lf 15235342531)) (node (lf 122610245066955) (lf 1053968765098475622) (lf 122610245066955) (lf 122610245066955)) (node (lf 1126034063100707004) (lf 8560117987306438590472) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 90068884532267569981440010) (lf 136348502524000) (lf 8560199074089963962416) (lf 90068884532267569981440010)) (node (lf 44535120453641) (lf 8412679167994082541622) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041039229092) (lf 1130512368053829652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211559) (lf 8191093036038052151308) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 7453313345080875483148) (lf 77978150488493595035746308)) (node (lf 103915728511147) (lf 1032220) (lf 8560181064089500958776) (lf 103915728511147)) (node (lf 128106595147913) (lf 1080963974583681078) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143526567) (lf 1130531059885998102) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217707533) (lf 3277151) (lf 6272631657866327261206) (lf 42334217707533)) (node (lf 12550824083) (lf 12080382004) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 8486529204579442917448) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 138001057972280) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044239291965446) (lf 12483387450) (lf 6493992588950267789338) (lf 10256777044239291965446)) (node (lf 105015911211163) (lf 15301853284) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415303) (lf 9150611998930776129622) (lf 135804250415303) (lf 135804250415303)) (node (lf 2040053) (lf 7305586267904576503816) (lf 2040053) (lf 2040053))) (node (node (lf 15235080355) (lf 109960491941960) (lf 7969849215037097885734) (lf 15235080355)) (node (lf 125908377215173) (lf 1026919677798645812) (lf 125908377215173) (lf 125908377215173)) (node (lf 69825364451359) (lf 1130504670667014152) (lf 69825364451359) (lf 69825364451359)) (node (lf 3449251) (lf 909801896888844296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 8560262104693537964044) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 1117002666804314140) (lf 882809985938522174) (lf 8707709976289488486540)) (node (lf 99740291179273090748661770) (lf 8412679170193105797178) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 1130494776941264932) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385035) (lf 3309929) (lf 6789194535126662774806) (lf 385035)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (node (lf 101553310987325458780586000) (lf 963882476886474828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192090855) (lf 1130514570432561222) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14564139159) (lf 15436177510) (lf 7231979445490303877146) (lf 14564139159)) (node (lf 69823216705567) (lf 7527109346167288709164) (lf 69823216705567) (lf 69823216705567)) (node (lf 48934106603593) (lf 8855473103149164445786) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 738665111048454152) (lf 16577781975) (lf 16577781975))) (node (node (lf 1026919682631049378) (lf 1026937272601968724) (lf 7969786166841337839658) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 1080962875072053300) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 1130488178260787212) (lf 6913040483) (lf 6913040483)) (node (lf 3260687) (lf 6493920523659648335884) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 8560054943508725055508) (lf 13221601413)) (node (lf 12819243183) (lf 125351037239324) (lf 8560199085085080240196) (lf 12819243183)) (node (lf 1679437) (lf 8855491099955487916090) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 137999850012710) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957257) (lf 3473779) (lf 8781478923887937257494) (lf 5435957257)) (node (lf 7010591510958326464662) (lf 117661435084876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569875) (lf 1035940072937799756) (lf 14698569875) (lf 14698569875)) (node (lf 7584211025) (lf 1130525566756962392) (lf 7584211025) (lf 7584211025))) (node (node (lf 50031738740763) (lf 837769590141796359) (lf 7305676355290286866468) (lf 50031738740763)) (node (lf 1515697) (lf 1026915279752134700) (lf 1515697) (lf 1515697)) (node (lf 14564368585) (lf 1080992560946430048) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 6789194527430081380360) (lf 2056427) (lf 2056427))) (node (node (lf 1035923583015338118) (lf 1080983766665396314) (lf 7305739412282139934768) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 7896125297933001785398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134550210374361710628) (lf 1103464382010146836) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244315) (lf 675616915288408076) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205138888510980100) (lf 3375445) (lf 7969885233938512265236) (lf 9740205138888510980100)) (node (lf 11879702701) (lf 98967589650476) (lf 999910174259544138) (lf 11879702701)) (node (lf 990904631520952460) (lf 954873080621727816) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13355938164155175485482) (lf 1130534359763107882) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7748434236364146507923) (lf 1138716) (lf 8191246163922941165590) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 14630518874) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834291348) (lf 9150639019429028773972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023669) (lf 8781280757807751200776) (lf 2023669) (lf 2023669))) (node (node (lf 2080595991) (lf 981886982677020730) (lf 972867685371740196) (lf 2080595991)) (node (lf 1613893) (lf 8486322028001467220020) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675210) (lf 9150666053121420951658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69826438225983) (lf 7453340364479616499720) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 129205167055019) (lf 1080990363466727526) (lf 8781623053369664536624) (lf 129205167055019)) (node (lf 48933703852101) (lf 8486484158687564480566) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1103503964429336596) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 7010510422517748121612) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 7010528436916257636364) (lf 155653)) (node (lf 8633913990596238000266) (lf 131950724497520) (lf 7969849224932702535736) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 1035927976699232310) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798918) (lf 1130493676490096662) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3359063) (lf 8560262109091584475156) (lf 1138699)) (node (lf 3691421747) (lf 119858310889516) (lf 1044953867785797712) (lf 3691421747)) (node (lf 1695823) (lf 8855401035659521736776) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234498250) (lf 1130514568956166192) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10182981059645083369476) (lf 116557561364508) (lf 972859988790345750) (lf 10182981059645083369476)) (node (lf 2039993) (lf 14630764634) (lf 2039993) (lf 2039993)) (node (lf 52232641470535) (lf 981902372954128470) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056439) (lf 7305577260705321746440) (lf 2056439) (lf 2056439))) (node (node (lf 6375858207) (lf 954873081225707592) (lf 792724799251415078) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 900818889976905780) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853205) (lf 1130480481410842632) (lf 14832853205) (lf 14832853205)) (node (lf 991329) (lf 7453367386077380771848) (lf 991329) (lf 991329)))) (node (node (node (lf 1597573) (lf 3178809) (lf 7231979437793722482700) (lf 1597573)) (node (lf 103915460059277) (lf 98962489376796) (lf 972878680488017976) (lf 103915460059277)) (node (lf 1044953874296258756) (lf 8633977048683239768122) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 135805189808295) (lf 1130500273828397082) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 7453232285785140805654) (lf 81000834017446539126980612)) (node (lf 1387139475112869908) (lf 109963377180726) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16040845519) (lf 1035937873914544200) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 1130514569895690302) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145171) (lf 14228185172) (lf 8191102050933888303130) (lf 118209782145171)) (node (lf 9224218816401005428890) (lf 131957099724906) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976533143) (lf 9150666042126304673878) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 8781325793804024987656) (lf 8121147479) (lf 8121147479))) (node (node (lf 10773132750418740527108) (lf 1080976070084001868) (lf 7969876236634862157862) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 98964503003188) (lf 125907840311429) (lf 125907840311429)) (node (lf 122610245099727) (lf 1130512367248523272) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293449) (lf 1071931485487497224) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8559964871516177481748) (lf 4630585349)) (node (lf 3288719399) (lf 116554675683356) (lf 8560199081786545356862) (lf 3288719399)) (node (lf 129206509478091) (lf 8855419042361449857082) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642313) (lf 1130514568150859812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723245044590002182) (lf 3506539) (lf 792716003158392854) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 112163608428616) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 981896877409255500) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 138002265931850) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14563844233) (lf 16644137080) (lf 891797393983979546) (lf 14563844233)) (node (lf 12819325111) (lf 8412616112101741101100) (lf 12819325111) (lf 12819325111)) (node (lf 53332287332425) (lf 1080983765792981082) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121032793) (lf 7305658325498614562824) (lf 8121032793) (lf 8121032793))) (node (node (lf 1368103) (lf 981902375571374166) (lf 7305793452179133595690) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 8043618185729653817398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 1130500272888872972) (lf 15369789635) (lf 15369789635)) (node (lf 3227925) (lf 7453151215494289850380) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3342667) (lf 828743700665794580) (lf 1105927)) (node (lf 12819226791) (lf 8456503324) (lf 8560289157077627813956) (lf 12819226791)) (node (lf 1495239061920104516) (lf 1116994970625966138) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1117020816129425608) (lf 1130534359494672422) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812127763) (lf 3187075) (lf 7969849206241004863510) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 117661971955796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531272257522515988) (lf 963886874932985940) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192107241) (lf 1130534363923857512) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120409073868947) (lf 981884783653765174) (lf 828752496758816804) (lf 120409073868947)) (node (lf 5033746499) (lf 9150611975841031946284) (lf 5033746499) (lf 5033746499)) (node (lf 52232909840411) (lf 136347898544224) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056381) (lf 7010591485112017682440) (lf 2056381) (lf 2056381))) (node (node (lf 32438747504683) (lf 125351037239307) (lf 882802289357127728) (lf 32438747504683)) (node (lf 1646665) (lf 8633995060882726027318) (lf 1646665) (lf 1646665)) (node (lf 130307497681061) (lf 1130494775867523092) (lf 130307497681061) (lf 130307497681061)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 7010555458514021908492) (lf 548871)) (node (lf 26941055131661) (lf 12080021532) (lf 7453367412465659838520) (lf 26941055131661)) (node (lf 57730333745161) (lf 100064014630966) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608643239) (lf 1130504671606538262) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 614411) (lf 3277145) (lf 6493947550754970746902) (lf 614411)) (node (lf 12550840499) (lf 128654404042796) (lf 8560289168072744091736) (lf 12550840499)) (node (lf 7449747535) (lf 9150566955237920948296) (lf 7449747535) (lf 7449747535)) (node (lf 9224444022773874507946) (lf 1130525564072607792) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14295408773) (lf 9329164316) (lf 8191327228716233981974) (lf 14295408773)) (node (lf 1414164371814629402) (lf 16107044960) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103367511432038939215151174) (lf 981902374967394390) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 5682272789415183171592) (lf 2056419) (lf 2056419))) (node (node (lf 2886000675) (lf 109960491696200) (lf 828753596270444582) (lf 2886000675)) (node (lf 117111478853827) (lf 9150503893848021368884) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 1130488177992351752) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 8560172030501967134728) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3309881) (lf 882782498147827724) (lf 1597575)) (node (lf 103915728511117) (lf 1053942375476805660) (lf 8191327247407931654200) (lf 103915728511117)) (node (lf 1044953874296242312) (lf 8633995063081749282874) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9076843046387410583718) (lf 1130512368456482842) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112159649513604) (lf 3506533) (lf 8781397859094644441110) (lf 112159649513604)) (node (lf 101716973740197) (lf 12214599734) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 9150666034429723279432) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324327) (lf 1130525565012131902) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12416376981) (lf 14630871130) (lf 8191147086930162090010) (lf 12416376981)) (node (lf 12685107373) (lf 16107159664) (lf 12685107373) (lf 12685107373)) (node (lf 8191327264458147414166) (lf 1053962166686449754) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 7305604282303086018568) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692565667) (lf 963886877550231636) (lf 8191246172719034187814) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1026919679543509044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967029966) (lf 1130525561388253192) (lf 14967029966) (lf 14967029966)) (node (lf 3244301) (lf 8560289124092278980616) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 738671708118220820) (lf 2483200005)) (node (lf 4228243499) (lf 117654187327516) (lf 8560262132181328658494) (lf 4228243499)) (node (lf 129206509461699) (lf 102263037886522) (lf 129206509461699) (lf 129206509461699)) (node (lf 132506789404901) (lf 1130496976098770982) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695879) (lf 3285391) (lf 8781442895090918227990) (lf 1695879)) (node (lf 135802102669479) (lf 125357748158536) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698586323) (lf 1117004865827766348) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 1130534361910591562) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14564139145) (lf 981879286095626284) (lf 1044919782925271066) (lf 14564139145)) (node (lf 12819341497) (lf 918828890439909420) (lf 12819341497) (lf 12819341497)) (node (lf 12691900407449987498056) (lf 1080989262411497568) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456473) (lf 8191102041038283653128) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10847144907794593103878) (lf 1117010364392734806) (lf 891806190077001770) (lf 10847144907794593103878)) (node (lf 118211393167559) (lf 837769594705231926) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007331) (lf 1130512367516958732) (lf 15504007331) (lf 15504007331)) (node (lf 3211543) (lf 8559955859918876213260) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3490125) (lf 855765298430066708) (lf 581639)) (node (lf 1450033) (lf 1053968763756265500) (lf 999907975236288582) (lf 1450033)) (node (lf 121509793849541) (lf 8486421118188385828936) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076801099) (lf 1130511270018580522) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403094675) (lf 1105931) (lf 7453367393773962166294) (lf 10403094675)) (node (lf 1405189058262908980) (lf 14228111444) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 121510599237829) (lf 1026937269984690260) (lf 121510599237829) (lf 121510599237829)) (node (lf 1085498367919587504) (lf 6124949611188743929864) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 981886983751221386) (lf 1053942377691824182) (lf 7305793448880598712356) (lf 981886983751221386)) (node (lf 15235326147) (lf 1053936879261270060) (lf 15235326147) (lf 15235326147)) (node (lf 122610379350171) (lf 1117018060370149476) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941725) (lf 828737103596027912) (lf 1941725) (lf 1941725))) (node (node (lf 90067113590792198824411146) (lf 128649974775819) (lf 8191246178216592326704) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 954863185017077814) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474179749) (lf 1103486372243030036) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 7231862344203410636812) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 7010591487311040937996) (lf 286739)) (node (lf 1351104630041640972) (lf 15301640220) (lf 891813886658396216) (lf 1351104630041640972)) (node (lf 110514274869385) (lf 8855491097756464660534) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805324288167) (lf 137998776270870) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1663115) (lf 3473755) (lf 7969687076654419230742) (lf 1663115)) (node (lf 12282388643) (lf 100067638165556) (lf 12282388643) (lf 12282388643)) (node (lf 6375989319) (lf 1080973869248675912) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 1103490772705525816) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256632915856606773254) (lf 12080734260) (lf 8781650060673777647638) (lf 10256632915856606773254)) (node (lf 103916399583387) (lf 128658162139236) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441748167) (lf 1117010363385905238) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859763) (lf 6789077433839769534472) (lf 1859763) (lf 1859763))) (node (node (lf 15235063971) (lf 1117002667811340360) (lf 7305766428382346068006) (lf 15235063971)) (node (lf 125908377182403) (lf 9150548929844295155764) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690001951) (lf 1130496974085505032) (lf 53332690001951) (lf 53332690001951)) (node (lf 3285391) (lf 8191246156226359771144) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3522875) (lf 891789697402585100) (lf 1335443)) (node (lf 6936768500368374268044) (lf 1080966172666970140) (lf 8781650079365475319864) (lf 6936768500368374268044)) (node (lf 58829979639883) (lf 954865384040333370) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 1130525562596212762) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 253969) (lf 3424615) (lf 8191120063133374562326) (lf 253969)) (node (lf 9002857885867424759956) (lf 117660227125306) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 8486457149184428113996) (lf 53331750363153) (lf 53331750363153)) (node (lf 110621361578709332567638062) (lf 138001863278660) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1777815) (lf 15301959780) (lf 7969822186842263846938) (lf 1777815)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 9076798001593970114710) (lf 9150612001129799385178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 6789140484234552836104) (lf 16712130791) (lf 16712130791))) (node (node (lf 125905692565637) (lf 116557293027412) (lf 8560262118987189125158) (lf 125905692565637)) (node (lf 1630279) (lf 9150639001836842729524) (lf 1630279) (lf 1630279)) (node (lf 6510338129) (lf 1130484879725854732) (lf 6510338129) (lf 6510338129)) (node (lf 3162383) (lf 6051198665889813790732) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 6494019607249497178132) (lf 13221568645)) (node (lf 7449600047) (lf 1053962166686400540) (lf 8191246189211708604484) (lf 7449600047)) (node (lf 8634058124478226456714) (lf 8634112156672061128762) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506789404873) (lf 1130511269750145062) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473613) (lf 3359091) (lf 828744800177422358) (lf 3288473613)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134467) (lf 9150611993433217990732) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 138004279394384) (lf 1974385) (lf 1974385))) (node (node (lf 50029725442067) (lf 963869285364187188) (lf 7231871364596804927524) (lf 50029725442067)) (node (lf 1564849) (lf 963864886713696300) (lf 1564849) (lf 1564849)) (node (lf 14564384969) (lf 1080990361923141728) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521802424) (lf 765686708812726280) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 127005875298467) (lf 1035947770123173978) (lf 8560262121186212380714) (lf 127005875298467)) (node (lf 127007486173379) (lf 900819987475267638) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 1103503963892465676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 6789077436038792790028) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3244369) (lf 8191237155624174780436) (lf 1630343)) (node (lf 11216124826914795126800) (lf 1117024657037197340) (lf 8560289158177139441734) (lf 11216124826914795126800)) (node (lf 130305886871693) (lf 8486457146985404858440) (lf 130305886871693) (lf 130305886871693)) (node (lf 1630363545429098538) (lf 1130522265135022122) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161207443) (lf 117656804573195) (lf 8781532967083465801750) (lf 14161207443)) (node (lf 12416639157) (lf 131955757547606) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406036) (lf 116556689047636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 811059) (lf 7453115184498247565320) (lf 811059) (lf 811059))) (node (node (lf 156132597514252) (lf 954865384644313146) (lf 891802891542118436) (lf 156132597514252)) (node (lf 14161633475) (lf 8043600170231632674868) (lf 14161633475) (lf 14161633475)) (node (lf 122610245066907) (lf 9150666050922397696102) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523735135) (lf 8781478916191355863048) (lf 8523735135) (lf 8523735135))) (node (node (lf 102816082665643) (lf 136348770959456) (lf 972874282441506864) (lf 102816082665643)) (node (lf 57730333745223) (lf 9150548930943806783542) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003056068993060733092) (lf 134700107169812) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227943) (lf 8781388846397831544844) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 828739302619283468) (lf 1106053)) (node (lf 97318390292621) (lf 94564442800156) (lf 8781541992974418231352) (lf 97318390292621)) (node (lf 128107668906181) (lf 1116992771602710582) (lf 128107668906181) (lf 128107668906181)) (node (lf 127008828350631) (lf 1130534358420930582) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217674757) (lf 3293535) (lf 7305649325995941199894) (lf 42334217674757)) (node (lf 6863008549520194945170) (lf 126455917625396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972619) (lf 9150611991234194735176) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 1130525564609478712) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546408279781031942) (lf 13422878792) (lf 7305649328194964455450) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 128658296356966) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441649815) (lf 1026938371241181270) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 7453160220494521352200) (lf 2007269) (lf 2007269))) (node (node (lf 12013887651) (lf 954875280517398604) (lf 8191210143922015158310) (lf 12013887651)) (node (lf 117111478853765) (lf 1035926877187604532) (lf 117111478853765) (lf 117111478853765)) (node (lf 105784551419033653416149022) (lf 1103486371437723656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178761) (lf 7969903241739952013320) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3277119) (lf 8560289126291302236172) (lf 1089541)) (node (lf 8707709974640019669132) (lf 109959619084316) (lf 7969876249829001691198) (lf 8707709974640019669132)) (node (lf 99740291233317385855918090) (lf 963872583295090746) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755017) (lf 1130496975964553252) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253959) (lf 3342697) (lf 7010555464011580047382) (lf 253959)) (node (lf 34638441930791) (lf 128655343566906) (lf 34638441930791) (lf 34638441930791)) (node (lf 101553901283135817486237712) (lf 8855401037858544992332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192090831) (lf 138001997496390) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220745) (lf 15704612970) (lf 855768596964950042) (lf 1220745)) (node (lf 11732412989545260630046) (lf 8043618180232095678508) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426882133) (lf 1035947769519194202) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 7969732104954111623176) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026915284114751620) (lf 1053958870097805396) (lf 7305739408983605051434) (lf 1026915284114751620)) (node (lf 56630687883331) (lf 1116991672091082804) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181475939) (lf 1130493675819008012) (lf 7181475939) (lf 7181475939)) (node (lf 3293455) (lf 6789068428839538032652) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 7453277320681902964756) (lf 11074183301)) (node (lf 16040468655) (lf 126450683084828) (lf 972885277557784644) (lf 16040468655)) (node (lf 44535388921925) (lf 9150639005135377612858) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 1103500667102363686) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436219409) (lf 3506547) (lf 7231979443291280621590) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 13690994764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8043744303020015894674) (lf 9150639015030982262860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584210993) (lf 1130531064315183192) (lf 7584210993) (lf 7584210993))) (node (node (lf 50031738707987) (lf 837769595577647158) (lf 7969759141945038684196) (lf 50031738707987)) (node (lf 104466222612656) (lf 1035922479141093420) (lf 104466222612656) (lf 104466222612656)) (node (lf 16711885013) (lf 1117021358502264928) (lf 16711885013) (lf 16711885013)) (node (lf 2056411) (lf 7231916385199915925512) (lf 2056411) (lf 2056411))) (node (node (lf 1035927981061849222) (lf 1117012563684425818) (lf 828759093828583472) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 8043699250522946633782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1603336999258325028) (lf 1130485979774369812) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277083) (lf 8191029985643268849676) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3424597) (lf 8560181044298291658772) (lf 9740205138888510980100)) (node (lf 16174686383) (lf 102266124582956) (lf 1044946171204337738) (lf 16174686383)) (node (lf 1062962225558880396) (lf 8043744296414825070664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 131407411962059) (lf 1130504673351368752) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 94567328481308) (lf 8560181045397803286550) (lf 1220629)) (node (lf 16711622839) (lf 126458467762266) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 1053958869493825620) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 5534689829625983565832) (lf 2056437) (lf 2056437))) (node (node (lf 4228112411) (lf 102261024309259) (lf 8560262117887677497380) (lf 4228112411)) (node (lf 46734412161093) (lf 819754096684089396) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675162) (lf 1080992561886003306) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1040505) (lf 855758701360300040) (lf 1040505) (lf 1040505))) (node (node (lf 129205167022243) (lf 126452897923174) (lf 7231979461982978293816) (lf 129205167022243)) (node (lf 57729796874309) (lf 8634058111277509328950) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 1130531059751780372) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162411) (lf 7231871351402665394188) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 7231889365801174908940) (lf 286725)) (node (lf 8633913991695749628042) (lf 136348502573176) (lf 8191210153817619808312) (lf 8633913991695749628042)) (node (lf 57730333810761) (lf 1053942375477149750) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798886) (lf 1130494776001740822) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 106507) (lf 3408215) (lf 8560289130689348747284) (lf 106507)) (node (lf 3959857203) (lf 11543511084) (lf 1071975465952673872) (lf 3959857203)) (node (lf 5436465227) (lf 9150548940839411433544) (lf 5436465227) (lf 5436465227)) (node (lf 9224444023324234498218) (lf 138000521101360) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 12147925139) (lf 117656804573212) (lf 999881586957221910) (lf 12147925139)) (node (lf 1531963) (lf 15301640288) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 8634058128869695373398) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 666607517010395144) (lf 2023651) (lf 2023651))) (node (node (lf 1335331) (lf 954873081494143048) (lf 7231952430489609371686) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 918833286473154612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853197) (lf 1103463281693196296) (lf 14832853197) (lf 14832853197)) (node (lf 925793) (lf 882780299124572168) (lf 925793) (lf 925793)))) (node (node (node (lf 1138823) (lf 3211577) (lf 855760900383555596) (lf 1138823)) (node (lf 103915728511141) (lf 1035926877187244060) (lf 999900278654894136) (lf 103915728511141)) (node (lf 972888033719779464) (lf 9150485882748046737466) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870068535266394310) (lf 1130504671874973722) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136398098442) (lf 3391845) (lf 747680006884605974) (lf 81000834017453136398098442)) (node (lf 1387137825643986964) (lf 116560447045686) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1071978770998051014) (lf 8855491107652069310536) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856929895) (lf 138001460625470) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 963870385950048390) (lf 14228217940) (lf 7010528444612839030810) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 136355146301546) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804653068439) (lf 1080981566769725526) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 6125012661583527231496) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773348923200854310916) (lf 1117004866834595916) (lf 8191237165519779430438) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 8486529193584326639668) (lf 125908377182341) (lf 125908377182341)) (node (lf 122610177982670) (lf 1130514566271811592) (lf 122610177982670) (lf 122610177982670)) (node (lf 3326217) (lf 8191327221019652587528) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 8781325800401094754324) (lf 1409392645)) (node (lf 4228259887) (lf 1080980466318344220) (lf 972881979022901310) (lf 4228259887)) (node (lf 120410282221763) (lf 981886981804605498) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282160193960349040712) (lf 137999715794980) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433739) (lf 3539307) (lf 7969786155846221561878) (lf 1433739)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 1026932871938179148) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 1130522267282505802) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1515657) (lf 1106046) (lf 8560181047596826542106) (lf 1515657)) (node (lf 12819325103) (lf 9150485875051465343020) (lf 12819325103) (lf 12819325103)) (node (lf 66526963769429) (lf 1117012562812010586) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032761) (lf 7453232278088559411208) (lf 8121032761) (lf 8121032761))) (node (node (lf 56628540137507) (lf 117656804655190) (lf 882798990822244394) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 8486340043499488362550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 1103486371706159116) (lf 15369789603) (lf 15369789603)) (node (lf 3277077) (lf 666609716033650700) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73735) (lf 3375437) (lf 8191183112428646236180) (lf 73735)) (node (lf 16040452263) (lf 1080989262411497500) (lf 8781695121958818873412) (lf 16040452263)) (node (lf 1495239061920104460) (lf 7896125307828606435400) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1117024664621465800) (lf 1130500274902138922) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3422773267) (lf 3219847) (lf 8191210135125922136086) (lf 3422773267)) (node (lf 1515577) (lf 14227865684) (lf 1515577) (lf 1515577)) (node (lf 1531270608053633044) (lf 8855401042256591503444) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192074417) (lf 5460866824533992112136) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102264984453258) (lf 100064618610742) (lf 7231979450987862016036) (lf 102264984453258)) (node (lf 13356277955) (lf 1026915281496997932) (lf 13356277955) (lf 13356277955)) (node (lf 1558297154224275530) (lf 9150639028225121796196) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007277) (lf 7231952413996934955016) (lf 2007277) (lf 2007277))) (node (node (lf 32438613270563) (lf 125353654517856) (lf 7969876242132420296752) (lf 32438613270563)) (node (lf 44535120453701) (lf 9150503894947532996662) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 1130496974890811412) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473693) (lf 6493947545257412608012) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 792710505600253964) (lf 155659)) (node (lf 24741897609229) (lf 12214255644) (lf 882806687403638840) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 8855464076158700388406) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407277777095) (lf 1130507970141470742) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155211) (lf 3359067) (lf 6789095455934860443670) (lf 1155211)) (node (lf 12148170915) (lf 131952938975276) (lf 8781695132953935151192) (lf 12148170915)) (node (lf 5302214727) (lf 981894678385999944) (lf 5302214727) (lf 5302214727)) (node (lf 16175177963) (lf 1130531061630828592) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295670933) (lf 11543085063) (lf 8560262110191096102934) (lf 14295670933)) (node (lf 1414162721943142426) (lf 16643981408) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 103367511432038939215151126) (lf 1026938369496318038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 6124994647185017716744) (lf 2056403) (lf 2056403))) (node (node (lf 11208532131) (lf 1026930675263766600) (lf 7969822193439333613606) (lf 11208532131)) (node (lf 125907571876035) (lf 918833288486420532) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690034775) (lf 1130493675550572552) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 8781532959386884407304) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3359035) (lf 7969876222341210996748) (lf 1204363)) (node (lf 130304007577741) (lf 1080963973643681820) (lf 8560262128882793775160) (lf 130304007577741)) (node (lf 1663051) (lf 918836587021303866) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1130514567479771162) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 3539301) (lf 6494019608349008805910) (lf 918828891447050372)) (node (lf 103915996995749) (lf 126456051843126) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843418185) (lf 1080973870188331080) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324303) (lf 1130531062570352702) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14563860629) (lf 1106016) (lf 7010591495007622332442) (lf 14563860629)) (node (lf 1548469) (lf 16644030584) (lf 1548469) (lf 1548469)) (node (lf 9076798002144061571222) (lf 1080983764853325914) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 693629114774667272) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229436579) (lf 963886877818667092) (lf 972868784883367974) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 8634112153373526245428) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 122610177982670) (lf 1130531058946473992) (lf 122610177982670) (lf 122610177982670)) (node (lf 3260685) (lf 8781650052977196253192) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 8191093040436098662420) (lf 4630683653)) (node (lf 7449468971) (lf 1080981565829988380) (lf 8781695118660283990078) (lf 7449468971)) (node (lf 129207314768067) (lf 8486529196882861523002) (lf 129207314768067) (lf 129207314768067)) (node (lf 136904835916005) (lf 1130500274633703462) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695919) (lf 3309935) (lf 7231952421693516349462) (lf 1695919)) (node (lf 105015642841255) (lf 126457259802696) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916739) (lf 112158642536524) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317913600174) (lf 134704670638160) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 972878684649324680) (lf 94567328907308) (lf 8560262112390119358490) (lf 972878684649324680)) (node (lf 1564861) (lf 954857685445673004) (lf 1564861) (lf 1564861)) (node (lf 136903762043093) (lf 1117018059967332448) (lf 136903762043093) (lf 136903762043093)) (node (lf 136904835801273) (lf 8781397851398063046664) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10847144912192639614982) (lf 117656804900950) (lf 8560181056392919564330) (lf 10847144912192639614982)) (node (lf 127007486189767) (lf 7822320307239519846454) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442819) (lf 1130514566540247052) (lf 15772442819) (lf 15772442819)) (node (lf 3227927) (lf 8781316788803793485836) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3539277) (lf 8191210134026410508308) (lf 1122439)) (node (lf 1369121227842879504) (lf 1080990361923141660) (lf 1044943972181082182) (lf 1369121227842879504)) (node (lf 130305886871749) (lf 918844283602698312) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076604459) (lf 1130512369530224682) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 100064618266635) (lf 882787995705966614) (lf 14161191059)) (node (lf 171531867463734) (lf 119861129461846) (lf 171531867463734) (lf 171531867463734)) (node (lf 119311307415701) (lf 1053958868151566420) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990128) (lf 6789032397843495747592) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 981886983751221386) (lf 100064618856502) (lf 882795692287361060) (lf 981886983751221386)) (node (lf 13624729795) (lf 1116987274044571692) (lf 13624729795) (lf 13624729795)) (node (lf 121510733439179) (lf 8855491124144743727206) (lf 121510733439179) (lf 121510733439179)) (node (lf 1941693) (lf 7969822176946659196936) (lf 1941693) (lf 1941693))) (node (node (lf 90068884478223274941366282) (lf 128652189450336) (lf 8560181059691454447664) (lf 90068884478223274941366282)) (node (lf 48933703852103) (lf 8043744286519220420662) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307497435301) (lf 1130507970007253012) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309861) (lf 738667310071709708) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3326257) (lf 7231952416195958210572) (lf 548883)) (node (lf 1351106279510409228) (lf 15435874332) (lf 7969885253729721565240) (lf 1351106279510409228)) (node (lf 128107668906183) (lf 9150639002936354357302) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608413863) (lf 1103500666028621846) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3490139) (lf 8191048005539336503318) (lf 1155085)) (node (lf 12282388627) (lf 117659824472116) (lf 12282388627) (lf 12282388627)) (node (lf 7449731143) (lf 1117002666804510792) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 1130514569493037112) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777031044682629126) (lf 12214919222) (lf 8781695096670051434518) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 131956697071716) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881991) (lf 117656200675414) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 7010438362724686807048) (lf 1728691) (lf 1728691))) (node (node (lf 11476983971) (lf 1117002668079775816) (lf 7453340380972290916390) (lf 11476983971)) (node (lf 117111747322053) (lf 8486484157588052852788) (lf 117111747322053) (lf 117111747322053)) (node (lf 69825498701855) (lf 1130500272620437512) (lf 69825498701855) (lf 69825498701855)) (node (lf 3318163) (lf 8560181037701221892104) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3162431) (lf 7969885229540465754124) (lf 1597587)) (node (lf 8707709976289488486564) (lf 963880277192015900) (lf 7305793463174249873470) (lf 8707709976289488486564)) (node (lf 58829979607107) (lf 8043744288718243676218) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755045) (lf 1130531060154433562) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385041) (lf 3457383) (lf 8560054944608236683286) (lf 385041)) (node (lf 9002857884217955877012) (lf 119859250413626) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192721) (lf 954875279644983372) (lf 62128917192721) (lf 62128917192721)) (node (lf 110621361578709332299202606) (lf 1130525565414785092) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416376969) (lf 15436144742) (lf 8191183115727181119514) (lf 12416376969)) (node (lf 69823216705591) (lf 819749696624312364) (lf 69823216705591) (lf 69823216705591)) (node (lf 1777753) (lf 1026940570264436826) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 7231862342004387381256) (lf 16712130775) (lf 16712130775))) (node (node (lf 125906229436549) (lf 116557561462868) (lf 8560289140584953397286) (lf 125906229436549)) (node (lf 47833655337027) (lf 1053941277307781172) (lf 47833655337027) (lf 47833655337027)) (node (lf 6510288977) (lf 1103464381473275916) (lf 6510288977) (lf 6510288977)) (node (lf 3211535) (lf 6124985642184786214924) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 7010528441314304147476) (lf 10000375941)) (node (lf 11879702699) (lf 1080983764853276700) (lf 8560181070686570725444) (lf 11879702699)) (node (lf 8634058123378647646346) (lf 8855473085556978401338) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835915977) (lf 1130512369261789222) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957261) (lf 3391859) (lf 7969822184643240591382) (lf 5435957261)) (node (lf 135802505322663) (lf 13422805064) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 1026932873683042380) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 138004682096720) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738724379) (lf 1026919680147488820) (lf 7305658340891777351716) (lf 50031738724379)) (node (lf 1548473) (lf 981879283209945132) (lf 1548473) (lf 1548473)) (node (lf 16711885015) (lf 1117019159478976608) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 7969759126551875895304) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 127005875364007) (lf 1035947767908483083) (lf 8781650071668893925418) (lf 127005875364007)) (node (lf 127008023044291) (lf 8412616117599299239990) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603338648727339076) (lf 1130525561656688652) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3162395) (lf 7231799293808627335180) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3293521) (lf 8781532965983954173972) (lf 1122313)) (node (lf 1369155862660497424) (lf 131949851967516) (lf 8781650087062056714310) (lf 1369155862660497424)) (node (lf 121509793800333) (lf 8855392028460266979400) (lf 121509793800333) (lf 121509793800333)) (node (lf 1630363545428901930) (lf 1130525563669954602) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013756563) (lf 9060483083) (lf 891795194960723990) (lf 12013756563)) (node (lf 136901614297269) (lf 136353804124246) (lf 136901614297269) (lf 136901614297269)) (node (lf 9002984002601856041108) (lf 1026937271729553492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 679987) (lf 630578719991365640) (lf 679987) (lf 679987))) (node (node (lf 1279038238836817932) (lf 963872583899070522) (lf 7969885242734605287460) (lf 1279038238836817932)) (node (lf 15235375299) (lf 819754094670823476) (lf 15235375299) (lf 15235375299)) (node (lf 122610245001371) (lf 1080990362862747750) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523735103) (lf 7231979435594699227144) (lf 8523735103) (lf 8523735103))) (node (node (lf 102815948431523) (lf 9060728928) (lf 8191327243009885143088) (lf 102815948431523)) (node (lf 48933166964745) (lf 963870384271835190) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074083391570215076) (lf 137998642053140) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260711) (lf 6272640659568023879692) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 7969822179145682452492) (lf 1138821)) (node (lf 130304007577771) (lf 1035922479140667420) (lf 909828285167910968) (lf 130304007577771)) (node (lf 119310502109321) (lf 8043681238323460374586) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941383) (lf 1130493676758532122) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 3318163) (lf 6272640665065582018582) (lf 42334217805837)) (node (lf 1482805) (lf 128654940913716) (lf 1482805) (lf 1482805)) (node (lf 16040714443) (lf 1026930674659786824) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 1130534360702631992) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282159251) (lf 13422911560) (lf 6272640667264605274138) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 131956831289446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122609976631495) (lf 1035945570495938646) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007253) (lf 675614716265152520) (lf 2007253) (lf 2007253))) (node (node (lf 15235113123) (lf 981896878281670732) (lf 8781505954281794551846) (lf 15235113123)) (node (lf 125907571875973) (lf 1053941275965521972) (lf 125907571875973) (lf 125907571875973)) (node (lf 105785658228184424664121374) (lf 1130507969201946632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211529) (lf 972852292208951304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3309887) (lf 6124994653782087483412) (lf 872488965)) (node (lf 8707709976289488437388) (lf 981896874993221660) (lf 891817185193279550) (lf 8707709976289488437388)) (node (lf 99740291233317385788735498) (lf 981886979791339578) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 1130500274499485732) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385055) (lf 3359083) (lf 7231916392896497319958) (lf 385055)) (node (lf 34638441930775) (lf 131953878499386) (lf 34638441930775) (lf 34638441930775)) (node (lf 101553901350691461298487312) (lf 9150548943038434689100) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090799) (lf 1130525565549002822) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1515669) (lf 16107233392) (lf 8191210137324945391642) (lf 1515669)) (node (lf 11732696719070832476190) (lf 8633913990591875072044) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332287348809) (lf 8855491117547673960538) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 6272640657369000624136) (lf 16577650871) (lf 16577650871))) (node (node (lf 1026919682161262724) (lf 1080980467862077524) (lf 828755795293700138) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 7379535399074901999670) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 1103473177566429196) (lf 7181492323) (lf 7181492323)) (node (lf 3326223) (lf 7010429357724455305228) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 8560081965106489327636) (lf 13221666949)) (node (lf 11745452199) (lf 128649974775836) (lf 999906875724660804) (lf 11745452199)) (node (lf 44535388921869) (lf 1053944575842664506) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803273) (lf 1130522264866586662) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1204243) (lf 3252619) (lf 7305766419586253045782) (lf 1204243)) (node (lf 9076653869361651925142) (lf 125358016593996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 1053954471447314508) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 1130534362850115672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85231410240267290920763402) (lf 900819990092513334) (lf 7010555471708161441828) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1053936877919010860) (lf 1597507) (lf 1597507)) (node (lf 16711885001) (lf 128651317035104) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 7305703361494888349704) (lf 2056379) (lf 2056379))) (node (node (lf 1035927981531652230) (lf 119855828156506) (lf 8781478938181588418608) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 918834385984782390) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1603338648727093284) (lf 1130488178797658132) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3293467) (lf 8559964867118130970636) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1188989884648439812) (lf 3473749) (lf 909808493958610964) (lf 1188989884648439812)) (node (lf 16174686381) (lf 109962706092076) (lf 1071967769371213898) (lf 16174686381)) (node (lf 1062970472097464460) (lf 963880277863219272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 131407411962027) (lf 1130507971886301232) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801187861) (lf 100064618266652) (lf 8781541974282720559126) (lf 46732801187861)) (node (lf 1515701) (lf 128657491050586) (lf 1515701) (lf 1515701)) (node (lf 52232775721031) (lf 9150666041026793046100) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 6124985639985762959368) (lf 2007267) (lf 2007267))) (node (node (lf 6375596059) (lf 1053944576715079738) (lf 7010528451209908797478) (lf 6375596059)) (node (lf 55530505183301) (lf 837768493180338228) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224371956933029609626) (lf 1117021358905032810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040497) (lf 7969849198544423469064) (lf 1040497) (lf 1040497))) (node (node (lf 6862972516324592599178) (lf 126452293746699) (lf 7305766438277950718008) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 9150566945342316298294) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 1103512760522489876) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195179) (lf 747674509326467084) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 765688907835981836) (lf 548869)) (node (lf 1417261) (lf 136348771008632) (lf 8781505964177399201848) (lf 1417261)) (node (lf 48933703852041) (lf 1080963973644025910) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214755541699262988326) (lf 1130496975025029142) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 221195) (lf 3424599) (lf 6125012669280108625942) (lf 221195)) (node (lf 3959873587) (lf 125355869110316) (lf 1044957166320730192) (lf 3959873587)) (node (lf 5436465223) (lf 963880279876485192) (lf 5436465223) (lf 5436465223)) (node (lf 9224444023324234301610) (lf 1103500667773452336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408787) (lf 9328918556) (lf 1044917583902015510) (lf 14295408787)) (node (lf 34638576115755) (lf 15435874400) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427317907527) (lf 8855419057754612645974) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023635) (lf 7969660047360073564168) (lf 2023635) (lf 2023635))) (node (node (lf 2617548835) (lf 963880280480464968) (lf 7305739406784581795878) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 8486421107193269551156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 1103464381204840456) (lf 14832804045) (lf 14832804045)) (node (lf 3162371) (lf 7969876220142187741192) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3227961) (lf 8191210129628363997196) (lf 1204359)) (node (lf 97318390243469) (lf 1116991671687872540) (lf 1044936275599687736) (lf 97318390243469)) (node (lf 1044945627757707400) (lf 8043699252721969889338) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266394278) (lf 1130507970409906202) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 3424613) (lf 7969741119849947774998) (lf 112711552835717)) (node (lf 1387139475112755220) (lf 117659958689846) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53331750412361) (lf 9150639012831959007304) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574827) (lf 1103500668712976446) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237141) (lf 14362402902) (lf 8781415875692177211418) (lf 1237141)) (node (lf 1548475) (lf 15704506474) (lf 1548475) (lf 1548475)) (node (lf 135804116066455) (lf 1117010363788755030) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 6272586614173472079880) (lf 8523800679) (lf 8523800679))) (node (node (lf 10773348927598900822020) (lf 1117004867103031372) (lf 891803991053746214) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 8634103146174271488052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967062742) (lf 137997836746760) (lf 14967062742) (lf 14967062742)) (node (lf 3178765) (lf 8560262102494514708488) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 8559982885914686996500) (lf 2483134469)) (node (lf 7449485359) (lf 116556688949276) (lf 1044939574134571070) (lf 7449485359)) (node (lf 129206375243971) (lf 1080966172667281466) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605860044872) (lf 1130525563267301412) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1695883) (lf 3162479) (lf 8191147084731138834454) (lf 1695883)) (node (lf 105015777091751) (lf 119860189937736) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107619411) (lf 1035940071327137868) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317913796814) (lf 1130525565817438282) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1777801) (lf 1032203) (lf 909811792493494298) (lf 1777801)) (node (lf 12819292335) (lf 900814491930394668) (lf 12819292335) (lf 12819292335)) (node (lf 66526426865737) (lf 1035953265466703968) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 747672310303211528) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628540203047) (lf 117657073090646) (lf 8560172049193664806954) (lf 56628540203047)) (node (lf 113812943986883) (lf 8633913996089433210934) (lf 113812943986883) (lf 113812943986883)) (node (lf 15772475619) (lf 1130507969470382092) (lf 15772475619) (lf 15772475619)) (node (lf 3326229) (lf 7969660049559096819724) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3440973) (lf 8781478922788425629716) (lf 188423)) (node (lf 16040583343) (lf 1117018059967332380) (lf 8560199086184591867974) (lf 16040583343)) (node (lf 1495237412451287052) (lf 918844281589432392) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1117024664621449416) (lf 1130504672948715562) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 5570256915) (lf 3416479) (lf 8781505945485701529622) (lf 5570256915)) (node (lf 66524279136309) (lf 125358553464916) (lf 66524279136309) (lf 66524279136309)) (node (lf 1531272257522401300) (lf 9150548947436481200212) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507057856689) (lf 5534653800828964536328) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119857170497674) (lf 100064887046198) (lf 7305766427282834440228) (lf 119857170497674)) (node (lf 13624713411) (lf 1035922480751755308) (lf 13624713411) (lf 13624713411)) (node (lf 1558297154224275482) (lf 1053967665586847844) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2007261) (lf 7305739390291907379208) (lf 2007261) (lf 2007261))) (node (node (lf 58827831877675) (lf 126452897726560) (lf 891809488611885104) (lf 58827831877675)) (node (lf 48933166964805) (lf 918834387998048310) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307766132933) (lf 1103478675661520916) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490077) (lf 6272631652368769122316) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 7969786150348663422988) (lf 286731)) (node (lf 26941055082509) (lf 14362001436) (lf 7969876246530466807864) (lf 26941055082509)) (node (lf 119310502125765) (lf 8634112154473037873206) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777063) (lf 1130512368188047382) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269899) (lf 3391835) (lf 7010456384819777716246) (lf 1269899)) (node (lf 12148170899) (lf 136350985551916) (lf 8781695136252470034526) (lf 12148170899)) (node (lf 6375989323) (lf 1026930672914923592) (lf 6375989323) (lf 6375989323)) (node (lf 15906726117) (lf 1130534360165761072) (lf 15906726117) (lf 15906726117))) (node (node (lf 954862087049461892) (lf 11543863340) (lf 8781623039076013375510) (lf 954862087049461892)) (node (lf 105016045559979) (lf 1032288) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511405016791359471638) (lf 1053959967663194198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 6272568599774962565128) (lf 2056371) (lf 2056371))) (node (node (lf 11476967587) (lf 1035937874518523976) (lf 8191183122324250886182) (lf 11476967587)) (node (lf 117111747289283) (lf 954862083492184116) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701915) (lf 1103473177297993736) (lf 69825498701915) (lf 69825498701915)) (node (lf 3252619) (lf 891787498379329544) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3473723) (lf 8191237151226128269324) (lf 1335435)) (node (lf 103915460010125) (lf 1116992771199516700) (lf 8781623057767711047736) (lf 103915460010125)) (node (lf 50032947060803) (lf 8412670162993851039802) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870067985174806694) (lf 137999044706330) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112161729912970) (lf 3359079) (lf 765694405394120726) (lf 112161729912970)) (node (lf 99517816152213) (lf 136351656640566) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 1117002667207360584) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834702) (lf 1130534361105285182) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1237129) (lf 1138784) (lf 7305739400187512029210) (lf 1237129)) (node (lf 1548461) (lf 810742497369554988) (lf 1548461) (lf 1548461)) (node (lf 9076770979996205891734) (lf 1117012562409160794) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 7969687068957837836296) (lf 7986798647) (lf 7986798647))) (node (node (lf 99517413499013) (lf 981901276059746388) (lf 999890383050244134) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 9150620987438333214772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332690018385) (lf 1130534357481406472) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293453) (lf 5534689831825006821388) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 6272640663966070390804) (lf 9463472261)) (node (lf 4228243495) (lf 117656200593436) (lf 891820483728162884) (lf 4228243495)) (node (lf 8043708269824413548682) (lf 8855464078357723643962) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 1130504672680280102) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 113261375733894) (lf 3342703) (lf 7305739397988488773654) (lf 113261375733894)) (node (lf 105015642841239) (lf 128656283091016) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 8486529206778466173004) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317645164718) (lf 138003205521488) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269787) (lf 900818890580885556) (lf 8560289133987883630618) (lf 1269787)) (node (lf 12819308721) (lf 9150539918246993887276) (lf 12819308721) (lf 12819308721)) (node (lf 14564384981) (lf 125352782102624) (lf 14564384981) (lf 14564384981)) (node (lf 1121531563521933528) (lf 6789167505832317108232) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10847144912193109417990) (lf 117657073336406) (lf 8560199070791429079082) (lf 10847144912193109417990)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772442787) (lf 134699570298892) (lf 15772442787) (lf 15772442787)) (node (lf 3277079) (lf 6124994649384040972300) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3178833) (lf 8560145015501272629268) (lf 1237127)) (node (lf 1369155862660497452) (lf 126452293746716) (lf 8191327255104513048646) (lf 1369155862660497452)) (node (lf 112713566560397) (lf 7896161336625625464904) (lf 112713566560397) (lf 112713566560397)) (node (lf 58830516477995) (lf 1130514568553513002) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 109960223064075) (lf 7969876227838769135638) (lf 10403111059)) (node (lf 171531867463732) (lf 14362083414) (lf 171531867463732) (lf 171531867463732)) (node (lf 121510330671253) (lf 1080980466318442580) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124957360) (lf 7231754255613330292744) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 15944730714125) (lf 100064887291958) (lf 8191237164420267802660) (lf 15944730714125)) (node (lf 14161600707) (lf 6863008549512073887796) (lf 14161600707) (lf 14161600707)) (node (lf 121510733373595) (lf 9150639029324633423974) (lf 121510733373595) (lf 121510733373595)) (node (lf 1810621) (lf 8191183105831576469512) (lf 1810621) (lf 1810621))) (node (node (lf 90068884532267570048622602) (lf 131950455947360) (lf 8781541988576371720240) (lf 90068884532267570048622602)) (node (lf 57729796874311) (lf 963870382258569270) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041039229124) (lf 1103489670777962516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162407) (lf 7969732107153134878732) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548899) (lf 3375413) (lf 7305739392490930634764) (lf 548899)) (node (lf 97318390292645) (lf 16643981340) (lf 8191246182614638837816) (lf 97318390292645)) (node (lf 119310502125705) (lf 1053942376819408950) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143526599) (lf 1130525562327777302) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740152582149) (lf 3162463) (lf 8559982887014198624278) (lf 24740152582149)) (node (lf 12550824099) (lf 119858847760436) (lf 12550824099) (lf 12550824099)) (node (lf 7449862223) (lf 109959619280968) (lf 7449862223) (lf 7449862223)) (node (lf 16175177933) (lf 134702523088952) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777044238822162438) (lf 12214951990) (lf 6272631660065350516762) (lf 10256777044238822162438)) (node (lf 105015911276699) (lf 136354743648356) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653084887) (lf 8855464093750886432854) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 7231799291609604079624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013854883) (lf 109960223506504) (lf 855775194034716710) (lf 12013854883)) (node (lf 125907840344261) (lf 8855419039062914973748) (lf 125907840344261) (lf 125907840344261)) (node (lf 69825364451415) (lf 1103483072902791176) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 8781541966586139164680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3211583) (lf 8560181039900245147660) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1080973869248479260) (lf 7453367415764194721854) (lf 8707655931444491223180)) (node (lf 99739700883462732043010058) (lf 963872581281824826) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 1130534358689366042) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647185) (lf 3228009) (lf 8781415873493153955862) (lf 647185)) (node (lf 9002857885867424645268) (lf 12483035194) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553901350691461298487368) (lf 8043744298613848326220) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110621361574202983892762670) (lf 1130534361507938372) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14563860617) (lf 15435874315) (lf 8781478926086960513050) (lf 14563860617)) (node (lf 69823216705583) (lf 819749698637578284) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287348821) (lf 8634112174264247173210) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 7305649318299359805448) (lf 16712130743) (lf 16712130743))) (node (node (lf 810742502000967812) (lf 1026937272333533268) (lf 8781650069469870669862) (lf 810742502000967812)) (node (lf 47834058006599) (lf 9150666023434607001652) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859683) (lf 1130485979237498892) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 6272559594774731063308) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 7969759133148945661972) (lf 11074117765)) (node (lf 11879702695) (lf 119855223881756) (lf 909834882237677636) (lf 11879702695)) (node (lf 8634058124478159274122) (lf 1035930177333149754) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 1130514568285077542) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473609) (lf 3424627) (lf 8191183113528157863958) (lf 3288473609)) (node (lf 135801968320663) (lf 116561923440716) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569923) (lf 9150621000632472748108) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913457) (lf 1103503968992739416) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50029859659795) (lf 1053941277911760948) (lf 7010528450110397169700) (lf 50029859659795)) (node (lf 1548465) (lf 981879285223211052) (lf 1548465) (lf 1548465)) (node (lf 136903762026697) (lf 126452293746784) (lf 136903762026697) (lf 136903762026697)) (node (lf 1121530463204868280) (lf 8781415865796572561416) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 819750800901554310) (lf 1053962168901124186) (lf 7231952435987167510576) (lf 819750800901554310)) (node (lf 127008023109831) (lf 9150485880549023481910) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603338648727339044) (lf 1130534357749841932) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3195163) (lf 7453160222693544607756) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188959098322862084) (lf 3342673) (lf 891794095449096212) (lf 1188959098322862084)) (node (lf 1369155862660481040) (lf 136347898544156) (lf 8781695123058330501190) (lf 1369155862660481040)) (node (lf 1062970472097464516) (lf 9150539933640156676168) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1630361895557480490) (lf 1130531061228175402) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161240211) (lf 9060728843) (lf 7969885235038023893014) (lf 14161240211)) (node (lf 1515703) (lf 14362329174) (lf 1515703) (lf 1515703)) (node (lf 9003002017000365523092) (lf 8855491114249139077204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1666396739890462770) (lf 7969624018563054534664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 156132597465100) (lf 981886982408585274) (lf 8191246171619522560036) (lf 156132597465100)) (node (lf 8338874188302428700867) (lf 8412535051706494795828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 120410684874907) (lf 1117019159881777254) (lf 120410684874907) (lf 120410684874907)) (node (lf 8523604031) (lf 7305766411889671651336) (lf 8523604031) (lf 8523604031))) (node (node (lf 129205167038635) (lf 9329164384) (lf 8560262124484747264048) (lf 129205167038635)) (node (lf 57729259986953) (lf 981884780768084022) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1103500665894404116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309863) (lf 6789149493632830849036) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 8191183108030599725068) (lf 1204357)) (node (lf 103915460059301) (lf 94566456066076) (lf 7969903268128231079992) (lf 103915460059301)) (node (lf 128106595131529) (lf 900822186498523194) (lf 128106595131529) (lf 128106595131529)) (node (lf 135805726941351) (lf 1130494776270176282) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 3342687) (lf 7010510428015306260502) (lf 80999653353768227677749252)) (node (lf 31339638464533) (lf 136351522422836) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966972615) (lf 8634112164368642523208) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 1130511271360757822) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429642899) (lf 13691314252) (lf 6789149501329412243482) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 136354877866086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 118211661586583) (lf 8855491115348650704982) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007221) (lf 7969669054559328321544) (lf 2007221) (lf 2007221))) (node (node (lf 1351717) (lf 112159514951756) (lf 7305793449980110340134) (lf 1351717)) (node (lf 125908377247941) (lf 1080962874132398132) (lf 125908377247941) (lf 125908377247941)) (node (lf 105785658228184424395685918) (lf 1130511267736879112) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227913) (lf 999873890375827464) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3326271) (lf 6493929535256949604372) (lf 1409359877)) (node (lf 1433647) (lf 112156629106716) (lf 7969885257028256448574) (lf 1433647)) (node (lf 113813212455107) (lf 8486484160886587736122) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129454227529) (lf 1130507971080994852) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647199) (lf 3441003) (lf 7305703369191469744150) (lf 647199)) (node (lf 65425170178103) (lf 136351925076026) (lf 65425170178103) (lf 65425170178103)) (node (lf 101553901350691461298454544) (lf 963882478899740748) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192058063) (lf 1130531063107223622) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1777813) (lf 16107266160) (lf 882790194729222170) (lf 1777813)) (node (lf 11732696719070564040734) (lf 7822320301741961707564) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 66526963769431) (lf 1053962168028708954) (lf 66526963769431) (lf 66526963769431)) (node (lf 1117028512710705334) (lf 6789149491433807593480) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8412526040113556504708) (lf 1080980468130512980) (lf 8191183124523274141738) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 7527109351664846848054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 1130494775330652172) (lf 15504023779) (lf 15504023779)) (node (lf 3178773) (lf 7231790286609372577804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 8781442893991406600212) (lf 13221798021)) (node (lf 12819226795) (lf 131948912312348) (lf 1044942872669454404) (lf 12819226795)) (node (lf 42336231399437) (lf 9150666026733141884986) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 1130525563401519142) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1543675923) (lf 3408249) (lf 7453340372176197894166) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 136353133035596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 9150666036628746534988) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161873) (lf 1130531064717836382) (lf 7584161873) (lf 7584161873))) (node (node (lf 85232590831888008332066826) (lf 918834388870463542) (lf 7969786163542802956324) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1116987273641721900) (lf 4765294659) (lf 4765294659)) (node (lf 1117012018962530504) (lf 1117024657037197408) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2056429) (lf 792708306576998408) (lf 2056429) (lf 2056429))) (node (node (lf 8486322024707295297670) (lf 119856096591962) (lf 8560145030894435418160) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 8412634131997808754742) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108474425541) (lf 1103472078591655956) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326235) (lf 8781325796003048243212) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188989885118226438) (lf 3490133) (lf 972858889278717972) (lf 1188989885118226438)) (node (lf 131953275027628) (lf 116559775957036) (lf 8560262138778398425162) (lf 131953275027628)) (node (lf 8707854107422429315212) (lf 8412679177889687191624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407411765419) (lf 1130511270421233712) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182836931262867980292) (lf 109960223064092) (lf 909809593470238742) (lf 10182836931262867980292)) (node (lf 16711622837) (lf 131956025983066) (lf 16711622837) (lf 16711622837)) (node (lf 52232775720983) (lf 1080980467258097748) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 6789068426640514777096) (lf 2007251) (lf 2007251))) (node (node (lf 4228112407) (lf 102263910547514) (lf 7231916401692590342182) (lf 4228112407)) (node (lf 55531042054213) (lf 8633977045384704884788) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224362949183415074970) (lf 1117024657439916144) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040481) (lf 8781505937789120135176) (lf 1040481) (lf 1040481))) (node (node (lf 8633859947400709554314) (lf 1080992562758418538) (lf 7453340390867895566392) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 981884782781349942) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 1130534358286712852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244331) (lf 7969741114352389636108) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p39186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ec0c680710e161c0c0ec86252722365408987c90f121e6c41182e9053a06f42f58e7f00860fac03e4009a71e120c00480db1ce2036c3ad875927264b6424f8ec31c5e4e2c7685393831a01c4385870303b218949a893918ec61c3c37d80810276193c15981bc8013091c3ad875904da4ce4405800900ce01ac3c48e071c1e1fec96c81ed0cda38429c7c087011238829a8c0db01ae369a705c18d00ae1d8c38786fb26620acc0db4ddb84c602340e0807102d21d8c3af875d0e1e1bec11a834905720b1c16982b1019e4d0c9989351271e29e46ed829f1cce382c73d8e25049a4e426edcde91bb63774123939182f2021c241806701c64ce406d8df527223a629c7d393271d4d469a89393272a08249cbce2302f238229cace2102f2381a9c9ce0302f238729a8c7630ebe08d4998939326a24e3a9c9ce231c7a382473d8de901c64e42998c08d26614e46033829f05d2044c9c68822a6a302341048e211c0e019c07180a90076013c9a88d92a71f1d8c3af8235011a38f47018e1d01c602a4033803b009e4d446c6538d91c61f229c5c66d0ac62bf29c4c077270f030c99ad3350f354e16284811aa707098c0389381858e075a3edc8cb0fb54dee11a80a89627068458953738eba079c56086ab15714d263ac8a8b15221aac54441c18eba1d649a441698ec61d7c3ae875902d24dcc04681c11d3a098c1a98235269306541024e9d83823924731818700d205a410387630ebe1d7474e80b3017a0d4c747823504be4de41a44e9d9d3a4d223c9c7930f9e044a74ec1c11c92398c0c39373011a05a410387630ebe1d743ac826b048608d412f820500664c6c71b808726f64cf406b8daf06a23a729bdc75d04be1d649b9808d040a00a49aac483019d4cf6121806926714c760eb82b9022507069b98169044e3a3c1108e7904820224103875d268638dc98e826306920b4c70d806702f2070298ec35126e605a41138e8f263a36bc06b82211cf2398c0c580690482022404682070eba1d6c9aa8349019a4cf40e053559cc601a4387870305720b7c0e4937b269b4d343f7531da6e605a41108e791cc6062c9a18e37044e3a3c12081451d3b3a74034812f1c364c74160817926a94dfe0bc8112a6fb00fc03b537b80ca049c03b803f1bfd4de615c937784da4b4c0e4537591c61fba9b9c16906a64dba9b8c8e50fad4dbe3b1875f0eba1d6411c823d0122097c9b5536d847a4dae0c78204a6d3121476a416982d24ccc73c83531d1e082c6eb808d041239249b3c05701514d9622c875b0eb24b642378ec11d6e3b541af83e526be3b849b1c49b0b514d86471884ca6bf121c035817d01861ecc3db87890f1e21bc42884b90b1a0ef29aec0c30fae4d6e47287b4a6571c3c381806f00e20b7c99553598f121e6c03b5357831601a49aac11303924d4e3e788cb0fe94d4606b934f822601dc3e4934d91c61e6a9a5c8e50f814d261a98e8ea68f23a446953338eba1d640489332a63b0374071931ca56b024c95a53138f2a1fda0b4c90f0eba29ec3ad8a83141205a498953458fee030c3ca87baa6771d743ad933aa667097c10041c1a6663b520dcc1b9004207029a1c75d0eb64d060478168817702f405d933f8316072299ed33d0b523b8299ec75d0eb606040be8e1b1c6e4cee077816ca67309b4061933790164cd647187b2a6671d6c3ac80db04da202c3c487b301861214243932ca6630154054532f8eb61d64249848f265b3b0496c8ecaa6571d740648348a65301c41319327831a075a992d31f0ef61e0c5b0532387e23b52990c023006e06da98fcb6d0efe2d7a98ece3726371d743ad9319811e05b298bc52d0a5e4c5624f85a8a627055471b53118e1a1c0c1ed83dd093e14b297ed2fd10594c3e0cb81990e2d4c3609082de9033239c40c53098e3e4c22985c72d0772142a984c28905654c1e39b871905f21d4a982d2bb00714c0e02b81baa6031c64145830105654bfe32e86e8a5fb23a440b52fb8e3a0a2c08682b291af235c37b487b91c221ea97cc30b106322544508830a5ef21e4446c8e911194bd638c86510e9d4bce38c865d0e9d1e662858431110e15943cc8890a5e3142c977c879110723a444152ed96b21dfc5b2481b91c2206a975c27b019d4ba612f81fca5cf09740ff52e58b0e1a6c1cf8476a5c714e4970c4c309c14b7e18f92d125bb02440c7825f03fd087e0c7821f03f94b6e291851d01f114c61b68530a5b3024c24c836d08ad4b5e96b8f9d07de3e4296bd2c91f420fcc7c752d584e24b4e3f788e310150c8e3ae832b06454b463ae8322a59f148c2d252cd848a09cc19e880b106b238c41a52cb865e1dc2964c40507da3e52963c853258b232c3e752c387b64b0630486110e2d4afe194828b05614af606380cb00714aee0c881930e2d4ae6039849907b14ade04987591b564ad624d8456a5671ba437892b184b64abe25180cea55b238c44b47578e321d5a955c6670cc21ccc3a952a980da0202953c06d254b107c04052a3909a238c43752a1820a06a401c529f84b61b3a298c0930932113a295c5310e0e14aa94ecda50ac636aa94dc1b5035a00e294cc19503f9229647388a4a52f1c44383862b0c4a09940eb5295a52a33bc29d8d10a52b14fc2a28ce4899f13342678038a527065412e81dea52316342638564881b14f425583b90819) (ReplayFast.packedGroup 6 0x1e8c3e893a8a65f125c99747938f26073aa43c779067d5216465883aa90739f41618e08a903038c0bc808906120b0c0ae945b28ff4e743ec535b8032030c9ad878aa8fb2274401547b8dca1b2271ec7590eba38f4732936b81224daaa3cc25b0da151dea3b8e36a8c7063ca315477861239e2423c8dd108d51d60c78238a8e7210442b5471811a1d643ae821b040151be44e87dca8db4f74061546b831e06daa34c7b50185519e73283091cf951960489446a8c71d643ae8091042e080a9c1c18d270551860c681b6a8bf0194068809f00f25176a0487aaa8b7038c0895459861207aaa2bc783192d5156263858d0acd514e0389326a8a302240f5544f8d7e1d7c37454478eb21d74a2347b190821ec23d7c803113a1ebaa26c08d044e4d9aa25c3531c4551263bd8bb4a88f065412e8204a88b385c3bc8e1aa887095c0eb4a8d951a35f2a20c7030e1a50fe29981330a5150f60619335a66a01e2993c257264d50ee9a18e26a8731dfc5ce488f91ce223aa1bc12705b950d63dd80c2a867389c99d8e0ca8631d64a17cb27285b1dfc584542b850a0a8aa14c6dd18b14ee603487590eba4cfc0e493b91c41509e36986c8a84b3a8c2488eaea53b06141014a8d8f0635720b5c08f0eb61d7401f8ded01d605aa3e0c7c111ca1e72486c26b121a05a40048a91151a5092541ce210cda38b253dd29d1b15243699987030e1e099c3ae834906a2509c16f933b271e5084995875b152229ec541890f121a033c241849d0946166499c80db1da23b0c2b18e2e8b3305642cc8e32a84f1d74133834906a209ac3ad87030ebe1d6438682d3284e1b2436884a109461bc42998a9115062a049928a890b2e197475e83b914f9509e37d87030c1e1d4499254258ef62a3aa11c75f0eb2128c37886cca84309041218e4aa74f128c2d4538580ce39d473693a703024e12a0fc363003150663ae941886170554185541d8eb21b2436886d309064e4aa0dc267048601a43ac933d09061b4436685f90da64b549db541985ee0d22185c2850615505e17e81b6a6e7030c9ad87fc8ff7238c3fd478f8eb61d6473792d91cd91e26034824701861edc3c787f30f661e244058759276e4cf42fc9373164e1aa413a54158122097c3ae87590402081c99e5413831618040e8541180d24cfc0e786011cd9503e061940d8f264cfaa05c8dd0fe54d260898e06951b1d64385870315224d2454586270ca21a9c546540991ba1e7aa03c75b0eb2369496c8da2a6fb01a49be54059cae4b6472a540389163962a00c0670186382c08d52fd81b6030a185c2a125fa0c2a416c8e910594ffe3ad875927fb4b6475d53fb828a364a9d1c7fd274609c2609c759182e304c3548c0ea7f31d74387870306a20b7c1a453f79cae180475c47a991ca1ea29fac75d0eb6350c63081e702b24e4a9f9c2b9267d4fc63ad87591c3e38b430092d91c55316e3bd8c5aa7df3aec9d98ed0a68f1bdc9a388a2a7db1dcc69f53eb8d521a9469f53e9811201a40c593b703da1fc49f3c8e50ff91e4e3c987f2a7cb01a49db53b3893e4eca9f1c6a71a754f860ac8c54a7bf395c6d293b701ae4b529eec7b311c61e9a9edc05901594f66046804f01514f5e3538a6ea7ab1d743ac8c570d4e314a9e9c75d0eb634e462a815514d94f4601e879500f6072c3cd80170f1221341df53cf8922125475c479790ae030c3cb87bc8f2b1fbc3fb87890f2a1e6c42a8e7ea79b1e3c9e5c7b701854f269a882470eba1d6c9c78e211cda39c46c984950dba34e462a8159278f030c3d987b70f121e3c3cd88511cff39fc03d53c581860efc3db93c391ba21429e0c22104014efe73b8e730e8e399a9dec7f7113a21529ddc06900d639526b6c089048e1d743ad87592776122c36e8d6d1a7231540f3827110161e243d987ef01864edc0ac8e1ea7771d6c72c8ebb276e12543fb879510aa0efc1e1836309f63b0c24d85aca773061410253b78316072a9dac3630a120f129d9c75b259d4ec60198204a75b01a43ae875903924cfc0c28e6504be08129cace8325b23a0299dc08f2675370e96c8ebc801300249b7933304c605a43ae8dc31cca3704123808501a60d2415c82d31c0e4e9c9d693af26864e529d7c06703814eb62458e70a74f0374071931b1c414e9671592d91c59370e6e1816900124dbc131875f0eba1d641a482d3274a36dc9d386ed1ba21b7459181e715794eae03380d701861ecc3db87890f1e1e6c3e693a980ee000c08953a780ce093404493a71ba2036c2459398a7274e4c06153a782f24d0c6dc53a584161d7c3ac8a8b15221a9c3768a8ca74723944064dc382d20024131875d1b860d2415c82d31c12019c12680891d0a035424593431c464e5c9d0c0e303814e063c787cd0225376e03381128013098c0388ddb031a4e04004539f9c16030a0e0c1c101854e7646e87cc9c171f343c9c8dd0f6d07063c987b88013098c6ed8057011a070403881690eba0d2406782d32686382c1038008a7370364742539981861b749c9c7bb04e64e463ca881280131d7c3ae875b0eb200249ca93972716126c376939102f2384c70886dd0cda31640ac8d3ca7231d647178e2d0dba19b4591538b9cf638cc0c08e009cf705e40be8e1680130ae43ad87590012388c7328e0901c639ec96c849f1d064e2c7454e7f800e0efa73dce8100ce)) (q (ReplayFast.packedGroup 6 0x1d6461b86d10d9a4cf4a44856302fa021c751952529f6038c1a9875d06920ae43af86f11d06183c12093571cad30ee975834f265530de012933d2912158c0be80870e061d7438684a1093a3ae4a92853329f630ec284858f186d52262b1817d010e1d6c3af875929121b3436894ab0126114ca8f845708b239c43c7802b06ba4baca8a86f11cca183ca1054ab8eb21d747518ec31cde03642448091288e080472b827d282a3a0aa44c087018e120c24e8ea31d8639bc06c94471cae5054a90533d8eb61d6499e80932a614cf699e824b2a2e158c0be8025010e01943ac94fb1d86038c06c848901861ecc3da87b711c6239446e886f0fae1ff442887f302ba522436686d10da617e4a8e8eb9292a395c161818b03a15226761848901b2031c06584a11d720fc4a4494ab03d54cf62b1817d010e1d6c3ac815b267a024c24e802b08ad545e0378025267a092ca96856302fa021c03287591d86036424480c30f661edc47188dd10de21443f995170d9a1b4436985f92a3a3ae4a4a93b71cad547624480d900ca0fc425f858d0785545e04385631d8603640be80650912030c3db88dd10a21ed447287fd0fae1ecc471886f0f3601bc06384a11d720fc4a4481eb29560574a89c00300f152260328185002e062c1df94891cad52ae3b0875f040e52ac05480af00b211daa55cec309121d843af875d08fa373404e8c2d0b1e12e299ec56302fa021c0ad951f1027544c3c7415b8eb21d747618e6f09120244a2382052a220614a8e402582b2056c99e80251026099ca0f8eaa9027385c04387590eba507c7558349057252ac1a994651d1639d406b824127524eac44e848310261b349afc6d304e9009601280870eb61d64a8b8093093a114c22b845906ba54cc11f82671d4a4d7ca7955338eb2545c049875b2a631274a97c4570056033aa8bc0250ac64cf40ac80870eba53ec7518ec304ce0d2424482b927f20d4ca328e831cde534612093aa804b158c3ad87590eba0c24a8b8029004a00ac06480cb040a534299ec15b02b21d74037933d283e3aac133834905a6397c133875d06920ae40328ed101b2503ca968ec6a81f3b4404384852a5e503c73a552f9da2121404394152a530d4c745541f810e1d643ae83091cea0244a2382612a3e081472f8ec7030a063c1278e4700823b44032875901b212149a280c30bf21ed436888e509421e2ca0f8ebca67b01bca8b952929e6099c2b18159010e4cf4a92952d812654ae24e80ceaa4b3b0c2449524a67b54a403795170ac6056499e94f10912547c761552982b2158c037951709264cf4043875b0eb25494049849d08a6115c22c835d2a5208fc13395151d4954a604381590ac6124ca928093093a549e03780ceaa4b01943ae8ea31d86099c06c834905720b4c72b940f8492503a99ec06f267a024c24e951f1cd2548e13380cea67b021c3ac875d1cde3a8c761809104be511c10080d91cae081c99e952186a63a0aa8bc56302b2021c3ac875d0612545ca788091288e098410281852a3a547e3ae80910eb2098410280370eb6127422b551d80ca1d6475c8ec31cae128406c8489049e546e36895198bf24d12a8bc30902b2544e2498563010e1d6c3ac951101261274229845708b20d74a899515019e0984738551180ca1d643ae8e6f1d860244a23826101b25442a8ac08726bf03641f8935eaa2708fc0675511840a0fc472b818f049e390c99ac0c300824cd2a87d4651ce15436a4a8ebaaa173b842848e1aaa13142461a55079d5654169f68ea2aa03386ca808eaeaa07383c7368ea12a03038c1848160a9ff001c03c54fd9c1a3844a6594dca9271de4a4947bd8f7a030aa66c3090eb21d74a6654fb9c2e158c70854f99dc2158c99654f79c36124470854f591ba1e32a77d49129dd4cb63ad8759265953ce3ad87591d423aac96c85631d4553c63c785631ce953be734824d1d5d536e22b94db06ce3a7aa76c509022951169c7875b0eba53b4622816101c65112a76d4770612381c73a87790a121682a75c779068153a622c8452a9cf116425c54e58bf2077415c833aa9c700840ec4c3b8e1a162c38183b30a661d6c3ae8c451876158ca70c5091c21537ea188a831c6d5376336843ca923092ca4854db8f6e2374428835d006e01941f59489077d536671494d780860fac03c54d589f6534e0718114a9a3115c73754cfa81221caa66c66d0eea3172a4ac7592929532e1258309002a005c0b0843503e14f1e03293c6a9934b6476354c78a1250029e7d3cf1d82123476554c58f66030aa61d497048a39a2a60d38f1c4252fe0c59344a74b1d6c3ac848f09264e929acd3590f6552f62478ec2a977030c99bd33704e93a36746860d1d0152e6a5c825104a63942a5cce63049e3aba6e1cdc31d8d52be3cd94aea9171804a4554b78c023962a5ac77906120cf2a59c66d18814d169a281caa7db19b49f654b1839e4b4c13a54af87b60f8c03d54ad91ce235646a86f6a9574fe475554a983160c2410381eaa94f164458154a580ca528e0208076a9430c2419d549fa812203a9c3d38700fd527627d85a6a93717e436854999cf2518c72454978496090473e54958c421b42a49c66d1d8d52461298e78a91f39a415e8e66a91b3a8c15e8e94a9170fac1df54898bf207629a7c065275222743fb81c9002600149a753a980ca) (q (ReplayFast.packedGroup 6 0x3b04997939b1daa29ae03283f114d54e6e3ae8ac094d7024c3ad87590b2e163c1de84b906ba116422a40a5804a029453594651cd229be1a9800894d700940528eaf1026024c997817d010e1d6c3ac939b14d6033411f825f04aa115ca798e511cfa0d9c30080d729563a7a535d39b004a0294757881326ca29aca5c824704a20d4c7264a6b8eb61d64049875d040a00dc22a84590402081c38192d90e1618bc997817d010e01943af80c30f66238c3d3886f2a4a5484a3886ed14de163c53593d3097a39643008eba94d71d6435386a927aa05545354eaf82d23aba9cdc0a50eb21d6c40992d9004a4cbc0be808700ca39e47258e6904a250449b293cd273550460128e791c960944a78881301261d6c3ac80cd08a6115c22c835d2a294e6e3f982510eba0d2415c9410814b204c049875b0eb20294066823f08a6115c22c835d27365194a9e539b814a033411f953f04aa550c06b939aaa87009438187590eb6204c96c870b0c5e024c22b8367265e05f4043806501861ecc471879b2a821de4537c75f0eb21d743768a6f02aa317462b86a518c129be3ac8a6eaa83019476094d71d6d54fe40980930eb61d6405280cd08ae0d742298459047e54f6a789515aa2a39c2052c02526ca54e4052553ba8ca524419e5539a8ca39c4997808702fa0194a4880c30f76227446687b9119620ec73c8779281e17e403881dd05720cfaa07c6d90d694d9606b80d101b239c474294711ba10296012833329721c0c3ac875b10264b64385862f01264cbc0be808700ca1d7c3ae80c30f66238c3d393650ef2503c1008205040e00dc22a8459014a055462e8c570d4a318437694712a42549601e80a2814b1164103806501861ecc47187a70e061c2c317875f0eb20294a9094710dda29be53a8a710d4a29baa90cdd11b7e372c1f894af8c024f1aa07c779004a4cbc043817d066652e403280c30f76227446694f11c96180435a86d91ce14d9604980870eb61d643ae8e79040208141038037031e1154724845926ca01040518dd6a6b304c416d4813804a158c765932f02fa021c0328ec301b2204c11f80c30f72232c41d940f1cde4d64751826304b2395c3c48e82a81f4cbc043817d1d860364032823f01861ecc471880b1d9609547418eb58dba09d2409c5631d8603640128ecb265e05f404380650eba204ca578e6f049a030c3db87b911ba232c3e687f310763ad403895211d460d2415c940eaa433b2c3ae83090ef225fc0674eb5849a1d7472b8eb51d460d2415c94b4a95f01943ac875d0122511c1028e57005200dc0c2818f04a2390c06180410f664d1447185f9295e4fda409c5631d8603640128ecb265e05f404380650eba12941d988131cde093406187b70f72237446587cd0fe620ec9ac94f306920ae4a5a940f1cad52d6032933ea6b3158c7658eb582fa0934a5a4813818e00942b18ecb265e05f404380650eb21d74a2382051cae063c1288e43018601049ac40258eb61d64409802501264b6424e845308ae3af422c835d06ce3ad402183eb1da2021c03280d9090e4a8c11f82671d5605eca1e52a3890e03643ac86cd0da21b4c2fc84bb254654ca012c8131d8e021c03287591da203642428025019a08fc12d826504ce09847458e5f1d5639d40c5817b26794cae99587b2804b204c76880d900ca1d643ae80250d9a1b4ca908e752a4a02f40bd8e7b1d560d241a982b905a63a2c72f953784ea4b4c99f55258eb21b442fc88131d8e121406c808700ca1d74a9a8eab06925494a988ebd292a397c12494beaa63121403283632a6154d63ac86d10bf2121406c808700ca092c06187b50f6e239446e87d70ffa21443f994cb2a663af4a4a93b71cbd54ce032953187e20efaa90c7590eba02440abc2050052033a012c8131d8e3b4424280d900ca1d643ae80c709423af41b183f12a423aac1a482b902ae39d401280bd1cf60b4c72f83531d1654be99f87ef0f2a54b647185f9101652269af86c8804b1d741a483f110263b1c1b1848501b2009404380650eb254941df85f90d921b4ca4482412a51522624280c30f661ed447188e510de1ff4a44552585723b1c24280d9010e0194428885311ba232c3db87cf0186092472f940f85a6516ca7d41578eba0d2415c8ed101b2021c0328759288e081472f8185031e391c020807b0f36238c3c3801902ae503aa90c81309423af41f88363018e121406c8025010e01943ac817b26ae39d412580c30f661ed43db88e311ca237443787fd10a20efc2fc86c90da6522625d84590862116c22e81ef1d6a37549edc20727b54d5e03287590eba511c1028e5f031e093c99a8e46986f019424993cd00ca21443f983bf07d64edc7294813986e099c11f80cd018a158c3ad8759102653cc7518ea508a6115c22c835d2a29204e61b826504b608fc06680c50ac605f404380650eb61d64409935725b2114c22b845906ba0d9ca4485f90d8e1b4ca908e851d763acc06b849300860faca1e552182fa021c03280d9091254540618eb10f660ff4471951790de12eaa44c17d010e52247428ebb1d66035c24994ab87d64f1aa44c17d010e019406c84892a2a52fc72a535780ca1d647618e831cae0364244818b267b030c9a287b30bf24cae47186c710164d7a409cc3704c203242b1817d102530de3ad8759186e4cac049952ea657) (ReplayFast.packedGroup 6 0xdc0c2818f039607242fc82c32622380c1f18c56a9070194a4181191c11390604887b311c6202c3cd87590eba3a04a4582070406063ca528e40a917094c13886dd1d754c56048875b0eb21d741008207262a1ecc471880b04a609b4740547184a6021c0bd806501861edc46e87f30f66238c3cd83b31c86395c9fb81cb000a01da721c08700ca030c3db88dd10a21d6c1b1842f1c8603342d684fb077a0fc472c4e4381221ecc471879b00ca1d643ae8205031e528c71c442f86c6024403280c30f6e2374428875b0eb21d7430083c509f616b40668205030a4d120a9c091010e019406180250eb21d7412a94630db208041028207030a054c6dd842f1d7136ee3ad9314885f1ed4472878b0f66238c3d3808700ca39046e58041085d054e043806501861ed4472878b0f66238c3d38dbb00822aec72b8dbf06c6054a55dc065157536ee3da88e50f161ecc47187a7010e01947218dbb06c600f40a9c153013d4f06129808702f6019406187b711ba21443ad8e6f1c9651c473693b3093e4f0470354718c0254c47385369804a166476593691cf20244a238e63066652e40bd808700ca1d6c06187b30f6e238c46e879b10a2392476093b3093e386c9e0c5ad01c60b0c27d94009c930d8c991809100ca1d6c3ac875d077a01ec27d803d008216b46eb8e49019a4f029e6c7b311c61e6ca529498a7430b0c9a74e7f9cfe3ae49b2c4851d7539fe24684871d852ae6122824f1c9929be3af875904c21b34368860d0de11b6e03287590eba3954736809104c208140c281ca8b331d6c9d340a581c60b0ca0040258eb61c2c38187590eba00940528ee10b324b6475e86db14de0d047558e7f02b20d4c0048e5f0c5e180455c4e7f9dc2093424a808700ca1d7406187b711ba1f3473f8e5f04c60d2415c82d328b6385a73fc24d092a021c032818b157718049a2434194de021c0bd83091dc2093455d87590eb64b6475e849506823a2c9e38ed1186f1d7c3ac875d0dba1bb463086ab18b10d063ac875b25b22aec7708ebd092a093403280c30f66238c3cd87b711ba214461b80710f72232c41d87b511ca1ff443782571da239fca9985f903b207740c282b903e21aac1a04e7f849a024c3ad875906ba005c22a81f108b254ec35384ba986f3b8475e849500ca397c3008e7e8db700940528ee10eb21d6c2cc92d91d7a125404980871cea511c72f82510c024d9436d8eab02f630da9b2c0a51cea035c9b282551d1530de55d87590eb64b649e38ebc95771d643ad92d91d7a0fc47684599814a1664537c0d91da1204e72f8ee10e161c0c3ac875d1d7a18bc3c4c60118a51b6612a94708b3300940528ee11d8e1244043814f00ca1d7436c8eab0db639d4126866d0b32397c131834905720b4c9c593a129f5166601280a51dc21b6c73a8087029e1d643ae83531d162c9c3c4859915751b6e03287590eba0244a23825f2666397c1028349040e09440c282b903921fbc471880b04da54a236cc025014a3b8436c9465299a39d236cc025014a3b84248808702f6019412980c30f6a23943fe8e5f0db239d43368309031607c236cc0a5004a3b84248808702f6019412980c30db23a2c36d825329751b6604887b511ca1e2c3d988e30f4e029404380650eb21d7412a9471040208146ea8207030a00f4217d525013e10bc0a9c153003102960128813014a30dc9e686d901b229bc75246d9814a00944098c37279a3abc126932f02fa021c03280c30f661edc3dd88e311ba22744378851119a1b640048e7d29e63a94535ca6b0dba4f4c35946d9804a4cbc0528813279a1b6475753ffa8b6384a9e9c09300ca1d6c3ac83f127361a949e9539b87e2024c032875b0eb24e6a36cc08702fa093436c93f586a63a9236cc7590eb64b64a08806501861ecc471886f0f6e237442880930eb61d641f886d927a712fc25d858d08b20ef41ae8454a73754cc1e1835d0b1a539c22a4c57808201ea61bc0a5102600949e98c57186e035c06c8ea504b23a1261bc025102602949e98c571d5e024c3ad8759019a115c1b3835d047e4b64997817d010e019406187b30f6e238c46e879b10a24e6c12c9515186e1804a6b8e52a7370094757806529e63944a458e9e98af024c3ad8759019a115c1b3835d047e1c0c96c870b0c5e4cbc0be808700ca1d74184939b018603649ff8ed50ef252dc62b539b8eba4e6c3bc8ac0a7371edc46e8851265e01947608eb727360fac2cb83bca7a74f4c9fa940f81ae036475283531d094fd6052802527a63abc12687590eb6204c96c932f02fa021c03280c30f661edc47188dd10de1fcca0795152a4252ac997808702fa3abc126806501861edc46e88510f66238c43793f50c021b64a8e53f58ebe1bb4757824d010e01943ac8e4d0dba4fd46bd55218fe6214453594aaaa2b3abc72a87891d01503e012932f010e05f405293d31d5e093403280c30f6e23743f988510f66238c43787590eb6204c96c95212a7a021c0be824d00ca030ca079514aa7b1d643ad92d914d65042a90d4ab1d75503ea079410aa2b0d4c728540f8f762274466824d0c02503aa55c24d00ca1d7472c8ea5031618041a482b903a150461a98ea0a7a7009440980a5279b05f40438309279a1de49cd53cda79a036476a53cd84964cbc03280c30f661edc47188dd10de21443ac875b25b2)))) (q (q (ReplayFast.packedGroup 6 0x4cc03c8429000630746468591283d1ec624e817b019a031c1f88487010e01943ac875d281e030c125824f2a22392c1b186d904020ef46df820710ae11743d89524a81f01943da87b711ca23743eb885104d20ef276fcedf0bfe397c2848e049dbf3b7c2848e1884d305ec0128087002a0d8c0b083092a210096134940f0049308e3af86ed0e161c0c3ac8c231d012c8e36e8b22a823030c70581149d1b01943af87590eba099c1a486cd0da20ae436986f10bf218c43068e8d296239529eac079000e0ef29e4c75f0eb253520a9c35d06c6317476140258eb600940a985a8a6470b4c1a44b1b892a0ecc3ad85ad09f6019458d835d06c631749fb9323078531763ad875918b3024c22b4b1b892a1d6c2d684fb00ca52dc1e2415384d2009438587030ebe1d6424f84a31d5e054c750954316363a04376800918471b743178b23963a2c8c3558b2a963709a4012849f2822054e134802509463abc24f870b0e061d7c3ac81531d4a308c37680091cb218bc3008b1b163a1a9c5904c2384d24fd40a9c269004a128c757849b0906021c032875f0eb21d741f88153049a308c3768c5d00123a8c73e866d0dba31646bd815901861ecc471886f1adb1dfc25f4c5d804a128c3af8c230dda09a47578153049a0fc424d849f0906021c0a780650e161c0c3ac875d0c5e35b433693990186056462a8c5d0d5231626b6c0651d064fdc6b653998f6e23744288c5b87e201949cc4c2384d2009424d93d5279209a401284a31d5e054c12683f1093e0334043875f0eb21d743368c5d1846522c62986a918b21ba432e8c5aa9171d743ac83f118461c2c38185f90c4a54c4329884f04fe239410387fd03dd4f26012849b04d24f249eac3531d454f26241808704d200942518eaf02a60934032815901861edc46e885107e24e663ad83632915054e01284a304d2054c9cc9465001239a29ccc02509461d7c0a986ed07e209a4757849b093e120c06680c7029e1c2c38187590eba18bc6158201040e390c0ac8c550c0230dc7264c558eba4f5462a4e43985a021c0328e4327323a0a616c24704a23932615c06500ea399472586012791054e134815328ca55220a9c269004a128c757849b093e0334063870b0e0618bc0a98c2b1852552c13483531b8d30a63b0875f012a117423e8c2898571d643ae8e6f27ee08049ea827d18a930a63ac875d185630b43558c2882a709a40128483010e05640aa954726d2054caa5c6d92a930d4c734415384d200942518eaf0936120c6e081531b7d551e134802509463abc24d84831cde395c0a9c25102a54da601e836308ba02843d588dd10a24da2aa2c2c30cda2f1aaa1c49f1d7509a6012875b04d216a2a9ec07104ae033a134c025093609a2a8acdd10db239c29b1ce790db2375a759c70b0e061d64a8a426984d2036406880d7004a52747618e851ba21b64a668e7084d300943ad936304d104ae049875b0eb2126c22b836706ba092c04380651cb23acc0c5804307d601ec3cd88e30f0e1fbc00c933f01c2038c15d8df51c2604ac74c54e787fa12e2a4ac265292909a601282691c831d6c24185a89c071c2c381875904b61b343688dbb29cd09a6701824b02f6009404380650eb6030c3db88dd0f9a09a4a9e94cd1d724ecc24f8e411c2154f6134953caa7f1d6c2d455218eb653942d684fb00ca534ca90553d8eb60094a7285a8aa774fbc709552980ca5462a90cec12766386a052c17b010e0292a8dc0650eb2546aa72c49f09463b02134c0250eb609a42d4532387e23b0a134ce03049609a4a66932306123b0c1f880cd00e2021c0bd806501861ee4465883b0f6e237442887b311c61e6ca5f94d7a9ca54caa5fc06529fd4c8e13483b31c06092c043817b00ca533472b93f7297d09a6012875f0eb2535c13493231d96128ca6ac2650d9a1b4430786f0a647380c125808702f6019406187b711ba21443da88e50ffa1f5c012875b2996548406682650b5a13ec99183bc84d3535c701824b010e05ec03280c30f6e23743f987b311c6202c012875904d23b2c72b8e8309464edc9afc5f926be1b1a134ce030496021c0bd806501861edc46e88510f6a23943fe87d70f66238c40581e1066600943ad875929964da4a4e94d50b5a09a427d83c50bf21b1c36982751d09535e012875b29ae095ca9093a71d955486701824b010e05ec03280c30f6e237442887b511ca1ff43eb802529964da4a6a54d78766009438587030eb2535c76584a32a2b096c36686d129cf1b9431554d79c06092c043817b00ca030c3db88dd10a21ed447287fd0fae0094a65936929aa096c76a54d580ca1d6c3ac949d0b5a13ec1e285f90da23b52a4ec4a31da94da6032875b2939380e01293691c0552eea2e80a2a957121c73853698eb64d8a701d3691c06122c2488ec29c074da4129817b004a021c032875b01861edc46e88510f9a380ca328e6f294639b49d9849f1c82381aa51c36328ca01943ad8e71293b0fc4a45d49d077951c6354833e9c074da4129817b004a4f040a99471004a05ec129808700ca030c3db88dd0f9a380c98ac0650eb639549d9849f1c0a3906a6a85ac9c070244129806501861edc46e87cd0f66238c40583330eb61d643ae9315019203342d684fb1c824ecc28a94831c064c46101820704d9380e3db88dd0fe61ecc471879b00ca) (ReplayFast.packedGroup 6 0x3b4476a8779188a0c247389463294a39129e6c0250eb61d7477093cd1d9f0c243bb8c449c8303340bd85a1010e019424e84a11d863b4472c8ebb06c6093c06187b711ba21443d893b5077e384c1fa81331d9d1ec63ac85f90bfe1b243728ed28b43168472087b11ca216843ad85a9004a021c24f84a309363a847578ea30c020d8ca9893d5109e4d66472885c8f6316843d88483090e122c2428e0326591ec62d0875b0f6216a2758c09308a5316e18489788f6305ec2d0808700ca127c251849b2972030c3db88dd10a21ec472a8c5b1cad1ec6043817b00ca030c3da88e510ba1ff43d988e30f4e126c24f80cd018e00943ac875d0f620fc4a728eb91d6210ec21b866d000e4d623d8c08702f6019406187b511ca21743fe87b311c61e6c251849f093600943d88eb91d62522ea5f84368f63021c0bd806501861ed447287d70f66238c3cd80252a9a021c0bd8065018652bc9e645a1804a021c032875b0eb21ec42d0950129163aac7288ea102fa01cc96c8ea32a1652e475780c30f661ed43db88e311ca23743cd885d0f9a4f541ae8015297e0f8c20383d91d5213ec28d81151c19542e3ac825b0d9a1b4437293ed0bf23ab4734840904925112a80c75b0eb212242428dc2a91716843d880250eb61d74aa494b913ba01cca458e5f1cc61de462289df0612392c12a80cea9171d643ad92d9010e05ec03280c30f6a239442e80250eba522c203950b2a220c24622954702f6021c01287b511ca1f5ca8081331db954463dc88cb11321ed4472885d02f6009404395112799542e1f18073010e05ec032835d002e54641ed548b8f6a23943eb87b311c61e6c0bd8025010e0194a45950b2a9b0c24a89d51302c1551ea6e9546aa171d643ad92d900e61ee446588990f6a239442e817b004a021c9e6950b0ef2167464685af2a961e3c7398437081e116c73549dd8eb61d7475e8ec10ef231144ee83091cda552e12a93ecaa9305ec012808700ca1d6c3ac875d1d66096c36686d100e61b4c37285f927da552472f8e611c96102412583090186311460e87b3079e238c61a886f0b2212faaa4c17b004a021c3ad875d049e51142048e7729530c244bc80cea88b019406187b311c61e6c03d800526894fb604880ce8b431ec4012808700ca1d6c3ac80c7019a120c2d08eab1d4205f496c84a11d4652e475780c30f661ed447188e50f4e21749ea8007288a4fb473454458eb21d7436c82011b8e081c22e80a2a7ab537421b8e6908ba1b646e345a189061ec4012808700ca1d6c3ac875d02f64f54a5c80c30f6a1ee447288cb10ba2264a2292d9295252c42d095110612537462295478ef23b1aa88c7610eb61d7ca8587790b3a12ac21b8cc30f1e1b6423e550b9d8e39d421b86d908ba37522d0c7b100ca00949ea8483010e05eca5c80c3296251143dc88cb1132542ca54840707c61edc46e87f301960d7400b85a109f60f742fc81ca8b4305ec24180a50b42385c0998ed8a9631ed447287fd0fae05ec043932d279a532ca58550b82f6120c72f94d51cc552a63ac875b25b21ee446588990f6a239442e817b09060094a4594b1295253563bc94b78b661672a54c17b090603340638025010e52a2a58c7b511ca217424180c7004a021c996843708b2116c22e8eb71bae016405554a9a6ae3b1ca6e8e748b431de42d0548b8f66238c3cd94bea88b00943ad8ebd1d821de458153d582f6120c06680c7010e1d643ae849d09423ae472a824f01861ecc3da88e311ca1e9c3eb87fd10ba3ac421b800729964d6673686d90402372c10380a29d63093c063808708b2116c22e8eb11b961b6402c8e6d295202b23d8c025010e01943ad870b0e061d641d9848707e21ec475994b90c5e4d647558e511d5e05f430080c31a7634dc3d987b70d4e238c46e886f10a212fc2c893d4a6b30ecc3d88eb329720fc42438025010e053c032875b0e1e1c0c3ac817b01861ed43db87b911ca237446587d710a222649ea84fb2916024c22b802b006a033c12a944526b20492a45c7b711ba21443da88e510ba1c0c1d9870b0c5e121c0128087291654cca5893f70c0210dca6e845d1b7f392c36c8dbea9631edc46e8851090e009438183b30e1618bca4595330f6a239442e83f1010e1d6c3ae8ee11d96398c9e684fd086e17fc1848edd08b63b8c60e841b1d6d522e3ad836307763b1c765941f8ef234ea9eac3b3077a0f0c1ae836318ba4fdc76547b187e2121c1d98025010e01943ad870b0e061d643d88eab1ca205f49ea8eaf297218bc30080c31a7634dc3d987b70d4e238c46e886f10a212fc2c883c2a7ab03342438025010e01943ac849d1d460d8c9ea95310bf217fc36486e51d594f56427885111ca237442e87b7086e030c22e82491cbb371c36c8e688f630fc4243808700ca05ec3d894b901861ecc3db88e311ba1e6c4288e5d27aa049c03c8007007e54cc6ff86011bc54f56043817b00ca030c3dc88cb11321ed447287d7019a031c012814f0eb21d74a22950b26ae081428481851576381272ec7b711ba21443d988e30f360fc4243885780ca4f523d8c17b090e021c03287b110ae030c1278e5f0a1213f470281331cb9215e3d8849d02f603341f884870766009403280750eb61d643ae87b30f6a1edc47188e511ba1e6c43787d710a209a4a9985f90d921b4c37284bf1dbe)) (q (ReplayFast.packedGroup 6 0x1ecc2fc88e30d921e6c40586d300f609c401e803f040e37049988de482a3168412b81510906277460e950d265e054a60ec9dd0906124c0a9c75b0b523b420a8c15102a605ec9fa415382a2168412b9465010e01943ae8153183a0d2415c82d3292654340b493ff1ce1524e04380651ce24f349ffc24d01861edc46e87cd00ca4ffa60ec15302a2168412b9465004a524ca868ea5295e39c43ad875d1839524eaa18c3b1ce24f3475294a727ab1d6c3ae83090ef231129e6ced51877128475d43418eb61d64366892b1875054e1a9815282b7030c9ac87b482a705442d0825728ca021c032834102a653bc0618ea52946021c2d0946504ae05441a08153004a1d6c3ae815b183b0c2462287791da9054e03287590d9a1b443728e710bf23a940a98ed304960fdc9e2434182a21684a32808700ca30749b494ef01863a943da88e510ba05449b485a128ca009404393cd0682126ca4e8c571d854da62518ed0983b054475280250eb61d74767815b82a2543c2d041518b42095c0388025010e1d6c3ae815b183a05ec0bc83531a76383406785ad0a46023404989791d42371c751815126d130761a9815b0b4230749ea9493295e3aac6dd8ea0a95f5194012875b0b52529aa54c4fb00ca39b429194d31c0d529e3ad87590eba3af473a8ee125b20c24a598ec6a9275254a9f8ebca7ab168460e9465004a1d6c3ac93d5292639a47578ea125b254129eac15b0b42095ca328071004a1d6c3ae94951d4252a47364c1d82b61684a32808700ca1d6c9ea8c1d29de030ca5185a91d55528e3da88e510ba1684a32875b0b520d0601280871dc239d41a08c571d8d30761f883b30b42095ca3287590d9a1b94a9f8eab004a01d43ad87590eba39d4a9a8309183a3b1a9eac15b0b42095ca328071004a021c032875b0eb24f54a7780c30f6a239442e94931cd23abc62b8ea30126536aa49c15b0b42095ca328071004a053c3ad875d019e25e44ef877928ed4f560ad85a104ae01c401287610eb61d7c9ea80cf011a024c6e3847d1d46267622e899ca7ab168412b815b0eb21b442fc8071004a021c032875b0eba033c049897913be09a419b80c2983b25e460e845308ae0e24213415b86a6056a62bc36329b930f61de801506c6046c7084a538eb61d746228c3d0b2230d241dc27d0159056e41d815b02f634ec24f8ea082b720ec2d0946502b600943ad875914a639a47508eaf25b2127ca834a538b4251940ad94ef010e019406187b91196226441d80250eb61d7c3ac875d2962535452983091882311433686a70d56310c61f86e90c2a3af424d8eb894a739d424f8e6c9077056c2d09465004a1d6c3ac875d107605ec69d8e691d5e126c751866d18820544529483b8b4251940ad94ef004a021c03280c318ae1ed4472885d10763aac757849b1d460d8c9ea483b8b4251940ad94ef010e019406187b9119620ec3db88dd10a21ed447287d718ae095c0388025279a0c240b0801529ad4f36a328e7509361edc46e885128ca528c7374c5787e2056c2d0825700e2021c03280c30f66238c3cd93cd292617e40ec818d18ae38faa49c0652807030c3db88dd10a21ecc471879b07e253fca9953cd810e019406187b511ca1f5c3d988e30f360fc4012954d0b42095ca9c415b8b425194012875b0eba128c2508d3b02b6380e7508e6d1d9e3af269dc17b02fa3aaa0adc4a30b42519404380651c06030c69d808700ca380c06183f1093a056c1258ea306c61f7c471884d077a142427e8e0d02663aa23efc0652805056e2d09465010e019470180c3004a0fc424e82570eb61d64734815b06c6524c36486d30fbe225c3cd88e3109a4f3244bc06500fd1f7e0438065097e21cc43b886f11ba2104471879f0fbe225c03d859d00060cdc0b0549387e201942fc9531109a238ca01c79b00fd380e1f8849d0946168412b9465004a021c03287590f661ed413488e311ca17e43cd886f0fae1b2436984bf1c063aacaa68e749c0712743db88dd10a20fc401280650eb6380c7208ea306c64f36a5383bc9c8300943ad875d281e0c242c88c449c0712741f880250eb639a4a53940e9a773aac1258e7484d31edc46e88510f6a23943eb95312a6609a47514b1b82d24cbc24a93ee93bb120c243953f2a0116861a985a093a71ecc3db88e311ba1e6c3f9806500ee00140e447938f26030a356c249267d16862d08ea50b4200943ad870f0e061d644e9848313ba380c58d8ebb25b24ecc17194f71daa500c1618bff0d5a2fea58dc4951da92776241875b0eb22c6c9978ee1092a1244a6489dc9637120c3ad87591d664b64a5e8ed093a705ec2d0808700ca274c69d8e032972030c3db88dd10a21f3476a8b1b262a274c2d08d3b02f6021c0328e032972030c3db88dd10a23b5458d875b0b5a13ec2c580a52a7534ee012875b0e161c0c3ac875d018e033424f84a309365274aa18e591d8618bc3008d371a7619b435393c11a7209f410049d38b4239640bd808700ca168472094af2972030c012875b0eb21d744e992d91daa4f341848c41292631129e6ced100e600943ad877913be033c12a8e7093a700943ad870b0e061d7431789dd279a18044e98c3f1a760c243bc954b1ce952be759825b00e64fb472c8e71049e062ca8d4e4182f61684012808700ca1d6c3ae8e412972030c3d988e30f36) (q (ReplayFast.packedGroup 6 0x29bc36885f90db51f7e043806503d209a412280c30f6a239442e87d70f66238c3cd8277004a1d6c3ac875d0d8e1f7c1848c2b02c2310c00a8013095a54a421b94048fbf07a413482770eb21b1c2fc86cd04c2021c03280c30f6e23743f986db0f3e18342048e7684ef021c0328759019a128c2508d3b1caa3a8412780c30f661edc47188dd10161fcc13b85f9291109de72a8065276e1b6a134c6a302a2009404380650eb61d7c3ac875d1cfa3a040bd92d9094229bc74194951cca519c7268ab9031631046229529018619bc3638c3f0f6a1bc439388e50c62180c3eb88b102c2239c07380e511a907a60a880250eb61c2c381875f0eb20ecc13486ed03d2002474e862f1a0a34e4726860127c634da0f4c1e90eb609dc13487df28ca53bc01281510ebe1bb442681e907e2021c032875b0eb2030c3d987b511c62394437885d1ada3abc73486dd18ae276425d94e91d4535b613487df28ca53bc043806501861ed447287d70f66238c3cd802502a21d7c376884d03d20fc46b68309185535b63ad8e790dba350c3bc85a91ce91f7e0a8875f04d21bb41d98025010e01943858703297218bc3ef80c302f63abc6828e7c8fbf0fc43d988e30fbd341636e8d3884d307a41f88151004a1d6c3af875904d2099c36686d10de2194c3288c8d0ef6322a134c15103d24f243ad826904ef16a469d426987e20544043806504d2525c9c3426982a209dc1348ab904863942134c27703d20fc404380650eb2030c3cf951f04c2526c134479f810e019406187b311c6202c3ac8e4b26be511213bc1511cfa3994a8f82610b324cbc74541e982a200943ad875f0eb209dca3281e900121bb4426879f02f634ec7578e6909361b7461ecea30cda34f23cfc02502a209dca3281e900121d7c376884d29de0fc404380650eb6030c3d987b50f6e238c47288dd0f3621bc3eb88510f3e30ac1848eaf0dba35b46a14c2b804a021c0329512909b1d6c3ac875d28ce3a3c6208c450d4e310a3cfc75f0dda1d6c3ac8e691cca39e436e8d431a7a1de43558e752a62126c73741e984ee03343ae84a303d234ec9918e7a83d31274251827728ca03341f883b302a20094032875b0e061d643ae870d109a0d2415c82d30a6630ac3cf82411c1234140f48c348f3f0fc40a8808700ca030c3db88dd10a21f3461e8e090f3e4eac70b479f8f3e5382704ce8b0a123822615c3b31cea39bc7038363270a14243e994730779213624e84a304ee033406580c707e2054404380650ebe1d64615949701861ecc13488e30bf221bc36494e30da61bc425f84bb08b22134763845d01563752426c7b711ba21441f8802500ca1d6c2d78e411d523a8c1b1845b077a213474f4c2b893a128c13b9465019a0fc40a88025010e01943ad875f0eb239a473a8e651cde09141b180c30f661ed4134940f11c623942fc84fd10de21743648e73086e1b4c378845b097e39ac426c5910836323213bc3f107660544012870b0e061d7c13b86ed0c5e2aec426817b1d5e34e436e8c2b1cf934e63ad87591a8634f43558d389857019472693570c021e52426c15104ee2aec3af86ed019a009404380650eb61d74061884d0f6e23743f98c2b06923a7415c94131c9a30b636e8afe9857054413b8abb109a0784043806501860ecc381870b0c5e1d7c37683f1185a30ac72f8e511cc6126c184939927ee3152616c1e102a22aec0128c2b1ca24f547314c2b810e019406187b511ca1f5c3d988e30f3600940a7944500f618040018eaf28ee058255dd4b9185a3a72426c75f0ec605443ac80cd018e1d740a783f104ee2aec1008205031e08f410380370766021c03280c30f661edc47188dd0f3621bc428884d185612947218e491d9530ae1f883b30eb61d6422a845908de12ec36e954095770ecc381870b0c5e1d7c3768c2b1cf121367268e3d1d1e061c55d4277819a0fc40a880650eb21d742518277017a05f469d8e5f1d160d2415c85a12a5e39d22d0c0cd018e1d643ae820504020614103937684ef128c0668151010e01943ae85a106920ae413b8e5f1d16090c061940d275909de0a8827703c22134a108de984923932426c277019a1d742d08349057212740a8808700ca030c3db88dd0fe64d5c3cf94b51cad1e7e043806501861edc46e88510f6a239442e83f1004a0d8ca98843d077a17e427d941d03ce294a13bc75d019a168424e80c707e2054404380650eb24cd41028201030a063c10393ad1bd2090c72b8e39008201ec3cd879f11c62374426880f2a6209dc744c5f9284d37a60668151010e01947418e3d06c6010403d879b11c621343c383bd0032142427e80e11c123a240968de8a75b1d6406680c70eba0fc499a8201040e019406187b711ba1fcc99c9357819a1d741a482b9018e4eb4726533580ca1d647328e4b0486030ca22952d0f65168625180cd018e0fc401280870eb61d742d08eab26ae39d460ec3091569168624e80cd018e0fc40a8808700ca1d643ae8c1d0b4208140c7932f1ca239f471f824326694cbe1f88151010e01943ac8ab901861ecc13488e30bf221bc36486d31b8316cc25f4c1d893a033406383f102a2021c0328759292e030c3d9826911c617e443786c90da612fc25d8e4108b23a8c73e845d08b64e4c6e393db1d3d16860668151010e01943ac8e651cd2392c12280c3288a) (ReplayFast.packedGroup 6 0x2c605888e682570194a9b40b182a202c40f4812b0fae1d6424180bf004a021c3ad875d1d0a4f2472c941b156a079c57e47d78fae3a12095c8e70fbe07a424180b102a200943ad870f0e061d643ae8ea527920c2472c812b1d764b64761848f2a764fbc16182e3178504ae0a881e909064f24058848d09263b0c0958ed08fbf1f7c47349d98eb61d646e148e783d202c43ad87591daa1254248885d9d764b6476147df83d2054413494ab0f1e123c2cc8e7484d3120ca8f8a6f1cfd07a60a8802503d209a43ef816900122aec42e806500ea1d6c38587030eb21d7455a8b0315fa1aac0f3866d0d4e2bec9ef92d90c5d217613481e901621f5a2d0c0650b411f5e738825f0fad1f7e13481e9016205443ae826706921f7c120885d0572021c72c82d32792384c61d936901c605e4a63485d83d21f7c12082690eba099c1a482b90162021c0328759267e1fdc3f7889d11c61eec40580c304ea05f436993690d991f7e134826703d202c43ebc75d06920ae403287591ce20244a239333040a3964103818504864dda13bc4fb0b5909a60588277010e01940f4815104d25194a6180c30f6a23943fe87d72a1e3a940588025010e1d6c3ae830912f2058400980e103d6081c10582091bea3744722805b015109a60588277010e019413494b901861ecc3da88e311ca1e6c3eb87df1d4a02c413b8087004a0c240b08003109b019403b47df816239640588277010e019413494b903d20544012875b0ebe1d6473886ed1daa1e7c2fc93eb1a711e7e04880c30f66238c40587590eba4d140c293108db7080c103939284ef05ec752426984d202c4012875b0eba3074752426983d202c43ac875d1cb239c4752824f01220984100817b109907a605881511d0902c64ee80b081cf0c241618bc281cb1d6c3ac939481630544012875b0ebe039437680b100123a7461681e902a2039405880091d3a308c55d8087029e019472680e7018605f49cb93b31d15039e03287590eba1edc46e87f301ce3994048825f040a0d240c282b90391039e3ac875b25b23a0c012866d15f902c60a8875f01ca1bb40f48025010e01943ad875d04d2239c058946529de30ac0bd80c30f6e23743e680e70dba167462194a7061252a42d640e781ca02c4a3294ef010e019401281e902a21d7c3768269185605ec06187b511ca21743fe87d70f66238c3cd814f0eb61d7436d40b191ce09a40a8875f01ca1bb40f480250eb609dc058817b02f2039c69d40b181ca52e413481510ebe1bb40f48025010e01943ac875d01623abc7288c2b0dba341404885f927264d14103929c81630394a5c808700ca030c3d988e3101609a475a879f01220394a5c808700ca030c3d988e30f3600940f481510ebe1bb4134827700e6239c9968e63016201ec1f1840707fa3b7475b836507b213ec28d80a51c3502c6043806501861ed4472885d004a00ec003803d086e1f7c6eb8459040e02c23cfc0e52972021c03280c30f6e23743e687b511ca21743fe87d70eb21d6c01281e902a21d7c376826904ee4b64473879f0b5a4c54a9093c10a4613ec05294fc91cf09a40a8875f01ca1bb40f4802511ce5194a778c2b02f62762615c75b0eb23abc7508e690dba4b6461e49d9810e019406187b9119622643da88e510ba1ff43eb87b311c61e6ca3281510ebe039437681e9004a053c3ad875d13b2127ca5394d50db527663ad875d1d8239b436e83091885239e13481510ebe039437681e9004a09dc24f8d3b0eb21d6c01281e901ca05443af86ed04d209dc96c94b9019a031c04380650eba239c7578ea30dba34f49c9866d040e080473448e7804a07a407281510ebe1bb413b849f019a031c3ac875d0f3e0804426c2070fbf021c03293388f3f021c03280c30f6a239442e87fd0fae1ecc471879b02a21d7c07286ed03d200940a7875b0eba529c2ce86dba65a39e4a3b94cb1856310c25684368b3b1d6c36e87791a8509de38587031d8218bc682426982a21d7c07286ed03d2009404380650eb61d6473e8e811d1e21340bd92d904a60244a238e83018639343db88dd0f9a09dc36d8e8b0ef209a42ce46db8eb616b429184fb290516760bd808700ca094c06187bb113a23343dc88cb11321ed4472885d0f66238c3cd80250ef2167435a84b1095e522a13bc1510122511c726825302f6009404380650eb61d643ae80cd093e081474581850ef24d14134cd3f0d4a350a072c1e902a2021c0a7875d01ca099c1a482b904d209dca3293c905a6128c250938b1c1e5344736427782a209a413b8e8d2842090c5378e5484ef1d7413383490572021c03284a30942395475e824302fa5054061940d1cd909a674084a114de52547468de91cc903960f48151004a1d6c3ae80e528ca4f2425184a11c0503960f482690eb609dc072817b02f234ec75080e7a59e3832072c1e904d209dc0a8808700ca1d640728ea11ca229bc1218e69031654a436886c7018a1b4c9c98207041608246e393671c7d03960f482690d460544012808700ca1d6c3af87590eba091406187b511ca1f5c3ef86f10c621b6c1848c41188a058400980e701ca1e7c61f85bd0e4e180c46ad4ad11611e7e30695291ca91b6e0a8875f0fbe1bc4043806503d209a412280c30f6e23743f982770db639b43cf80730c1a0f8c1fe83db06ca39aa36dc75904c2))))) (q (q (q (ReplayFast.packedGroup 6 0x19b442e4c2b819651944bb933b0eb61d74063816d00660374541848328860ae46118ed11c2639c42848afb811250024bbc0251c5d1f7e0128797150607a406680c7066e1d6c3ac875d297225dc717933b02da00cc06e820527fa308c3ef4a83819a031c01294310eb61d643ae949d093638bc761816d0cda00cc1028e7092ef1c0c19b870b076618bc3cb80250e1a3b547178e591da2180499d87791c2614cc2848d1c8f2f120c06680cb018e0cdc01280650eb61d643ae80d90f2e25dc0f48afb28ca5244541933b02da00cc06e80eb03b230ac21692d90f1e383c04480c328861edc15c9380985717e4a329491004a07a406c8483286201942528615079a30ac04480c30f661eec471889d0f362334616866d13b23b243bc86d50d6930b606c80651bfe3b8c01f840900f130ae3af86e91cf239d473b87790daa10246564afb804a1e5c4bb81e9066e52e457d4977819a031ca1894e51b76126c4bb866d1d712bee06c8483019a031c032875b0eb21d74541933b02da00cc06e82050fbe10b496c878f1caa383c04482c303811f7e241943100ca1f7c04480c30f6e23743e68c2b0cda395c57d8e109857019470d8afb1cc51f7e24180cd018e01943ef8e4b1c0e022c16180c31c164d22541c0d9090603340638025286201943ad87590eba38ac71b92d9150638b4a3186d90402022c70e8db9040e030c020845d27ba028a3cbc33726861e5a60ec66d1c0d2bee1618112907739e43008e4a8f2f036424180252862019471b82530f2e51949c78a83093607a471980c30ef21ecc3db87b911c62374465886f10a222649e994b68f2f009471b825307e20ecc06c848328621d6c38587030c5e387c30087971506126c7198453283d1e5e01280650db24f446dc4453804a38dc70f860107661c0c385862f04a60364241806503d21294719877913fa030c3d987b711c62374437885127350cde012943b004a307419b8453004a1ec441d875904b61e5c366483b8eb2096c19b86cd1d6601cc97547b18ec21d6c3af808f011a024c6dc847d133a38b23cbc07125d50cde2298c23004a1d6c381875d0e1a031c241849d094612840f4883b0f2e38bc9b48ec3267605b40458e130a6603742848d0b186a0cdc3d8483b804a128c0f484a10906032c0638c2304b601943ad875d12ee38ac044824b267605b40618e0f01ba1edc46e87cd022630ac1618e548f2f009425181e90942127424180c708a6308c12d875b0e061d7438687970fbe38b4763808904964cec0b68e110a6603742848d0b186a1ec619a94008f2f1e5ca328025094607a424180cb018e308c12d80650eb61d743d8933b02da00cc06e81d90bf254c405888530496232c73a8e070f9e53b23d8c79728ca009425181e90906031c611825b0eb2388412581530162116422d845d0bf238a46dc86c900b220ea3cbc025094607a424e8483018e308c12d875b0eba1e5c72b87df1c5a3b1c127808915f51e5e01284a303d2120c063825b0eb61d643ae8797267605b401982050f62092c473c24f1c951ec61b1808b07e2308c12d80650eb202c406185f90f6e1b2446e86e510a23b7c1de4797804a128c0f484831846096c3ac8e1f049e02c42fc85ff0d921b9471a4453804a50ec0128c1d18461ec401284530f2e52549a18e2a8f2f1d6412d8c230f621b442fc88e704960784012943100ca1d843ad875f0eba3acc96c8797011e023470f8e2d08fa1214218897113520ce4a60479798461ec4759807304b6033a229c75904b6308c3d886cd0da61b442fc88e70496022401280650eb6121c1f8953f03d2030c3cb87b30f6e238c46e886f10a2547425d8e331d8e116404784529847009406c8c1da68638ba3d8c025094607a4250849d0906032c06388e70496022412d80650eb61d7406187b711ba1f343d88c2b184638bc9b4933b02da30747094c2b804a01943ad875d1c564cec0b68e0f0066037408982b92885308e01280650eb61d743cb8e2d1d8e4cec0b68e11183b0374a7647b191ce02241258025094607a4241806501861ed4472878b09421274063825b1846307472c87b11d85308e0448025286201943ad875d1c56395475c816d031610d406e80eb003200fc6f84c1d804a128c0f4849d0906031c3ad875d0f2e38b47638e5715f74cec0b68e1101ba0b0ca6348e7804a239ca3293431c412aee9b0879a8faf00943ad87590eba389c734808f0fad239e55d825b004a1d644738eb30da201cc1d985f90c1a4fb43c78e711c9639dc0458485049e10246dd81e92889239e55d825b004a031c24e84a30942239c4bb87df03d2093c3d84abb81a20364a8a47b18116120c12d802500ca030c3db88dd10a21e5c71793690f624cec9da8e1292ef00943ad87590eba38ac3eb8e6c91cf00943ad87590eba387c3eb8e4a8fbf00943ad87590eba38b473787d7a76205b23cbd4310862054a0f4c17f0306385c99d8e3282a7022c1f880650eb202c406185f90f661b2447186d32a2d02c6032808b0f2e54c2012c0b101ae03647428353004905467288eaf0eb61c2c38187590c5e3a843008d36804b009405880d701a203640a8875b0eb21d747428ea51daa545418493d518823b443368ec30936054a0a8c0b101b2034406b80250eb61d747428ea51ba2545412d8309011a25dc06784a309424da4012944114a5) (ReplayFast.packedGroup 6 0x2ee03f806f004a096c05d8eb3019e4ecc0978d8b004a1d6c3ae8a7b18b6367205dc025017604bc6c540bb8946009407480bb025e36aa074c025025e369205dc07f025e158c012875b0eba3b3c6ce407f804a04bc6c9407b80f6092c1248e5080f7239c73440779cae0aec74a402580ee0d4c03d802500fe01da03dd34300ee00943ae826306920b4ca32807b27161f7c1a980e8804b01dc3ad87590eba02ec0498025267605b401a8457019a4fe2012c0bb0126054c03d80b3017a01dc012875b0eb21d7470f8e23066e388412f8349040a0ae401b85a108ad0cde0a980251c46387c3ac875b01764b64715842d00f602fc05980bd00ee019419b816927e24edc3ca83f11c5d0cde03d80b3017a01dc3ac875d04ce12741a486cd05721b4c09540bba68602ea0b5c8cb0f8902ee0a9807b016602f403b802500ca1d643ae8e1f1c4602ec048933304be08141038349030a4de205dc0251c5a01ec05980bd00ee1d643ae87df1c42099c1a482b9025602ec36987f70d9a1b2444e84a10bf2215471795311c5502e62518eb280f701dc05c8c2300f6054c03fc42f001101ee9a180b900fe1d643ad92d900ee0094032870b0e06387c7158e23048601ec0b4862f092a1804a608937282901fe3ac875b25b2024c03b802500ca1c3c381875d04b20d241a782b905be4cec70f8e2b1c5e0fc403f879b11c61fbc9dc824904a23884a8f8e36817302e4a32816b268601dc0128e210482512a0b5d34300ee02e43ae826306920b4c15c9465004a38b43ef938f1c02054c71193ab09061234a4a8e2a82a70d4c03b40b99846054c9a18077017200947168e1f048609247118e2128c61b649998e1d1b72081c7178041294a1174a5d4153a686054c0128e231c5a387c0b584851c5d05ae0128e2d011601dc032875d018650543db87df1c42237413387f327e60d220a9c077004a50c4032870f0e061d7412c8349069e0ae416f933b1c5a387c04589d30186120c4ee843306822c6a074c4a32791039603280c300ca1edc46e87cd263901de012943b02d6009403b80e928ca0cdc21781530eb21d6c96c8093085a009403287030ebe1d743868453265a0394715878f01ae4cec0b68089006a115c22a8483093611640618ebb0dda276429987b30dba16743bc88e31a4a21bc2c684bc88a71b6c9a184528f2f1b7425d4453804a01943ad8e231c024e3c71b80d7092a030c3d987b70f76238c46e889d10de2144466845318ba0d741b38e2907d60ef427d85090b5a38ca36dc02500ca4cec711938f1c6e035c24a80c30f661edc3dd88e311ba22743cd886f10a223342298c5d06ce5362229c0251c6e125471180d70ebe126c71786ed1c6629ac2ce442f893a4f22074c077004a03a40a9c1e909362172074c16b15721d643ad807725b210b401280e901ca38ac72a80d726762b1a074c16b00ee4d0c55c807b085a00940328e371c46387c9f8849501ae53040748c5d06ce38a41f594450f2a003c0e540e9804a38dc24a842d27e2387c3ac875b25b21c0c385862f09361e5c717845313a901ee3ac875b25b20094032849d2a3e317401a8367263638a47118e2b271e010c1f580d700f61e6c47187b30186121c717407782a62a0c217815302d652e49a180251c6e1f7c7118e2d1c56387c045849100ee05fc0f493b31c0101de06b8091004a50c403287590eba030c3d987b711c623743cd87f300ee3804161879303921a940c286da80ef035c012807701d24df46ee407780e602440128065294a01dc70e803b0086063c01c83651c5110be0a9842f150751949a187de94df307470d442f82a605aca5c934307661c0c385862f279e00943af8e370fbe388c7168e1f0c0210bc3768e2f18aa1b7419c8d74885f180404580251c46035c2178e330ef22c823cbc091004a01943ac875d019a08140c29345039607a43ca83f11505054e0b5815327921e5c0a9816b268629ba563d3a11c1d29be55c80250eb6388c7168e2b1c3e035c53785ad0a4638040bf93a094df00947158a6f1c42062c0458e2301ae01943ac81e91c664e94061952926551e5e9a1879690bb00943ad85a903d11f5e01380ce8f2f054c0b580251c5a4f240b580251c461d6c2d480251c3e1e5c1308e2103161234045824501ae01943ac81e926791e5e1b183b3004a50c43ad870b0e061d6436886cd0c56194c71783f1254610c45634337a92e530c732415382d64d0c01284a303d2308c2508483019a031c0328e231c5a38bc71582450116054c058845908b611742fc8e291b7201640568207283905ae012943100ca1d6c3ac875d066e1e5c71394331d5e023c0b6816b006a1f5c044824d0cda3a8c96c84571d42120c24d8c231d4a3aac1f8818128791f5e3cb87d704aa39a23cbc3370f2e2174a3293430fbe024ca9e485d8f2e00943ad87590eba2174615809325b2115c715803502d930ae42e83370f2e4d0c0128e2b0fbe01ccaa549778d4a2caa42ec7970eb616a438183370e160ecc31794b90f2e0094032875b0eb207a442e842d0126115c01a835d06ce4c6c7148e371c664fc41f584950ef20efc4fe885111ba1edc61180c290bb21749a1897690bb0cdc01281e929724d0c06c83b3279e009471b8e1f1c5a180405847df804a537a3cbc337004a50c43ad87590f2e2a0c0f487df28ca524461593cd1ce2)) (q (ReplayFast.packedGroup 6 0x1d84387875f026a0b6c712847d05760cda052c07f0eba01ec3ac809104aa08140148021004a1d7c0528d9d1d5e033c05d83b31b7610cc0b694f31d4a1ba475686d51a7102ee03d81e1014a3974a318e3f008e3944034807f284a3a8c04394b90eba1d640488255040a0614750836301763834071817900321e2c47287b50186035475240bb804a04bc6ce40a5810e01fc3ae807b0eb2024412a82050052008410082070db2518c0f0870f0e061d7c0bd80e7076636ec05d80e9019e0b8c0b684330dd202947648e571d963b0c4ec86d50bfa1de46ba40a58ebe1ba43b0847d02a6054421a80a5058634e472c86d51cc110d60f48c130d561a9460c41519cc60b0c0a84433805200841a0c419010105b61e6808082a31d6c76a936329f211745ed40bb804a02ec6d240e980f602443ae875904aa081401480e7006600843878703026a033c16d81250796020205dc0251b5e12446c880690175039e0bd808700fe01ec387870b0e0618bc07482e302a2395c7088ecb27ee0b0c07341518ebe1d8436c847d0122518c12a87590eba08041038205010e05ec0a887030e1618bc9dd818503c205b419b83411c0a0af40a28e4e86831d7c3b0847d0586384c6db8e0f08ba30a4300833519b10cde36c81e10eb207a41a08dbf066e39620f4c75b0eb207a45fc43418eb2180475d8dcb066f11745f186ab17cd07a6607843117c105b60438e1b1daa4d8ca4c8ec101c605b20a8d3cf27760542074c07f279e4eec3ae807b0eb2024412a8201040e1b64a31812f02a101fe3ae807b0eb2024412a82050db200943b0870f0e061d7c386847d03d2128c250807f1c6638ac7138e2d1b16387c7178db901d211741718e010a660b0c2848bd880ff01ec0f484a109461d7c3b086d908fa1d743ac809104aa08140f080250eb61c0c386807f1b3a3a8c7528e5d1d563a84074845d0ac638342998509196d07a63ae8759012202e612a815680ff021c03f875900f6024412a875d0402081c10286d928c64eec05c8e7f02a203a40f48e571c223ae47618dcd1d8e093c16180e30a120354a0041e98e1a02e438185330e1e0b8c9dd80870ebe1d8436c847d0eba1d640488255040a061401480210402081ca3181e10eb61c2c0a980e303d2158c13e86c9010218ac19b813b083e0b0c6f18e531b7e39640b7846114790cde3ad8bff17da16445fb41e99da23af47238dd502db0d8c023845d01aa028c00c94f50f55054e3af876108fa1d6c3ae94fb1c2636dc22e8c2719860cd45ed4151804a02ec6d240e9806600a438787030e1a04d416d8125026e14a205dc0251b22369c6c68d83049e011c22e80d5012f51b4051407b8e161c0c3ac875d00f601fca6f817b02f234ec7518e511cd23abc70693b30cda18bc75081510c020564629407f812e389c0bf81e900fe380204bc17b02f234ec706807fa76602e203dd38f004a1c3c381807f05c602eca6f80e902a601ec6ce8ea31ca23abc706866d02da1d6c3ac875d178e2fec0aa8a2a80f71c3c38182e300f61d6c3ac875d0612025c72b8e111d9601a40c580e305862f2c5e387790d563b1c0e8849f0b5a1fdc27d889d0fa2046a04bc70f0e060b8c03d83b3012e0d0416194cd1c3502962b194fb0586397a04bc3090eb61d643ae895912b62f0c5e384330ac629bc336843501c6398c77094e5031616b427d80a502361f3c4658791100200640f5803b012e081c0548dd682a703a405d870f0e0601fc17180250e161d6431781531b3a3a8c7288ea11d5e3834300866d181e05b616081451d21054e38180bb0e1618bc07494df0e1e01fc171875d0612054c72b8e111d964fdc1618bc482a703a405d94df0e1e1c0c03f82e302a654fc184816d0eb61d7422983371785114e381870b0c5e114c70282bd06b2393a229c7590eba0b0c7078e1b14de1e221a0d4cd1cc50cde06587030e1618bc3b0875f0eb21d745e38bc50cda10c47318ec1177e17fc23e84771dc6013c952416d804a1d643ae8d911b1255146d7415386121c3c38182e30e1a14cc0b6856302a63b82074c0bb29be1c3c381807f05c639a47258e071cf20b0c07483b31b761d6c73a94f10ef22ffa074ce790e161c0c736862f1076039e3ba8c1081771c3c381807f05c600943b0875f04b602eca188e271c5a362c70f8e011c5e01b416180e70942033c04680e90f61039e70f8e0105861c0c38680b91c5614cc71985090eee2fd205dc07f0176039c03983b3094236ec12d870f0e060b8c3b0875b0ebe033c046847d066e3a8ca798ea5133a371a19bc75b0eb21d74184895b12f225f44b894fb08620b0c72b40e78e1e1c0c171875b0e1a02e429980e7066e3a8c7288ea11d563834284856317da0b041ac8e90866f1c3438180b90a661d74184816d29f60cdc72b8eb91d8e0b0c2848bc0866f1c3438185330eba53ec2b18e5f1d7a0b0c5e08501028e3b620b6c75b0eba2f0c5298e5f0586385a073c70f0e060b8c012875b0eba36446c48d9d14f6039a05dc25b0e1e1c0c17180250ec21d6c3af87591b2639a47378e4b1c0e01b416180bb0942033c046896b12c603a623e843112bd02ee703875b0e061c3405c8e6d0a6639d4284856317d901fe03f80bb29be04bc07441538cda204a074c0250eb61c2c38187590eba36446ce8da51b5e0c243368c4114f64ecc31787891b45) (q (ReplayFast.packedGroup 6 0x13d2278c71d09e113de38e84f68d0f1d64343468b8eb21a2a341c7590d050ace38f82b2856f1c7c15b42b18e3e0ac23a8c7190ea11d5638c87548ea71c643a943258eba0c92190c75d06410c763ae831c82cf023c0b34165811e05922c0c75b0b010f7603983dc87bf01cc1ef43d980e60f6241ec42d01d120ee012940690731ccc97a48378e3e4afa409c36d2571201e0389292900700946d74801804a36aa3fec0251b511fde0128da68fe700946d247ef804a368a3efc0251b3d1f560128d988f9f00946ca47cd804a364a3e4c0251b211f160128d8c8f7700946c147b9804a362a3dbc0251b391ed60128dac845f08bc3b847b38b9a00e23d8c8d1100d1e7e13a877d06791e3e06b937c8f130cbc11a47758d361dc237dc69f04691b6e2a887350e9d1b663ff88dd0f9a16860bd80690586516a054c08d01510f8603983e08b3b16a42d584d10afd166644e883c897b035c9a74453849e01a40bd94a102a24cfa219d46f0fed0cde3b7835a83d70b049a741518fe6237441c41138226428c15e918882270b0c15d90d081d30d4c03b40e79082218a040c7a700f7238c3ea4077a68601ec089807b00ee5194a6f80251b161d8c37d870f0e06167471a85991c3a051c0a2813b1c621d4c71282b11bba1d1c14f8a9e80f701ec03b808101ce01ec19b4081804a36742cc8e3f00e21d8c3af9465097a08ec02781451d2204ec6f6829f04ae1c3c381812f05ba077437d82b1028e3aa47068081011a1c34a9e83cd1d4214bc2808a9480f701ec21980e880f707ac184843300ee519422980770ec60d6c03d802102a1114e0128d951b4a1d7c6d786ed08a50546a328151011a1d8c3af807b031a4dea03dc02500f6368c13280710eb61c0c3ae870d03b2075c30782c92846362453d8dab0a6654220a8c0251b2a36943b187610eb61d7c3ac875d0472360c1058b3d167611f40a841eb80ee51940f5843380ee51949c7843329de05ec36c86db097a081c038870f0e0604bc0a282dd28860614a2c87fd11ca20dc18485a10676523470845a180ee01c4219946502f61b6436d870f0e061d8c2cc875f097a08ec027812f028a0b74a21818504ae0774040808d015654f422c8483079a1e2225ec25700e21c3c381827f097a0d6401085a128851b6e0128da5299a36ba36cc07728ca00943b186fb0eb61c3c381875d1b26166471d812f1c0e051409d806701c6523ca2d8e6705620b746f287c900960a7c4718b6f16e61efc0aa80fe8b33051436c44bd86b2095c038870f0e0604bc16e944303ba00bc0b6944f2a7910ce03b9465004a1bec38787030eba16742198ec91b4a39bc184812f1c22051c0a28ec50ea63a54a4682dd0e8e2f22219c07700f601c43878703086612f42cc8775009e04bc0a286db05ba1164a2181850f131c0c38681470a5e0514184824b02f601dca32938f0eb6169c9ec820728b21ff440188e5113a20dc3ee886106761e24a818363086d1e262b194fb057a3a6a3bac7610ebe11f40a2859d04ae519403887630ebe1b6411d827f0db6008400e81d9289e033a36dc70b0df616743af86d90be201ec03887610e1e1c0c386812f01020b740a3813b288613cc2118037075d1b66038870f0e064c9c2d0c12f05b91666184859906120234012875b0eba54f42518a7b1569167612b87590c1e51ea2ccc0251b4e1d843ad875f0eba360c23e845d12e2309c53d84a32a7912f603b802528ca364c03d8e6d04ae01c437d870f0e061c340978e07028e0514a478e730ea614bc16e850103ba2fcc30793be886b06340dd4433891a4d920a9d37303e101ee250949480ef1d8c03d807706b600940a28d8a822700940748d8a80ef01ec012875f010e01dc6ce8ea31ca239f40348243086a10cc75286ed097a054c19b87b702263a4225eceaf1ca21c2c38181791c1a4ecc3178ea11a0a18040ac8c54886b1664219ce7d1ca20cdc7488eab1a7600946ce824300d2021c75284330f6e044e46e87cd025e383407182c102250cde01281451b39030e13086d0817701b4028808080ef021c03d802502f62ae405d83371b4a395c7418ecb1d8601a424580db01861edc46e87cd025e0514708807728b50cde05d807b157205ec043876306b60cdc2488435028a00946c893511b4e01a422bc0c30dba4cda229c0250eb21d746c98da7061219b4a144435804a05146ca4337804a05146d7426981221d8c3af87590eba4db410040bb80f61d6405d809104c21d741028029157205ec0438269019e12849dd833701d21d7413087590122080410380251b224d443cf8e89272505b63298080817701ec0128763017605b46d2443381b612240614337804a03a46ca41eb81ce00949fd41e98f72030a0b6c14506b502ee03d80e90175054e24292fc82a310c459c40e9828a039e3b1835a81772ae40bd8087004a36446d38d931b2a01a406d84850612062c06187b511ca1ff40f58207041608246c18d8d014b02349b3407f80d2520203dc0250ec21d7c3ac875d00f6024436c8255040a0084014807f014a389c7168d8b1c3e38dc6dc80cf017636ec219816d1c5e38cc23e8e3508ba1de42fe8cd8817701ec052807f1c6e387c7168e270db21d84387870b0e061d7c3178e2b0c0202ec1718e01058611f40f440bb8e0601fc385862f014a38dc70f80251b1638b4713807b0db2) (ReplayFast.packedGroup 6 0x1a343b84e3186061d4a717c36d07b527a63bf89e89c031a5437843b19c02119a1d3c3a700460ec2714c3670751389e41082a09c4b1c4c2fa486990d2119a711c583099613ca70ec28b25a1386e32c85ee9c2f0bf415b4e138e7a0b72264c4c909e9384643d84e09c1f13242794e0d865a1dc2705c32d0565382639e812105b9381e0fb83229c0b17043414e038b0a11242bc4e01917a21926ffc5c5007137d62e285c3007137c626585789bdb0cac3b84de981fa05d26f2c1f70d09378e0fb831c912721a44494ddd84fa1bb26ebc285061937563a8834f0dd536660c781fe9b2b022c0448dcc822736640898d952329374644a85689b9b16ec33b4569898a15a26e5c25f06320d22232c46510d21f926e3c06910aa4f0c98993cb001e072a6e1c08b092222826dfc08d019d36ee00f81b69b7316142bf4db786ca103c1ec48d591aa18126d7c059015536b66d781791b5936be6d7908f030244f26d7c17f02f6060c84a4dad82fa05ec8724dab81b2034406b900c91c7019c28488e3258e046a6d4c71f0e3606f26d3c5c70d05369602183eb1b470efc6cfcabb00f1367602780aa9b33044c86f4d9585860b048ff4d9381de05926c8c6d50bf61ac26c6c2bd1bb5362e07a828b02c9362602992a69b0705fc1618dda9aeb17ac1d583af0836160c2794d6d81d6059269ec1b903760a34159404981aa012423080a28c8f10143a3864698271a3c6094d3b82ca4d0407b85788843014421092a89a7308240c48a828f67010403c461d8b9e1eca30bc6170c3a1c5a69bc76d0dd10dc61b8836f0e2d054e044824b0612054a68ed34d0395168616185a126a60722685c9d5075133661ab877098b70a241584c57893e0f8262ac41107b5314e01e83fd08c201e4a2e80a0988b1e9443b84be98831a443444c3f8b8217ba61ec25b0dca09fa229c2bb08a530ee1148770986f0c240bd815c986b08a411286890e26064c2e082b3037930b635d80ce985700fc4264c2993aa0eb2613c2c112b1308e251816a983b090c2fe86d70d61306613392ae982717043444c11813e03fc3e187aa981f0b044ac9353039d2ffe346868895732ae43564bc7978e03fa5fdc6d30cc12fe623080a097eb161c2794bed807a21325f1c11526a607425f0c3650751215e45087bd0f3651cc42b4bdb880e225a5ecc7190ee12f2e12185fd0dae4b540e54bc9822a2f1e9c687be978b142408d4bc39142545a0b5c2670d9d00660b5801897830d941f04bbf85722dce182834896df13ec2fc83e0967b161c3b84b3ba57606fa59cd40900f12c6e250836507b52b1e1af83be95731fd441482e8956b099c11bc4a1019d08ce11b876d04652a0e12093a303d929ee10380a894df0d9420883ac94d717ac1d6488991121bda529d38d12b128f6a048896945751f40f649dd8d2608e24ecc7a3272209b24eac36b06d21c5a117c231045d274e98987a310990b8609782d985b21c24170499da77a0efa4bec74705d9039603880e4812f021404b497980d24d123c9c0690f2525c603992c281631234058412b848604aa3cac06b0f2925ae08492a092bf0224a2c495b81b2539a474c26b186d23960458c5691c7123c9da48e1810a517a46ec63125ad236e3ae92de82db01b40b6434180e60d0246cc4872a65235e042952491a309249f448cf804a29ea466c4072591232e3ad92b680fb019403e407980ca01e20aec08702b9072603481c88147021405141ed811207b20afc08702bd05860438160878301ac1e043bf80d60efa04fc085013d10e60458438877b01ac1de43c580d60f121e1c06b0785073603481cc83a301a40e841cb80d2072a0e7c069039d046e033811a822b019c08a411780ce045a08cc067023110de04584368877022c21d40a1810a02820f8c08903e110f6045843c83df02240f746db8e321b6a463c8e111ad22ce47088b2910f238444348a791c2229a3c6c8dd0f1922de46e88b6904f237441347c391ba1f0a450c8e329891e1e471878690b7238c463484391c6216a419c8431065208642188209013210c40447e990861fa244ac8a111292226450888890ff228443f486b914221aa42cc8a110b11f9e45087e69183234446048b591a222d2434c8d110d122a646888a88f2323a43c848bd91d222f2457c8e9115d210642088ce9177210445d489f9082227a43bc84110ed212e420884a913b227446648b9913a22e2415c89d10551fb644e87ec9133232c44c488b9196222a414c8cb10511e2e472878a8fd723943f546f791b61bda469c8d90ded1e4646986f680331e4400c478d8f1a00623c5c78b00311e1e3c3801886770c240bd824b06751ab603486ac92b3038c033937e926f01c4a2148e786524c02431c32925f5218604892e690bb0244974421f8122087a227c093089d02b604680ac8be31c6c2f842b58e3e0ad20ebc07103ad1146049845088ab024c22a46858eb21a120efc07103bd076e03881da83b301c40ec41dd80e20772102c091040907f604881fc83ff02440ff420181220802428c0912531080e0488202863f1d7418f474f8e321d3a279c71d09e515ee3ad857a8d131d64344457d8eb615f22bfc75b0afd15e63ad857887b701cc1ed412580de0492055c08d015502be04680ae8bdf1c6c2f745f78e3617da2f9c71b0be517d638d85f489f31c7427c44f58e3a)))) (q (q (ReplayFast.packedGroup 6 0x27de0c1825329d51ebe12087ae93db05e4071811a93cb019c0c0943493bf05fc06f8d8c93af134c1ba871693a315d429849cf8492074228fc0f30a3e04924dfc8c10ce126e645e881693630c9c72349a980e2076401780ce93371d74193877093171cf438b498586fe259e2dd85d482d31d640b482670d9114362df850c92c718dc2dc85d508c6253643588aa929717c42f7805f1c5125262c78564927f16ec45188bd0ce124ce35285bd0ce10e761c6839d007124be04189330f0a24ba499c921127d24662eb890b9c4e22b2484c03d012d241e2ae875692071ccc32a875091f70234048869d036208ea47cc55b0ea51bde68e80788107020c48c45b7a1ce436415d90aa8acf031c062809301221c1439989328a1b193c2f743b7865a0ac2041ceaf1d8223e47528083138e1dfc4e743b586920d6a0f2c1e51fb2116c7ea41e588ba117c876409b8e661d42041c4fb12ce23e476180c7018a00bc04780830b4a026c39981df06920ed40f281e3066a258c0aa890a83c7481487282c12335026e47c87530ab623e40f184fb018e020c2d289671d86023c04d8903136a26c42c6815503cb44d484a82c12245026e76188f912ce020c04d875103c61d4c29a84fb018e16940f283b5876a27442cb89f6876b16342c889de83cb1cc41438ec3018a02340f283b7076a463c15e834923350ede26180930122023c2869095216622140f3820b295a242486385b7187a1a2a1dac0c505820b0c1a4920483cb407c7ed82c12001078e062802f03ad026e27d80c70b4a0a1c047894d11f625244a58155098a163489a8567212a0af497c408393ae031c049808f010616742be408391f213ec4f287530a6a3b144b38731050e0234018801d01221dac2c280990752020c4c5894d120e26d44cf837b013a130c37b900503ce27b2041c5851d8a00c400e88f909f6279404c83a90ea23b0c04687850efe243c0418903133626fc4c2809d0cae12ac4dc837d2055020e04189a8813315743a9408389f6031c046808300620074048808f07b20ea448e837b095644fc87691c5249e40ac0bc80e300ce078c0f283b5076e026c04c935a93cb031c049808f0e0e25be2d5858092cf259c3bf896e8def024c0488c130d1227942db83810dee27fe43f84e092ff1a543b849338d121a2c34686ce91f30c0c76088f91d721e044908a02925722a440e4921865e0234048827d1d79245e14182a291f30c0c760897f06063b047618921126623e41a8891702aa24ac2c18ecf124a24bc0a48eab0a8a3ada499c359040e023400e802f06a224cc18489ff282e3b82499c207003a00bc7f049219d860c0c760820713ae0074017835906a2248448b81e71dc63b1c6d48932922f031401781d70122023c844911d224a0b0c48b4eab811a024482a900302de23e24ffc20d0412402a499c3550ee2024c00e8091005e06ec60986950f0227fa490c35506a20d64062802f03ae081c049808d003a024417e81b711f23aac49083091d76304c4998ee09243081c00e802f036e02340488ed912661c6c3b8869b124202747fa8fd10586400a75dc1e71d753f8677194171d8d3b8e046808f041a08247f24ee19fd2082c8ae4933922606844994edf8b76175a4ebc0c501260d2403b490993ae242276ec77b13ed3b668ab90990586454276ac4310ac93b16049808f0b063b12768d2ef09c53b3e016801d05fa043a765c2a31d9320844404ec7811a02440478fe1222e082c88c4ec5899615fa761ceaf005a04940988ea51d8327cc3bf8a069d7b1a6411c482f918220ba501c77b1405258e4ef833512c5275e0aa89d69d771e0c4f64eb98f06253275bc08d01220c24804816f20ad3ace41587a29d5f1e0c4974e0d8e3e3832756c03d00f2517446b4eab8ef625ba754c7350ea525fe3bd897e9d4b1cd42aa87529d4709740ca81d89d432b9c0c689370e7606dc1a98357051250dc1594ae784ae3a6a562cae715ae0df45624e9f8336067438b4e9d81120904a1a4e9b831a076274ac069030e1e1a62ac36518a93a460718e6093fb114462c858513f93a3e045848f11413a3612781832795167e2d7859e9d170c640b24e89a41e0ff49114e8589420f7a741c255042e3a060c781fc9cff190431e8ca09ceb01bc73a49a18b76176a4c0ce7d13020dfc4d04e7d87020dec4c64e7b88ba116c7df4e79a0b6417c33690529cef1a2c348844e9ceb01cc2954d9f890e0fc46cf83c29a7319b469c4e7388ba0282738c563086d1ebe10587ae9cdf101c1fe90ee8f5f027c3d794508ff718840ef47a78cda10e2005c4910cda093406a845d01421e9c3fd8843087210ec00580171b8605640f84e6d8cda1aca735c09104be033a734d2d90a621a4434247c18802137c3e080789ccf037c0718fb09ccb036486147c18f820402731cf230cda3c6a730c0672821397e02f80389cbb172419fc73b0e2d0546125818b058607440a8833e9cb317d434d869d0159395e1208189041207b272ac4950bf60efa729c0cd03b200849544e5181de0492727c515093e0f7a717c4991c5d39369cf81189c970c6442e4e498e6e0bd43a94e4786860a4418e4e4589464a7a721c301056539068c682bd214d38fe2dc85d69c7b130c29b84e2915f22bc4514e3b821a0bf41594e398e6e195c3a849fd89a215ea4f4c9e913f938d626584f09c67) (q (ReplayFast.packedGroup 6 0x14d42a485430a7a26944e589c10b0e04f470744a7855201b4039834b82923e42154c4b1038a24441f883ef00da0aa47b883ef07e201b41f681491f4d0aa61f283f100da0aa41a58f6486ab032c01588f2869701b41f283f107da05247c342a987e2129c25584b307c60d54154834a8a2305e47484505804e059a154c06d055205247b742a9838a157c015801b075a177c38d83a9127a248c06585110a2e16a438b85850ee20d342af84fb055201c4037806d00c63cfc78988f11ec614140bf82c31c990aa617b82a9004e00a4193829a869700ac00d83e306aa0eb438d83a9127a0fc41f68923019601c4037806d12363c7c7a48f6d13ce16ac2d4873d0b0a1dc41a58f7d058624521aac3f107da248c036835512363db406585a9027a388a491c0cb00da1d6c2d4880086ab0f8c49e84eb12461c741aa877092bb06842ee492387ca0fc438e84a7095612cc1f1807100de01b4031802700361f5479f8f131eca13b42758eff11e2248c282893d13361dc419780a902ca3bb4794804502de02840bc946c927b00ac00d86970bce0eaa491c4b1038a24463c18a0091e71a5c346845091e301b4042808b11e23bb42378f6891df39842a788f28a0b09441218f730dca3d62213cfab1ecd0ed6039806d1ece0fbc7b84395802e00146d141c586060e542ad839512ca1d040e289310ea21c1439989fb1246109c2828911200623bc1da49118aba2572477c0d912da1b4c49180710056006c24388ef122246d444b87a30f4a22e443b86490976174422c83ae922301bc2ff9231222223fe160891491df498c2ff91a48a0b15744c74427924601cc0368379084e260c4c7895d12da400c3698487076a036402180790f4a21dc25d8e7d08e71a542f743b580e201b449e8f4a838b071409f8394838b0e542ae81c5072a14d44b2802b0036265c78083ad0c9a195c2aa892d096226f44f789f91392130c98592ef1c7907161ca89650192006c01484730aba15540e2850511de26241dd894f1dc60cb447382b711fe06ec3c2899104fa0ed247fc6571d6523be0128965019601cc038802b00360fc41fe91ab233e16941d683a912d216142f58e0d22aa0a7c4884505807e03643a0807300de00ac00d884d0f4220a417782ed058214141d683bb07e20ff487443bb930603f447f41c588e60e542ae896500e600ac00d81c50ca219341d68fab1d6626220e2c39508e600fc4c0806f0aaa15744b280d900e6018c7d6921721ae0fc406f88ef130601e44c388ff131e1e6c1dd80fd0f0e253c0e28ee312b93eb606585aa9f570fc41fe920893030e542aa80cb00e216ac8c74473872a15741ca89650e32032c036802b00363eac4c1855511fe03f44a78ee3065a390c15b87150e1e362c7ea85051f5a0eb47b78f651e5216944c0816f1b72161477684730ee13f56065807100da006c7a58f250b4a05bc77580ab015216141174fad92ba032c037806d058216ac7904fab872a15547ea80cb019201cc038806d0056006c2d58f931e963e241d6864d0cae1b3c7d58fac9fb716147064fd592ca032c039806d07ca16ac7c94f0180e63c041f883fd20e13c06039806d1e060f947804fab8c0224d2759c78513211416282892c92d300ac00d85e7075924f6037806d1ede3c847d582c112d124c639b892785f21d42491c07300da247c93984091f25247e1f883ef1f55246e039806d1f4a0fc49374395872a3acc73a43959d660e52282c65b0cae246c258893c872b3f544b2807300de01b47d2910b24de0fc4039806d125a249c48d85050852109432e865b0caa18c41bc893d126224d425785b9123e17541ca88ab13fe248a7eac96500e601bc036892d1d6614ac49385370a7a248c48d8429084a19741ca893d095e247a771c73705ea3f6a6d2c35f1b493b86039807100da0fb42038f42939b273429b8543130d27364c48539138925964e689651d6727ec4f3c0cb00e601bc2d589e70b5127ee06587350b5527364b2928100de441403989cd0a0249aa4e6c06f12ca01cc29589cc93cf134429749698bfe25a24b6c0cb019201cc03885f90d9e25b48da91ab0bf646da4b6c96d24e617f493a496d8bfe180494749658aba15544b280cb0b5601cc7ea926a92cb25943a68741019601cc036802b003615742ad85550b5625b49128f9f24d63b8c1d6925d00860fac1768eb300f925b6038806f1dc12596181900113ce25943bf896c93cf032c2aa85ab20061d4439989cd13f60ee44f349fb8aba265a4e6c9cd0efe27124f3c9fb0efe279a4cbc9970efe2622801c07300e201bc90b90f9058246aa800c7370ea13fd600d80290d361a7c0df4fe986521dc27f2cec928553f8634e81b11c4b38941584fdb80e201bc14482de9fb316fc3154fd5924e0ee448d4fd1803600a40de833103752226396888926153b8e32689349dc346bc91282c122093b6633f86810c493b3e12189789d8f1e540e54ec5840a07fc1488bf986560c7a040c0d502fa05bc2b18bf901021eba760c35f07ce0ef275dc1871d7309440e54eb789723aae59c88729c8f211c42f4e2989420f6a713c6151d35087612e8195043a2184346827e9b53098c9914d1d88de1f761b3844e8f5f03840b7815e8ae715cc98c47ada61e075a0aec30904161eb40ae800300261eba3d6c7dd0fb651f43d6895f000a027a501c56302c1) (ReplayFast.packedGroup 6 0x3c4c06f89bd1ed6028c24383e51eca08ac0c0850905523d6411687cb076a01c479f8d970faa018c2f3899109663ccc0c3878b06c63da42358cd88bcf01b40378f1300e23cfc1a9854f05b23d8c161896086af01b406583e3027a01bc78980df137a3dac051848707ca3d9411581810a120aa47ac83b51b2e1f54015801b07520eac27585e719b10d2e065806d01463dac1f28f65010a23c4776845913f50aa6036806f1e2601c479f802b0036090c06d8e6111de23c422c83a88457032c03680a304563daa116c0cb00da028c7b5813d00de3c4c06f88ed04570aa44c740cb81460fc41fb92270196035c05183f123b6032c06880a307e201b43ea83e300e6006c4de89111d2e406c1a5822d0dce1dc411580a8845b01cc05183f11222032c068901b1d2e01b43ea822c869700ac00d8475135508b6064801b04fe0d5c11680ab08ea1dc2065c0a307ee0fc409e806d0faa0f8c0398071003600a406589bd12223a5c8c59227294a1e3c8b191db096617ac27581bb1fa230ea065c0a307ee0fc4913879d0696241409e80a307e201bc86980df137a0f8c4d2934b0f5200fc0158027003626cc1d483ab13f6137427585e72036040406549b3804e1164236846b08de406c050816f0197032c8984905827a028c1f8806f21a6037c038918b137a1e749a5879b007e0f8c031802b0036487404583631d2a14148b191bd096617ac26e84eb0756040c14e89051fea11f24c3d233244219b48df493d80de0532476c1810a1204521a5c0a307e2235a065c99b02c9028e1a580a300e604f403790cf24260364038918700c6032c90b8181091223b48ec82430f1e24f43cd48ed81460d2c09e806f00e6433c06f921301b2032c90b818109120d4c0378073219e01c48c3806305b247f412782c311da0702065c0730146484c2c580cb1259260e07d814c81470d2c03983590292028c8f4840723cd028e0a483e3136604f41a5803f00e600ac00d80d71c1e037c05189c3130e090c3c7879b0f3a1e8c9ba934b0fd64e4473e8983030e072c2fc8da1075a174453d81a49b4327ec00d839f0152081c5fd827093f7006c05540a380e6260470780df01ae00fc1f18073130e1e3c3cd879d271a1ea49a587eb1cfa260c0519033080e40d2051c1870056006c051820f08b206942e883aa814701cc01480a1014605bc4fd82070416368488d8e4b22b139f600d8029096617ac0de84dd053a040a707c07300de43dc20390f49b4301cc037909b22ce037c6c149b3869601cc0a489b297932f241fe840324d92f26927840924a9270e0398980936726cc2038401249d26ce92883fd24d126be4ec878e935713ac1d449758b0a11f24b9c7a9013d246e2618888869701cc036813d1ece383c1a549058036088405445058112062c3c5434b80e601b41a585050a86151c18189f08a0b01b403980fb004e26ac28281671e551416036807301f626ac2828ef10a6a36843f7801b015602a434f89051366246c4e181551bda25d248dc69f123626bc0aa8ded12e526ce039806d08ea3e3c1fc8f80920b241448d89008a0b01b4039806f1e32037c2828f2b02f22f2408049ab8a6a01cc0378e23135614ac2c581c5136615244e04101808a05bc08047d98f861f62188c02706220592040c04d0101393634f80a89c1f01b40398f6700de3c641a584ff0a7a15040e289f09b470f9478e43e987de0fa2535c2b90231280639c853293f7083c05149f98b7e17ba2efc59b113e1f4a09ec5df029204f22efc13d0bbe04fc83145df8bbe01b409e83f113f1177e09e80730bbd27e609f8efe92db1e6c426413d827a01cc4b689f920f2101c83b49f987ea0fc483f496d80e601b44b68f02827b04f44dec073137a27e41fa83f1244527e690a89f5880e484a4f7c3f507e20fdc94149e7831625e24e4c24927c926f6039806d1ece3db41f68f6a901b1fac40649a58056006c38e871b075920f641e87f2932f3e6422f8ef4932300ac00d83ad0d360ea24c7c1c5131327c43bd89f4930f01cc03891a91dc2469a4c1d175080e45ca4c0c981080e10249384981a4d2102c936496d9e0e0fb4782496990a64f0c96293cb001a04521f4c3e91f0925962df85f092471c44382852e8c5b199c33285bf0be918a631687050c51246e2c38e0e922b00f49c44911a426235e1f5920c896700ac00d8a6a819701cc03682a901963d9c20392150966177e09f90608967032c03982a900da3d9c2038fab081201bc8678071230e12ac25984b107c6248c0e280df0bbe1e6c3ce87a3271a1ea49c88d8323fa235c80b835300e601c48c3801b23b2090c53d827091af01b40398f67007e00a405088d702de081c8978e4b06a646ec10591d88bbf01b40398f6724324854749802b003652948b085eb1fa20eb41d5891109d61dc2253c5eb044e06ea065c4a7122a12cc154813d02920ff4204840707c6032c039807100de00ac00d891b24e2494487b91a920f2169406f8e23075a17ac2ef917492231a5c4884915894e0ff420382a909660f8c039802b003604f44b48915075a25924b4c0cb0a9e246c71185a8922b24541fe840700e625960a49250922b10242038073122a052493849158bd6052448a493d91d6228248ac07300e201bc87b91a920f245d406f85dfa94a1e6c9c68d8306a248fa28bc4490d05129e25581c5094e))) (q (ReplayFast.packedGroup 6 0x375c55b47e19aba1dec6ad40638fc2018a480c75b0b0a1f5e38c92ca85c735743be8d5882e72df45cc8b9d0b7619dc4628833061a0a041438b7505c61cdc3eb40b98b0a1d6c19587710036110404981730e32262200dc01b0fc202e2031c27d00c523f60ca825d040923865dc877b176d018e19780628fc3007c0b240b98b0a1d6c05c85338e364b2a18dc5430a8a14dc64242238dda1bc4130864b0da102e6220804b00360cbc04980b900c708f40c781bc8037012c2bb858508821d6c0f08093040e0cac0b1831b06321dc40b986f9085a006c037807100e6043c171853300e601c4037806d00c61c6422c848106f226941f182230fc2240447080fd0f062702470c07100de01b447088fd1b36363c1618d86920337e46f98deb1bc2361424480d50306093c48447e19b8a36046d88dc91b9e374c6da8dbd0306036424980df0a12093c73042238e361c644a889551726255c4a985bb0cee130c70888be80971614220844508b2088410d846f0446029c02580930eb61dc438c898902e61f5c3f087e599e21dec67947e18e322624379871906b635b40678149028a09843f080fd14c21f8e3bd8a628fc336146ef8df91be637dc6fe84070082125c74647d7974207063bd8ba282e707cc067404b8446086c04a875b00961f8c0e0842d02e5055e376826102ad1bce12f87d71d1505ce0a781e102ca00cc10282610dda24044a781730fca1f84460882d0cee1bcc2dd830d185d24063c28cf68fc7053c3ad81e1012610b40b181f5007226ec48087e3038226da3f1c5bb0cee23143f481728097088c3ad804b03831c6c3b8404b8446086c04a814f0eb607040258033004e03740b180ef01d60814735823f04c21bb43f1894f8efe1e1453a47e381fa37a43f1887b1c7a1dc46fc8df31bd6379c6ec84890306036c730404b821e15dc3ad80930ee21c6437c86fd129e012a1ddc2610d99012e745835b05ca05240a2813102ca0bdc29681f303ea075c36680cf00e6012c3178425077626344c9865f1c6e2734841494f9d161c6437886ed04c21b44329835b05ca033c025878313250706111821b0aee1d6c4a78033004e03740b180ef1cd6081411f825d0ee21be438c835b029214b45c98ecd1cb63a1c7538ed71c2a01a406d8183058612240e0494f8446086c4a74b938a8a14dc5c9494f9d16024c0b2835b03e6033c039806d05ca05240258425129d3a3606c8eb682bb09140ae4d7580be35d20a9c17b02a5040e026810293df1c8c4f74e7f848a09d24b1c37d12c539de06d8eb49c7701a4746415182fe05422cfc4890b3d367e06c8d9e91c706044714d91892a36422d0c24f0b4112f612184bc81630364058412b81ae04aa4d5c08d1355040607081008a0b01a428243e987ee0fa2501c17d140538de31a8e7e9c5b09640674d8d82fe3632715c6970de1314e06a8c5292bf092c4af48e98d4623a2472c48d11c9238601e88e0858b065c162498f80be263a488c485122123be12b88ee9c430c0c47c4e1f865a38ea465c6331c7d1fee13287fa804b00944654e05810e1d643ad808b1c5a4b6471580891c42519470f951f1c6e1c2c3818ec69b2b0a2c73b49eb8d1e3812259c60b0965087e12f821e91f70cc447d49e3809e4aa24bdc3031d49214612e8850905f278c4bd89eb1dc620bc6ca4fd5a39647141f58f529fa31a6434b80ae9f5b02b47b8c02100463cce0ff8f2b819a1142780c60114113b8e04380891bad3b862518ed184c2033a763c6010c5e27a275cc49f0a2a36da759c21308ce20244364e958342084a749c18d03ad3a4614882da9cfb154c2954e7786520c7273ac25703b9040e26f81029c1f00cc00f81bc858b0b140ed4da1831a076a0e6c3950399365e389862a9947170434785f0993f39dc3424c3b81ae28224e9c2c101be00fc61d8ddb017a02cc4e981ce987700fc3e892c526261e840e780b5109929ee38a82de94170144a3043c186be0f02365c49d04c219fc3654a09872a3b1a4e7c18b139d27be26189ef0a763b424fdc381134127be29d84c30a1d190e31f864293970fc45e449c59386328c3528ca893871aa43538c9e93031cec2df862491bb260446e48cd93023e844668fa6930327bc4c049bd9596190e3218b1693670e041bf8ac28ae703dc2b949ab80da30624c8d3530231263e10b85eb12c3063c0dd409781aa122c04b49418b9600e2488c36108b610da482c349064e4b42478c60d1c5121860ca88608f27093c15d879291df183c0ee47d5893615d42d4478b86623f82180c3010ea1173634885cd088e1a0a364ca091426068450546c7807e035c42645e78d8e033436444b38e0a1bf43858711261e129e12b81d8834f061c0e481a70fd61fc21dac0590151032e04380e302f24d6a051c6011d71012e03780a30196012c1da83f507e2440a1dac06f00da3c7c1f68f1c86af090c9c4434b8b0e13da187c3e51f3d0aa626284e0845b061c76740cb8196012e0a4804a845715d40b3421f861e087a0e2c1b70be904f6a28947d1d39032e051804b027a07142c585091cea032a0e2c13d038a250209ec0a30f06263c2c585091cea2712065c3031395012e051813d07c601bc036801b0052032c78980df137a3dac1f28487076a3d9411581810a120aa47ac822d008a012c77684a71e6508b61ab834b00da032c1f1813d00de) (q (ReplayFast.packedGroup 6 0x84e523877f148506760b8802b194a0674538821319db33ec3bf8cec842707842168a791b9a23144048b690342084c04e8cc9996a1dfc6584b6996a21dfc5a64a7999ea1dfc6754a7192ae05c60158ca5033a0784216817114f22976538877f14b929e65118dcd117e229c51f8a598d9227ea51fca410efe28fa511ca690efe29623f1ca290efe288a232c7830fc505c60158ca5033a3dc47d681e1085a043c53c8d7b01fa05c45b4856f08ca366c60b838110d21dfc5ae81a1013a3aca434cb6b0b6a0274434881c982f33243bf8cdc96d30c9c3ae8bd913362da46de8cda8b6b2dac6e28c1682e303f40f0842d02e215bc6cd84651b9a22fc461881b114e21ec4358dc9070227ec23184e7034216d45424dc997ce1dfc5ee8dc516912f9e5a58be71b8b06844f0c28305491dde665877f19c11196049842d16c611943bf89e116b202747e487770ee63ef47e683452a5511966a78b65013a3f242d9846502ed33166b5877f1a992d8e662877f19a905c60f0899b16c61bfc6e6857b118a053c3f4817096c70c9c3ae8bd913362d8c6698dbd813a36c26bdcd7b1b6b50e45da4d7b885a2e646e688c310d62e141c08467013a2cbe598877f165d2e165c6877f17092e665d5877f173129e60f0842d14f235ec3a14d9b864e0a441a1831e9af707843c1877b1a9e373445f88a716c233340d089fa94f3512453c877b171a2eac6acc09d07020ec46e64ca5806600d479941f390d6119a0cecf71033a00dc0e2c37506ce07120cec451257a06740c785f50be219641d4402b865600ac0f98c6098c724ac1524ba1915622b4410887f17420a92630c27d18bf08d4623c2391777015c0554ba18dea13925c9c6a316fb18c43744b7590fe139a417c9fb0447253423341f383e6088c3f2c7e50efe1e0c68041f383e6088e13e8989105e030c6ee41f383e609f44c4822283e707cc4ebc743106735f43b3c77f1ab51d0e3c1877b1ab907d62ea874309cd07ce0fa81f3005609f44c48451006a008c1b3810f106624cc3b380fd12c729dc3bf8a608ecf11441b381e1085a258c6a68ccb1ac616ec6e68381117e41cc3bb877320d241d418a80c306320dcc3ae857b17261d9c60482830e56231c2618d130e72275a4b1c77f1ad633846e68381117e41cc43d85b109cd24ce5dd877f174120ce0fa81f303c210b43c1877b174633345318d4f070203f46e68def117e20cc40d856f0fc22e4c60549098b7e192c2f848f789b2058c2bd48f58956258a417c6510de119e63288b748cab1d741488e5c8a670db424c845082af373433c8baa8037006c0ab802b80361614419871b0055055e195875d04fa08d411c898908e208bc62c8701006a059c191402b8b0a1104195875d01264b2c13e8701046a08e418e80a7068a033c01481bc803700ac2c2875b0a66006c47a8157005616143ad8b9f0fae1954417415791ea00ac220809304fa055a47ac02b0882006c04981f3019e23dc3bf88f490671d746f6463b8e6618ba2b4c63b1621012e1b3804a80c722fc45389668097156c278401b803600ae0318c0700c600ac0f0842d1066012c484877d0f02318c6a2856914ed2426484877b14e6317c2b48d40906700ac0318ca125b207842168b9f05c620cc6528b8f0c62196c6238b7d0efa312c6988a631aae05546ac893296fb2df46b04c478efe1e14484ca751a8615a463048339af624246e688c51066311c3be8c4b1a62366c5314c47988e297c6968d9b82aa375a6bdc77f0f0a29d46a18c611ad205546ac8dcc80c700ac6508ddc8057018c0158c07980e1df43bf8cee980f33fc3c28cf280c70cac3ae81e100562e7c0318bb98caa2ee43be877b1abd2ee632a8d610f02358a32ac77f0f0a1e0c6bf406385c64b642168bd908d62ee46bd877d1a5a297c26280fd1b36138c29a930712f6301c68882830a72018c6498d530caa108a6bdc42d161e2ee63bf878514ea350c07e8bb712f63492171c2e30efe1e146bd4b9f97722e7c3be8ba297731dfc3c28bb89b3721f443c88c1111a19d46c7c7730ac9361e26188c69063134c01c45298e6a14a2031c5bd0e4e018a2b4c1550ad220c46eb4d8590fe22aa650c49d04c232826c0c49d1bb932966528205019a31641ba83670bdd35666e888c2994b06740c785f09943081401b8c5898df0e5c2864c4985ba30be0778166976f4a4497b8e3c97270d0c7624b91893a1b325c7c64d0b7e2dd24fcc64d13f12df64dd8d2d1aa6297c64984c50b7a1c9c33c80fd0c0722fc43d88b309ca138c1f386028aa31cd42a8852896eb1ccc31249cd90360a9a4e1c6a70d5632824e0c55d084526ee35386ab1aa526de29f854918dd25262628948934b00e414c88dd89aa1c5a466c8dd1199264e06d8bc2931b3a247b6402b83e609f44c48c59005609f44c48093019d262624e86ec92af2e443bf8b8e80c7018c33c421984321dc24aac3b90c0519e62de86ab0cf1254e07e8e3c929f0dfc971401b803616144a7857a92a318bc313865507b1253e2c2875b0dfe4b2a480c9c3194923862dd94ac8fc30b9c48b46f3874619de0d985f481730a0c031c8c7117d012e470877d0f022eea00dc01b009616143ad80b90a66024c22086f3085a2404031417398961dec624406383c2053c6c988fd02e6018c3f086771213353c3be8d4a8cef16ec33b88c51066) (ReplayFast.packedGroup 6 0x1f8c2bb877b0eed1f8e34b86990fc619d43bf8cc71b9226e453847e38ef61a5c3bb47658d2e2b8232ac0fd174226821d8cb7511550a8e015815705460ec43bd857709cb1a6498f43b18fc600aa151c6950d3210b41d88655054628743b28a1e85471a6421680fd0fc61dec3bf931f0546228c45e8a7116b50a8e1c085bb0d32175431882a3117e29c454442a3903621ec27384e50a6a1bd43ab82e505451f8e34c8a908ceb0a444d883430e6e0be443082da8cab1a5c34c8b3087631a5434c92ec82af1f8c216802b1fa21a5434b85330cea055c1d8865513e20e042dd82b9013a119c4338865114e22f44fd85d51b9a19c410486310d4618a45508773205e40441b383af004224da4f8c42d07621a5c5c6877b0aee2e2a32acbab0ef62ea42bbc65113990ec634a8699076215dc32a8a29144a1d9653888bf114e296232ac381013a119c43288bd154229c454d45778d2e2e120abc157152600ac34c86970ed623dc1aa876503e71cec3ae80931b3626c42bb8f711d3e195401c41578cea00ac34b8695085a055c5b88b7716f22dec510838103e629c233ac6750055273639989bf86061d4233ac699165d055e0158699085a0a440ab89b1068607844308675117e230c453886b076227344df8bb10ef62eba4e6c73705f20b6a4dfc5bd137e0e042ea84670c6a027451349bf8d2e2e343bd8b8a87631a545cc41578d2e1a544d881e102ae2e1c5d28d59144907ce04e83b082af1aac0ab8b8d175628a44618381013a07ca4aac2830e5e1e42436c5bd0d5625520b8c5f70be20e8c6ff402b805605c42c2875d166e1f92015c1710b0a00ac38d899a906751e4378474f8aaa1cd43a747e185f638e2015c1710b0a00ac436890a8e8b16ec31886510bae296c37cc8a3117a29c2015c1710b0a00ac3a1886d106500ae0158171137e16143a287e10df22a3c0d085850882024c43685bb01fa28143bf8c0913e22732502c5bb183628144e6c28325d60a9440e88a90bae18c471546f981fa10b454781a10df10a9e15382a505ca1bd43a987510a6a18c42718d850bad1be64cd89b106861be40f088611b9a3a4445f82e513991f862c2886d19891d1607e842d0ef61e0c6a785bb14622d840d087e10d4619c43a288be8fc316ec07e87e1103a22a45be85d68fc31f845584a318b761e0c3bd8b61034228c43a2c81b114e0a9c3a285d6946310b445f8dcd03c226c250dc6510ea126fe0e08585148d249e328892692c7194c374486997461aac5cd45db88ce25342ed48058702027426041f5854a1a8c4df881c82e307d410981f502e233b2111c5350c62108a0b8c1f5005605c40e28451093a15b43f2417183ea05c4015875d085a255c111877f13620c9c67585bb16d20684658809d0fca2f642b78be925a20a0c3848869100a22fc10a867104d61a8c37648699036229c15085d705ca18c43a8422383ea10b4015817110d2255c3ae8cb51a022d4467a809d03420c9c5ec856f25a21c244b18c7906fa088c4d049638aba4bca434c7410fc907d60fa8a5d005607d443481c508a212742b6890b88ca258a434c02b02e207d43f1842d10d2242c51f8a1b0efe288c2dd81a1070227ec45188bd0ce21a8c3b986e9037245bc1d3865d14c1286e19389b10eba10b453b8a6914622f640d08381050615bc4fd8a6325a222ac456870910d6208423182a109560b9404c8a3a9217287c3bf8a1a90d31dec4d88a1f148229a451881a105060b9c48589fa83eb00ac0fa8869038a11444f0c49d0ada275a434c02b02e207d46da80fd085a305c5a4809d10d21dfc4d88d4903420e042338867180a206c4f0486981fa21a25a4cb6b0efe2d72434cd6713620e0443441f5805607d40e28451093a15b4521c6ff105f2cb43bf8b0c8dff1e0c37ec77b161d15b632b86e88aa3192c48486290dde2604a2941f58dfe03f40b88533005610b40fa8b4916ca1dfc37e876f0ada15bc96882810522154404e882f160915463bf8ccb16c62f746e485bb03421cac40e88170f2222a426189a119720dfc2a88c668dfb00ac0b886ff16ca2d2421681f501fa1d7437e809d105e0c9c5ec8cc48dfb05c4299875d085a2f9c2dd81a113620c9c4cd8bd90df21bf45f28283054a207445488c10bae29c433886311486335a5f3c75d166e334a5b2cb49085a00ac0b886ff03ea03f42998b650ede15b42b792d105222e4c04e882f16312e4e6708cd5199a2f9c0d0881d103e22a443f89a11c7a0dfc65f855118d92d965a4842d005605c437f81f516ca0274417886d1ad52d964368ce0969300ac548877f15092a3e3ae832717b22a3a59bc32717b121b638c899a898303f4233886710da21ec3f484e51bd213040a7857a96632d2c3bf8b4883eb1e0c3bd81f515c202746a7882f83420e0441741f58ef603f45b28b4b136216ec1c08b370fc2207440f88a910fe07d254fc7510ca2197464c46ff80561bfc0e28451093a070437486571265071601b8023038929c62de86ab0ce11bfe0b8802b085a1bfc538876f0ade0c84968870912662e645c285bb07022cbc04e846710ce219445388bd0baa19c431886a31ba929c637f8a478eba0c9c5ec8a9e83831e0c0e04a438d46189237fc02b085a1bfc2dd877b16622e3404e838108ce219c43288a7117a17545c986708dff1dec5d5419d8dfe1dc20b8c171033a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68415043558e3a1a5c2c3899a85430b9c48c42158e260c720bac1c1121605d400d82150e3a160c272899a842b006c0ba85830e3a266c34c8fd10d2a1a5c265857b042a0d542dd8533029e10b40d084650eee02741508a710ce21dfc35187731aaa3fc43298675037e06343144465834216ec38e858313361a5c2168777013a176c3bf837d19290d562c1871d10ce266a150c8c511861fa443586da842b160c265842d16da33846b581a1013a16ec2ed837906fa13c40f9c559195d05d60e0846500361dec26585830af61c744cd86970d2a0d5434c814f11ee10b40fa85bb02ea07cc3c18ccd16c2302c04e81a105060b9c2ed82a106fa207464b8653042905d62dd871d13361a5c34c8783199a2d846ab809d034218d42ed8e3f06f222ac27b87e701f605d239ac583099613c4711836700ba0eaa37cc6950b7e192c2f746db813a119c0ba837901f613da302c8bf1166181233ac5830996017c02d84f6838b1a540e245d79d621274151401b80362bac2bbc77f15c915b634a856c8acb1a547588455093a37740e242a38d323772015c02b12cd055e26180b986fe2614015c9ff1155006e00d869900561a5c75880cd08aa00dc0118695037e0d9c1ba849d25b210b42eb86790172055c2b282a3182e1dfc33a838116ba35440ef81a122a645c4300916a8acb180c2d841578c06154a05cc02b00361a5c22a83751d62127496c85d70cf21a64066803703fe008c34a81bf06ce3f44216856502ae1dfc05c86750c061be40d08577070245c43b9916e8aef331c63386ab06fe45c205cc77f1a52351c33a84c50b7a1c9c53880b91801055e0ab88a30efe2e645978b8510d20e044fd91c9041a40c22b2c69708aa0dd4758849d25b219e43a08699019a00dc0118695037e0d9c1b9842d0aca1b6c33a860303be15dc0d08735070245ac8b7916d22e2454c2d986011aad1cd65c980fd14811b6e48380fd14d115962b286038cba27022ebc9d700361a6401586971d62033422a803703fe1a5430181c10ef61dfc4d88cc50eee4c7c6978c090b760e040d084c505061cac2eb46c983ae18ba301ceb1019a115401b81ff004606fc1b381c103ea26c43018d6319c22db41c081a122de16cc8b646038b761e0c5b08d31199a302c0d084c507020a0c39285d7a68e26820fac7e31ad5006e00d81f514b916d6255925c8b632e9c5ce8b89175a23d45bf45539ace357466e8d7111ea32a200dc55303ea00ac21685b5003616c451185bb0bae1a8c33888bf118621ec44a86030cab1dfc508460394c6295c30192910cba1b6c52745d7944616ec37492ff0c621b242eb88ab10fe180c3bf87448c07298c52b8a3b098a150c1bf84e08b6b154c38c802b0b12266a2d8c1c518b212742b6457796c22d1c5b388f51695055e44688bd02ad15965d18bab171a2ec447a8b828aa707d44854551995e1dfc64a42a78b661dcc6b141c1838224ca0fac02b03ea15dc15381c513c23162153c57703ea00ac1538675285a10b469f8d67176a131407e85b5102e207c446887f0aca138c2d88d5c854f07d4153877b0ecd0a9e0fa8a8c844719743ab41f580564b64216821301fa1bfc2bb81f5038a316424e85510dd215b43188659165a1dfc6aa8d2f192a16f4355872714e2131430141f5805615dc37f82130aa61dfc07e92d9085a088c33a86f903722c142dd81a10caa0dfc0fa84c50fca1a8c24e867118b222fc46180350046206c43d8895021e0a9415384e30aca4124141873509fa2fba3f2d2ff159107d66448bf725fe0a0c0fa46f98efe2d5459a8b59098a0a0c39585bb11a6231c46088911b1e19c2111c77f01fa4c7c6628d2f0b760684262865506f20dfc64a86f90d4619c445f88a710f6175c11184e28df316ec37489630c62355437c85d68aa700ac2bb86ff042603f421685530cea201448385bb034219541bf87e50d4612743388c59117e00dc01a8023103606fc08782a5209a412c14185b318151f9637492ff0c62325c64687e50bad241e2168d4f1a6a2edc4bd8d1a900b10b45ab8b61176e25ec5a9455381fa4b642168d45263e33146b181a10b762edc32a8d2706f20dfc65787e50bae18c42a984228fcb131445188ab111a21fc2b285b109c51d963c18b0e8aef00ac00d8d811d61084e55081778efe2a620abca71172a25245cd402b82ae33b40ab821302ee00ac34c8157085a15dc2dd87650342201404e85db06fa1f9433a89570efe31c404e865d042a2fa440e8283120d255e04e8c7917d619741418215103a241e15082e5120d08563d888c1042a19c413586a30ddd201634b8cc88ecb1a645b445778d2a29e20bbc95702af00ac216815714ba1a5c3b58db502ee15dc4028c168aef1a546b382a38efe35220bbc6991691055e216815705461d940bb81a1070227ec32a88a3115622f443584630aee1dfc538890b14b61d144e645779216298c2558a3b06061974483417780561a540bb8a2289833b2c27341778eca055c151802b0d321dac216809d09820dec0bb877b0efe219c33a85770d2a30046a38c8f05061cac2de8a710cba1b6c45f8d871a19219e34a8cc482ef00ac3b5815705461d94216809d09820dec07e8695193a219c6b5865d0db6353c68d8e3d11021fa40bb486780561a543f1c7831a9d1d960158697147e055c01586970d2a10b407e876516c6) (ReplayFast.packedGroup 6 0x194a1e4b95979a2f445e78bb717a52e4e30a8c54971b124c7604b8b890e14047604b89891a0d8c1de422b81de08aa3e0c03f0f812e1e1a68770970b06045e243bb8cfe0eea5c1d129211614248954b7f8b821a125bec2c324052dee06b807896f31e8403c4b778cfe11425bac15528a92dc6261850a96db0fac92f4b6b857a0aec85446eb8d3209f43754b698656378a5b3c6931bc92d961308e9f1d892d8e310894896c306f40dd833116bf0a2417982b296bb091c73b44bd858212f2379c69f0de52d6e33f8ca095271a745494a5d865229725acc5831c6925a610b8c3488f7019c4b4447988f61dac23c4b57848a50d49c88e7e933b18044ce80a296ab0ff4021807896a71fd43d0884d000a072a288c0870a212d460289304969f09e40674b4b81fa50aa5a4c3310ee12d1e02e83a8968b049414782b2906720cc3744b3f847a08ec13c8204966f1a14428862e88ff0234049847e966b023c049857e9663255c4dc4b2f8e0e1c2407c4b2d8b860e4c2f7415d81a60572576c5f70be2170c1d44aa98e261c1416e4a9b8c3e1c5a549c5c5035617c2360c6b90d820812499c5ff1599119623289331a5d2a460a481310a552a3e26983768ee71cf43b94a8d8bd60dda544c18d123108460f38210921b1f3c48687ba94f30e4c26684f691bb1ce446e4a59866a4812107c09314b1083610791b9201e08348af420f94f20824107900894f33fbc105915a91a7255c469498b84aa0802469c4d11315180e469860294ef252c4f54a6984aa07f2530c05f0bdd2436999890d04161f32101c18f0405297614582b294b700cc6dd4a5986ce00e2523c4550b860d9c2fa4a4181be045251fc27d047928c612f8204945319b40f64a2784fa1bc2512c2670545281662e80768fcb1c6c502871b13721f9248dc5bd1235288e09089191c26288613181d88a8315042bf4a1f84ce1b4250ec5090a21286e29a852b06352816144898a93ff3e948e891f5025646c24fdcf5f23c60fac8f349f19c521bba4f0c6011b4927363bf8ac893831cec4ab8716937f0d944bf49bba4e6247c94349b98e7a23724dbc5f10e260ac24d0cb410a8a2cfa4bfc28d051e00e24abc29312ad258e5a28b5f0a862d3a0d3c041034d255e14a8038929309940ec4941a3a6492c184914c92671644684492ba446487c8c69203242a3db4917913304a218040bd80b0924f130c681490b8e7a135414a871692132aa42c78aaa8ca7242c484865292331cf4986490b995e34042a18d629213151c2a28c96920f04940a648f799de344429c8c928c7f1c8431f41538316054a47ac345019d234e39c8626918f43b478b83f121d1231643b84ba91870d941ee48c18c8218f4568487b898a130c68344e189c2130c576472b90f60aa231fc7290e562fca015c37f0c7e00aa3a6d0cd0e9a43c245fc18f260522ce39c8717114f17244a04895871e13da1d8c03703750e061c083b113f5224e2698e5c8ce71e146a0406380c619ca09ec2410279212e06d86dd048e4e4a1c1c84b070522463998a1a910f0684548487b9b0a2682434c89308c51cd64dd87351ac1216642c88aa90cf1ccc493481d8b1e1644683481b8e521cac5f846738b7619ca11bc073046d205e2a180b8900b0e0401541f59a621dec0fa47e98e1226fa3f3c2650f591f96269929a8fc7128c2d2404b80964a423b9c4d30e2d1d9e2ae83748e8b14dc2a1897b19051d0e1ce85ee8e4f1c9c64047358d4a355a392c49b08a1006600c80fe8db71a5470d46c98f0634c233cc695121119d6010803707510cfe38d85bf067d19c61c885f48ca733cc2a48c788baf110423b4541893616aa18dc541063626dc2eb45db8aae0c722a0c5410ca6176a2a0cce319e2150463846538a76151c63e460387b218a22edcc950a72344a2ebcce70a7a31da1aac43106a916d63c28caa8b630c7c19080910aad159604780910641155e14b82990071154e066827e8a9b1c8c3928bee8a531c6c4bf44e58ab60dd6181875686e7193404d4355895649e2153c62b0c4e088e25083d8838b1a6c637417586ce1152025c8871121006e1aa804b02ea088c272845506ce0dd4758849d25b2006c21681c5054e2ecc33c85b10aae1974211417584461394758849d054605d21aac22309ca175a0dfd25d24d60fac7cf41758446139422a836706ea0dcc01180371d62127496c804b003610b40e281bf054e05d44eb86790c061dfc2a941759a56356c5ae8d491aba05d433c86030342343c6a88c910b2e0ee48bb42a780961d0a111c01b0b061d7415384e5064e2f6434a855b0606088c39a42a78096275a04ec92b1c7d012e04e801b054e0d547588455093a00dc01a804b0ede059c15182a10e123882025c2a7003602741aa804b08a9132e1be85b480970dcc02542a78036132c2c1809d09ca14cc0258451093a15b4153855b0e690a9e2ab865d1c461d5c0a084288383068454241758a9a14a204ec1c102ea1394758849d054602720facd2f0efe351204ec17509ca115401181c5006e06fc75880ad093a07d4662877712164c7c04e81a11fe23fcc1538fec89cb0d5400d44658b2e163c68941f583ea0702150d2d1063e097c0ff41f582ea006c1aa85651d6212741518455006e03340ff8375006a0c9c96c81671b364b4414087090d921dec3c181f51aae2d8460585bb0c6a)) (q (ReplayFast.packedGroup 6 0x121c7e24bcb97960804641c0db1f892f2e36b85fd04862f2c7d8817905412f2e5e58fb713921fe442086b10cd219b47e18c1d8aea4b625e5c49f00da39aa116c0b30bfa27243fc8841045a19b46418fc2854304bc7d7422d983a087e2458fc484031b5c2fe8243043e0224043800f1f6e3ec45e581cb0632097c10387f90402210433486b0843f090c0348979286a08b49c98185031622747d982071f6e1ac410f8e4b10ba19a418a82a099071b5c2fe80bf04863f1440a8fc100e612641b68c831aea3ef47358fb713921fe443b88410f2e1ac422c866908a135d60c1817b1f9215d47d84c8386da126436b853118b2116433484bb183a227443a46f78002003c37b47d5893e01cc3068fcb0fd21f540674bc381161214a2247d58c1a3f2c3108fb50bf2099c1308fbd1f6e2724a05880f1f8a1b8473f4725a7423eba115c7251f7a05ec0bf8fb104563eba392cdb31b622e1a2d9c49b012601c43ea8fb102f63ef413180ce8ae30d8c7e1835f1f7e001c008835d102a3f2c12386dd01b6121c03587bd286a2f0c43b884128fa116425f85b30d6217e43008fb50e4a3f2464185711aea3ecc72b8ea31f6d1c9606d86dd097e091c2d78fc7028e2e6477245b388b20d8c7e1835d0cd21c942d98fc8902b20545ae4d91828a3eea40ac5fb07de091c36e80db090e203c40588152786216c43b8e550786364435a8797097e0d741b185910cd211647e187251f91384e7098ee5026e3f1c1f68fc49c270fc47e24e11826a04e477283f51f8d37fe1a78fbc9507062c54180a31f812a0e0c58251083202ec7d98209039617e47178fc30cda3f1436e8a829193094c24583d907b613ec291851b0bf23f247e387790306226635a859f11322322622c48b01b21b7462288969bfb10444784df99bf23e1c1f8925a9bf30f941f58f9c9bef146428987168a431474290930e9507036c5414df381ae39926f7c5270e2d117e6f6907d08be3f126f6c46108b63f0a6f5c0d91d562eba6f4c71b0e3e06340de4de78a0204626dcc0891b7137969ba879b2949378ea5f88d89bc303447564ddf88b62ebc336887190e24d6421c4ddd80ba043a5d7c45b175d36ee0468dbb047516860c385a09bb303642038eab097d375e7518ae7047537561268e6c9ba7398423d801507792dae1728b6b03c537463bf8a188aab03d40b243758aaa0dd2393c7290e4d155634686e90d7615526e7c2fb05b137261f883e51f1515562aa85aa9b8b014c9544dbd8aaa169a4e3c94b074d26d67cf83f724d51fa63f487831dba1fa24d6c09301222ffa29fc53f0a7615144e3453f935a14fc4da4dbb803a00bc0de49998ef626624eec08d012227726dcc24b275d361638487130c492f2604680911d79250e31883f717911fa64a18631126224bc0628631126202440478d850fd224126dac32f0471365e3848d968ba73ecc2e98fbe9b1f398c7874d8781aa117425d4a079e7a19b47a649f3940e163c4f94d858122023c19383208653024404783291c3905c634d8170853700dc01a829a9b031a6c2f74d7b8d322f626b8c03509ae05946dc4d678b8200d40fb829916ce304c191849d02c6113a6adc0910126304a33bc69d074a19da6acc1f7065602ac11d41fb906e297402d81fa9aaf527c5ae4d559242020a6a8c13305b935262ba85a49a8f037c08b49d993b201e269fc1c1160925361a482670dda2ee2234c469129a1772605c77b181517569a385d480fb2aec03e49558b72255269dc17f148134d606c8b54801705bc0054d2f81fa284222bc0db08ad34ae14281e7061934a634985c70d0907ee0fb81fb0375346e409863a9a1f18bc68482cd0e2d3436131932903ae065c1db4d0984c61eb2683c6690862115492b4d039e720fd48b94d018d3a17c267dc3fd23c933d62c3839f09e12cc6598803899e3128c24d8da699db05e40be911099d70194033806b1e312036243848b23dd068e06b824103120104104826d101a068a673c0d70dc23002671c71d0eb6160c3b843858ed61dbc11c40ad86c210e47238384809f013c0564a05940a0d9c03b4cdd89864bc266bc4c71da933562518cb4999b1b943654cc98d3617da663c6b91b4d32fe15d8cbe998b1c7c15987630e2d32fe12781ce99730634169826303ad2c7624a8f0096230984102499d86fa175231ec023255118e67df8fb51f8212540c3835f07ce2672319c639162e2ca43198b1e8c7318f458a8639162118f631a863d163932d613386cc9963431478883f5217d3296071811499433a7c0fe4c99863234ea641c49b0fb932063bd8af698ef082c1364c6f9d3e217261dc24f0496413a3dcd3430f7130d617f8756980b007c6024c178112021c7f14457848e115a602c03507553006120827497ef061c0e54be99f9e0aec7e94be7a2fa19b48ce4bdd80a206f40db869d0bdd2f462df864d0be12f3e0ca825d03ad2f3624c836d07c12f160dc843505120bc4196805b05652ede6e383bf176b004400b897896ff1a3c5bf4bb3892e1ada3c4c6990f112ec62248db8922f03f448b4baf890a12ea544c97f007204141594a2385e60a245448a22975b04342ac84f48a5b1c54384852c9757262435d868297530cb41788c5a974f036c2449338974b1d6c7ed4ba180be083a511c2f314452e762478489092e49f25cdc24318751e5e06d87969733) (q (ReplayFast.packedGroup 6 0x3f12150cfb505423f341198fcb0bfa09440a3812f028a3f1c7d78fbb0582073c3fc88bb14fa3f12150cfb505423ee40a38fc705c23f042648fb70316090c1198fcb025e05147d78fbb058207243fa882912f90b861198b728543051c7da82a106b20d4c17042a184663f1c7e583590eae0d4c7dd8fbd05761d1c557423384663f043cb854b1f9a3ef41508fb906b2362412d8c3d1f76051c7df8fc707ce18f47da82bb025e3ebc280817f1bce1f4ca3983c11d82120c743463d865e1b9430788ef1bae4c1c34e865e846710641198fb50b2718f4729423384663ef40e18419028e36247e38fbf025e05147d782d905862a8c1fc8fc4854338fc150454b9c7e0d4c7dc82a195020a820eec5932552152c7e584191f8207742e9c3531f71164e010826303b2152c7e586150c1e3f043cb8fcc8a9705147dd85930a963f022c9c06d0fd2098c0678fc509423f3436a849f1f92120c31883531f721bbc06d85930e8e10142d784bf10e622dc32486470bf23a6c2e98413192508ce20c8ac3046529f636a86468fd70f8c20183db06ca3efa31cc5150b551326250806d01223b42119c06d1cd63edc12480bb1f66061c0e181471b124aa409781451f8e3efc00e802300763ebc7dd80cf1c5a0b041338fb9046607247e682090fe218e453e87eb07b20694264837f14fd2b0e24c8fc31f8a10646c48ac29797099c47884a10062033a55ac7e90bfe17f47e08ab51f992cee2fc8fc5119309747db808904ae3ee41328fcd00ce08fc06680db09161b743de946910824dc435886b50cda1de47e18fc90b5a15842ba8fb11cce1446184816080273f3436e848b01b617e411f80cd09f60f3c4648faf00ce05fc0078fb504ba186c7db8e9d113a1ac435a866d0ef23f0c7e485111cd1003e0bf8067058600349e594012816004c0e8400d801a003c5f1499384c6264671b8fb491930f54464451191a213ec2918faf0bf215d47d889911f7208fc2888fc4932308fc12b82591f6a3ef40c582c31321144606d8510932307449a989ec92e31b744c948d1843e3f32064cfaf03023f240bc8fb1017e17e427d818b1f8e26447de82591f72099c7e68739019a03240628db31b6214bc1ea8b3b183a3f0c33688d11f664aec01c80f512e23f2c5e5822d08163b924c8c23f02fe264259dc5f903c203240628db31b6219a436285c71a5223445bf87171f6625fc59d40538bf23f1c11f805300be3b947d980d9080e1ecc3cd93751d8a3edc12e8bf71f693b167d985f903c206247da82571f7208cc1048a7c9d7b3ebc75bc2d31f7906260c4824903953ace6ff8fba950f13ec2848a869d5b06047d7812f1d572e2c7724ea784c636cc6d8803301ea3a9c38b89b90e72077a753c03304c618640ec4e918a463f22745c34f1f753a2633482049587051c7df84791cf63f1c1fc8ac293230b0c4c881d09ca7106430a8e5307b53a1e2fc85ff0d9e1b947e54e7f80da033a73bc16b1f992aee55d88969cdb022412593ca8fab01bc0908fc5016e121c242848909163f047e18fc91f9a024c5e692b10faa3ee2732c1c9269a225a72fc9d51cbd394612180db094612747e48e511f85396e09b8fc69ca3022c243806b0b66396c9e193cb03020a825c5c5b300d63ee406d804100f21e6c9b0937517163ed412181871c3a07247e682b9094612747e48fc31d1e2e240c0817d09f63ebc7288fb0971716cc7dc80db008201e43d288770f464e443cd9361171617e46c88fcd094612747e48fc31712382628484fd1f5e37b60998fc69b233ee406d82470dba3a8c13882091f6d2e2e24180db2a623f0c24e8fcd0dba15c62b884be950f04947d745f3805e06340ca8021255210647e58199082617cc2e9953d1f6e3ecc7dc823304122a1a5b9cfcb0a97152c7e24a8183ba3ed40a38d891f8e3efc6c8824305823f145c5885310aa4b149898117002607220eec26b0f2e3f3403683b304ca183c75181d903ba3a6c0a38fb7005e0a4c7d982331f8e051409782091f5e1404540852b183238223cbce3f025e3ebc7328fb9028a3eec71b8fb5028e3f1c12384951b123efc1f38ec1109e214c9e193e7258a21cc3cb82b9057a2f3c7de8fb704c64ca40eb8fb3030a08245b994508f2f01b408b81191cce05fc0c0808f1f7a3f2413180cf1f8a126c6f687969ccb38fc24a8d891f7e051c7e38ec110a64b140a28fbb1cca0af47314e65823205fc731c3531f79396e5c48e3f854214042c9488b81b201e22a5c5930fd201b471f83631f86396c2a5849d111617fc7da8e5d84ca033a445c5b3090e222a72dc5b3090e3f342fd8e5b1117222c1e14e5b828a3eec36a85fb10aa22e43234e4b8572045a71fc5b31c7e3f342fd8e550daa21540a288b90c8e3eea71fc5b3090e152c1de888b8a020a822a5c7e900da21549898e3f10a6222c2d984a31f9213f42d781451f761d1c2a54e4781b61b8425f4e3f819e08fc13082651f6e3ed40c585ff039516ce1f883ed1dca164e0a38fc68ae30fc424a88d92a620f0c2b88fc30b2616cc7e4497987c60fbc4098fc0802f01a43de897901ce005c21e49e78112279a71bcfc51c5738ac71a880f16b938d630084952786502c1df8017014538ae70e8ee504a218041f68fc7029604dc7dd8faf05822d7496981ce9c3b036c1288e1b87e22c7270ac5751d61234610488d09aeb) (ReplayFast.packedGroup 6 0x3cc16b82d31f7a2d9445b4603852a03bc16986028feb1eb42508fc1093a3f0c1b184a31f923f142e580c101ba00d400f8027005a36cc6d885f90c1e3f2c1f783bf109e4dc43fa83050aae280c35a80f71f611fd63d685f9093a3f0c2518fc909423f042e5823f01ba00cc1028fb704963ef41a48da90572238c7d747ad847e1b2e013802d019d1ad630c8a9a8c072fe443083248b973ed41218fb9049e398a2cdc49d0cf627f228fc3e30b5e12243cb8877113e12e472384591f9614c420885611f7e13442cd442b9c5e3b9420385af09121e5c2158fb90a3e3f2c2088fbf16aa13443cd87a5255a21dc2cd895b0ac215ce22c85308a3f1e5c44b849909121e5c3d28877097e1b4c36a86b48857126477284070b5e12243cb842b1f7e31547e58897299e391a215ce2f1dca01942d7853509121e5c1bc804316aa147c2158dd928123ef426886d30dba39b47e686cb1f6d134603983e30b5e1e5c0be81831f623ef40478b550f4a21dc2b9836d093238b47dc84d1079e147e24c80430b5e12246ec86d30dba39da268c3e10c1a31147e6434180ca12243cb87f4833301f46d98db10a423f240cb81991bee3f1c2d78fcd032a3edc126808909161e5c01b802106820f6c5c983e308323efc77280650a3e39a4268930f0a4e3ebc0c087f48a3f122c7e1845f0ae619b41b0887086833f347db849907963f0c345866d06824aa477243418b5e101c648407d806e0f845e681cd07ba120c24f8fc31f9a3f2404583411f6a06547db866d00fa105420c84111f8e3b947df8e7b0b5e0d84438895a80fb06547db824d031a3ecc7e487971f96077477280410c7a06040c18faf00fa3ef21a0c49f1f92120c0c283411f961b5432484298bfa09440e587f910ee2104214434187c6105420c84111f8e3b947df8e7b0b5e010c74640298b9617e43518037006600846d98db10f2e00a47d781250a3e0f5c39c83cf1d3e4aec98786031f6e3ecc7da83411dca37940c4402989161e5c2e585f90d4600dc6d98db100ce00a44698fb504ae065430a86230f5a3edc7e58089049a1b54a1a88a1113a21bc35886690cda3f0c24c8e6908a2134422c89790975234e0148797030a00bc12888d30112022c7db8fc304aa063c24c8fb31cfe3b946f281ca91a70944033848b0f2e06149e5940b03a222ee16082c31d6500a60178029030205fc7e48fbd093e38b245cc65f0c663f2a45bc24b1f6d226e245825327952266034879705761ab4a058e6d02fe3ebc099886597b63f1a42dc0691f6e02247de879b26ea22843098fbb05761ab2309cfbd02fe04c47d745738f2e3f0c22f848509710ce619c81831cc50ce61f88797092a01ac126808911421e6c19c85730c023ed457388648ae70224126849500d61e5ca01433980d61e5c3de947311421e6c1f885f91bc502c612b827f040e1a8c2598487076636cc6d8849b03da3f0ca98884f10aa4f9c9ac889d10b6184c44c8fb7049a19b447280b10d6e07bc182833902b23ef47d885731a1d226624d8fc32a6251cc3d283f10f2e085c432c7b31f65216e75181d91f6e06141268a2883db1e5c2fc81dd1dca0fc442d8fb504ae2b9c75189a903b209fc7d98fb70946126c0c2820700823f347e1824d0cda07b459c87fe90b717e43008e451f9920460448209272511ee23d83bc8feb4f2ca048b548f2f036432447478cfe1b4236fc079000e0efa35ad29f1f991abe74f82048c7b102431e464983ba3b92323c4891f89191630a81d88c7b12245cc45fb8fa651cc1e145f38a120f0a2cfc0111f6e0f142fc8ea28b2b085c13f454b8572075a26dc8a1000a25b2116c0730fd2033c735826304b23edc7da8fb90112062c55a80d71d9e08b42048fc488530944241849f09321ad47e48fc51f86102406c8bc30b2a12fa03ec0330fd236cc6d882630332065c0c682d32a4e3ecc0928483008213ec03e8fc10a3e37ba03ec5fb07ee01f41e141cd89420f8203ac2b900ea01ac24380d90a961e6ca04936126ea136c2148faf039a3ed41638ea31f7a13247db41cd87ee17fc0e6442980ea152c3cd936109b60fdc31883b3059204e47da84291265152e1f880d9112d136e2438ee50bf20fc41e181311f5e14040a48fc6899305fc736446786624c221e0c4870082102444587a510ee1e8c45c879b10b64d8406c83c11f9a1b542fd8e55097e12ec3228d9f2a620d7c7e18467093621947e488bd0b221abc35a824d1b990f0624380410812222c3d2887701b2128c7e486df1b810b4603882d10e2e275407984cf09b50b861b6809300e636cc6d886a30daa1b747e58fb90c2a12cc7518e75179a234c73442a186c60efa119c829102107760ee82e11f81077609782a103ba3ef41198fcb1f5e0f047e48147093e3f1c26481451f760af44be44c9854201b41198fcb0fd2033c1328fcd2a7a3ee4413880f16ba3f121e0cfaf0a9613242fc82a103ba3ef47e6877902fe051c7e384ff0b3e226c1e0459f85423a8c7db854b1f9a125c0ee8fbd0ef208cc7e5889d0b3e12647e28fc30daa37522cfc89d0b320a847518fb70112152c7e6849703ba3ef43bc825302fe019c1198fcb0fd217cca9e81db1f720ae436b89f70d66079c4258fc48a970a8425085f316c513267e68497054207747de877904a63ebc0bf82331f96051c7e384ff1f8a1b5444c43c18b3e)))) (q (q (ReplayFast.packedGroup 6 0x2d49e59409002e033401a811f112e0f8c1ec40c1843e01a46418153002e03bc7d8808701e603c405a8035286a4c4c0608fbd0c92054c03480ef1f62021c05a93cb002e033401a82011f82180471a87931c223eea100c52307c20f642fc83e32889030664180cd04be08047db8fcb03162a0c0518ee501823f020a9c017019a03bc7d880f301e202d401a8027005a02cc05f817d02f63f247de8c1903ba098c7e68ee51f6a03047e08b1d07ea37b2060cdb31b6208b42918fcb25820f8200bc027005a033c16b8fb50cf603047db80ef1f6203cc00b8fc1093e12642508fc90b023f0c7e6817d0ac619b40a98afc802f3f1416b8fb50cf603047db8483002e3ef403480ef1f62021c05a80dd08763f34251849d1f923f0c0be81e9286a1f6c9898a03177e1ab221dc18b090603bc7d880b5014618043fc89e728e605f421d8fc906c6126c7e140c189060b5c7da80ef1f6202d4060817d1f92128c24f81dd1f9a3f047e28ee50c0216cc50441cd82623eea060c483002e3ef416b8fb500d203bc7d88087016a07a43de87db01ce03047e681cd09323f0471b85d2895b11ac3b8443b89060efc46c83ed1cb63b920e6c0ef1f62021c05a848305ae3ed403481e90fb61ef407380c11f9a4f2c9e180dd00663f0c0a98205060a280c7e4849f1f8218041b18e13077d054e7e18fcd0906021c05a80690f7a039c9e59409278650d444e866913d6054c2b18fc9093e3f047e2860106c61ac41df84ad0871054e2418035003e10f421d836306c211647e08fbf07560f8c20988971dc9030624180dd00661284251849d1f823f247e1856314060d8c060401785ae3ed403480ef1f62021c07880b501ba00cc199817b0b6219ec35b87db002e120c25084a3093a1ef47e08fc91f86039c2b18a0306c60c2430d843c802f1adc3ed85b10cf603bc7d8817b06660b5c7da808701e603c405a80331b6636c40a985f90c2e3f042888fb70b960734334867f1f923f0c2498563002d14460bd80b501ba00d40c5830913ce27240b0848d0fe215847e193e718b219a40f841cd8b9619f438b87390b55054e35b87db0b6219ec0778fb102f60ccc16b8fb501e603c406e803500661eb40e681531f861ecc2e592b51f6e15842884153806a16c40e686df1f8219ec0778fb1010e02d40bd82d71f6a01a407880f30f5a1ef407383630da201a46d98db10cd210f42b085250e2e19f40a945258a4a16b20e6c5b10cf603bc7d88087016a05ec16b8fb500d200d407880f30f5a1ef407386b70fb60ccc06e80331b6636c47e488611f86158c50183091f6e172c33e86690e2e10f41b18fc10a4e0732430cfb10f661fee62c84510b0a15ea3d9c0690cd219fc0a9c1531f6d1eb66d98db10f5a3f24249848f1f823f0c2cdc1cd0b3637ba3d6c6df1aea3f0236fc52303991ade2d8867b01de3ec40bd82d71f6a01a404380f301e202d46d98db103d2191c7e48fc5090e12147e08fc30a46185c5e645b18b6219ee3cb8fc48c3719a42e58fb68b633f342d8811f01de3ec404380b502f60b5c7da80690c461ef40739435113a00d433d8fc90c3618042fe8fc11f962f341ee8fc308223f142b189111f7d186e3bc80b5176619a430d467b85ae3ed40778fb1010e05ec311803518ae3f04300867b0f263eea33dc2d71f6a180403480ef1f62021c05a817b279650249e181351c221b7c772462381e203bc24b849509223f247e08fc325b62f322d8cfcd05ae3ed403480ef0bf2188c382861b043e19a42fc8fcd1f6205ec1998087016a00d400f8027006650d444e86b70ef23f24365849b19e21a2c3b686930b6207f230dc0ef1f6205ec19982d71f6a03c405a80330c35188e2fc8fcd01de3ec40bd833305ae3ed407980f1016a00cc6d98db10e2e171c30dc5cb1f6e087c4f345cb840a2fe40ff42d7823a2182125c61b0c461c5a060c43d060a3a2205ac23f0066172c0eb80b51f9a092c7e082d70b96030406e8db31b620ae414a867b0bf2183c30c86c30d6a3f2c4dc80f309b23ebc2d68fc9170a1f4ca3985f307de3f1233dc5cb047e0b8601981d8816b0b5c2e5823f00661a8c129824d1f7a3edc05a81d703b2369c349834303f902d62e5823f0066075c16b824d1f6e1a041238fb904a63ef4351824b1f82172c06080bd016a08fc06e803305720b4c16a8faf03b217e431286491b4a376c7df92c5131e1e847e28fb307e21eca125c2d70b9636cc6d8824b1f8619ec7e6825305c23ef233dc03500661fec310867b052a227a170c23f0b9600cc0eb8fc504963f0c24c82d7049a3edc34085cb018202f405a80dd006a007c6d98db105720a5416982d513721c5c7d783d909b2376c1f185310fa60b8422c88c484970b5c2e5823f006610b4438829504963ef416987ad116e3f341268fb710ba1a4c6d381d8916f00d431081cd09aa3a9c07c424b852a0b5c2e580351b6636c4129824b1f9a3edc310867d113f26e40e647ad860a21c415c85cb017a03741698faf1bb61f2c9b887ad0942127c7e68fc9049a280c7db83191f6121c62e5823f10c300cc0eb42d78b9608fc01981d70b960b5c7e6824d1f6e23f412983431f791fd6430811a85af172c11f80dd00661eb425084a3093a3f147e08fc91f861fd40ef82b90b660b5c7d78509170a21869638b8885af00cc2e5823f0fea077c6d98db101de) (q (ReplayFast.packedGroup 6 0x98c00b8faf030200047e08509016e3ec407b80f5016a03740198db31b622e143e994730cf65004044808b00223edc7e183c5063217e447e81df0d020b5438b411b9f7a00047e080dd002e3ebc08d8b850fa651cc9ce800d1f6a06042848067016a19eca008e6d0b3d046e0068fb50572005c7d781810002162c05b8fb101ee00cc0ed81d714022cea006c0171f5e0034161811b1f7900360008fc102a63f3430080171f5e060428480b501ba19ec00694008237046c7dc80171f5e0b04745415382363ee400b8faf030200047e08509016a037412d867b1cc2053e05b8fb1006a00cc044808b1f6e054c7e1411b9906005c7d7818100023f0428480b71f6202d401a8033023618047e6814f0112022c7db8fc304c2054e24e867f040a058c62c414f802e3ebc05a818100023f0428480dd1cc1046e6e38bb5078902fe2498a1c816f00b405b8fb90236009c6418153019d02de05f8fcd016e3ed400b8faf02f2021c0008fc1016a0374016825b0cf6054c73f8ee51f8a07ac2438fbb029e4eba0a9c0bf1f9a005c7d78179010e00047e08067016a120c24e84a30f7a3f0c7e48fc528e60d8c28485b30779046e64180bf1f9a02dc7da80171f5e00047e082671f7a0b0c6ba811a817f19ec0008fc1016e3ed405f8e371f7102fe00b8faf016e3ed445d80be829f0b0c6ff411faa623f0a05fc001029e3f0205bc033016e02fc64184a71f7102fe05b80bf0066047c08d40bf80023f04013802d0906125472e8fcc816f009c0168033016e098c33d81d705724d5408d40b78cf617e47de80b71f96182c30780bf00023f047e6814f892a046e00b8faf010e05e406e80b5275d02fe0008fc11f9a125400b8faf02f2021c03380b501ba00d401982b903963ee464181d7179e51a43de80cd1f6e4dc4a39830902c2158464f8c591f860d8c50183c504ee3f2205bc0011f8235d400b8001029e18c405b82650cf618647d78179010e3f0403380b501ba00d400f8027005a00cc6d98db103d24b140a98b8513da3f2427d84a30b5a13644e081d6816f2cbc6c286250e2203e2000c0b7002e3ebc0008fb505860b047de83511f75000605f8001016e0ae400b8faf00ce00cc3108615126e2f3c0eb8fcd1f963ee47db82630dae320c7de817f1d3a4e4460040bf817e046c7de40bf800202dc00b8faf058602fa08dc483004e00b4067826711a103067e284891f9102fe0608fb480033f1401a811b07b60f8c05b82b9002e3ebc013802d0f2e00047e481dd1dca074405f817f02f23ef47d88e2d1f72372c7db82d708223efc5aa87a510ee10cc25d845913a2117a219c6d30dba308c7e642d79dca1e5c1f18fcb112e1e8c9c88ce683a300d408d83e1002e0774772879707b60f8c27d8faf01ba045496287a1112d00063cb80171f5e06042448649006a046c1ed83e307c213ec00b8faf016a037408a8e61258a00045bc411b802e3ebc05a80dd0906127c24c8fc91f863f140c0808b0f2e39847e28797002e3ebc0338483093e3f240c080b509323f0c04588a10f3600d427d84ff07ba3f1c20784171f7e2d5477240b7816e127c7e480171f5e120c0c08fc50f2e037405a84991f86022c9d740b79f8a00d405b83db0bf20f6405a879705ae3f2428a8fc703ba3b9426a8433080e3ee43e892c502364c4c3d08fb500f200140e844d5806a02dc1ec82d71f9214547e38433258a101c3d0820085af1e5c01a80b707b617e41ec84d509f6005c7d780b501ba36cc6d8818109125004043800d1f623ed407a824a816f0f8c16b92c50f42077477280b71f6a046c7dc82019906225a08dc0330236095c10040b783ba3b9416b92c50f421f4498983e3016a136c2888fb9016e046a288c3e3016a10ee21d807889b72dec21dc00503910b5e00b8faf05ae06047e485ab0867005c7d780dd09f6045a16bc0171f5e03746ed411b802e3ebc03380b501ba00d4365825704b209547da8fbd1f6e05fc044811b0cf64f2a100c21f1f9a18840ec41cb84ae054e019854a82374e74a05811b16de273a091d401023f0ae40ed40c18c42234200bc0b501ba00d46d98db101de03c40798fb1010e005c0a980c11f9a096c133826104ca3ee47de8fb71f6a320c18480690246047c7e086df1f92166c7e18a03091e4d7208fc01701823f3412d8fb904ca3ed40778fb104ce3ef41308fb70612320c0a980b5023e1ab415d8fbb026a3b9470888970f361e8c41a93910f3d047e00b80c11f9a09947da806901de3ec41338fbd04c23edc184818b04b63ee46418153019a021c05a80dd006a1fc4a0593e726e24f2c0f88161091a19a408f4123802e03047e682651f6a09847db818b04b63ee464182671f7a03340778fb101e603c405a8db31b6217e430b8fc10a2210cc0e540c1802e03047dc825504ae3edc7da81230fe208042fc89c88403005c0608fb904ae3ed4034815301de3ec404380b50246188c33d9468824703bc7d8801701823ee412c8fbd04aa3edc18482571f6a062c0a980cd016a037401a93e726e207c40b086690cda047e2b08c591f85030600b80cd01e603c401a80331b6636c40608fb5023e3f0412583e10246076a08fc0ef1f62054c04381dd1dca019424a84571f89030664180c11f92125c324815300d203bc7d88087016a50d4989811f1f82136c051411f82a601a40778fb1010e) (ReplayFast.packedGroup 6 0xd4c7de885b1c7622649e18fbb002e0ef20d2c02900ea3ed413c8fc5040e17e47e581dd1dca19842e881d31f8218041f88fcd030e3ecc10b929f0bce12746094187830e010444581a50fda1e8a0e9c0291f9617e43308e2f0246127c0e984a11f99074e7e486a313d60d4c7de877912ee2c9a091c073019e00c41ed40759f8a17e40148fcb1d463edc03a8fcd04ae26a40918fc103ba3b9425983f106723f240f6849b17fe3f0c3368ae71f6639d45d4827d159e2a745458659162501d63728c3d065e375c34985e68053077477287e9005217e403a82d68247095c0ee82d51dc901d601487e90bfa17fc7e68fc104b608da014c029126a00a4091873b00e601c43188d9700de0b7c7e081dd1dca01d47e24123805201c47da806f1f5e048c47f8fba824700a41a781dd1dca01c47da806f0cf63ef412780b6805308047e687e90c620774772812300523ed431482c72a96033c7db867b04b202244e48fbd28164dd43cd889703ba3b94201840b1f7e3f1c75c821f1c763f22014c12304023f343f486312a7a00a47e08d851f8a077477283f70fd200046d98db104ee3ecca29818d0e76397c7df8195008651cc3d2888a8053120c000849f09320f4c7e28fc91f860b8401d92bd03a600a2170c08b03ba3b947e284090daa1e5c032888b0f4a502443b84bf0b5e3f1c0998faf0302226c73141238fd20774772812305af3ed4a9e825715ce3ecc13b8fc105ab072c7e242c9a61e076213bc1dd1dca0f047e2412384023f340ee8ee504a20b1caa58fb70cf627249ba879b02463f0424a82768247077477287eb02450b1e12881dd1dca120c33d82771f82127c24c8fc51f923f0c36a8409178610a40be818303163ec47de8fb706323a0c0c38fb284ef0fdc50442018fd20774772825b1f8a0804067422b9f8654c4a3987a50245080624e8fc309423f04a9894730f4a10243cb812283d73a447d741c380720d941b68fbf1f860fec5d74195890e0f94563400d9f823ed40068fb3032a38ac7e6400d848601ac3cb8483000238ac7e6849d09463f0c7e4808b06c616cc0068bb7286a22849e585ff26261e6c9e18fcb077a2a1c27e82b91f8e10ec2108ee4801b06047d781dd001a3b9455d8b88832b09ac7288eaa830b09ac7e6849d1f86128c7e485b306c6022c0c2806b0f2e120c00081c3031a06547d98fb7048208247568811286a4f2c09e86e128fa4f0c72b83bd077e19bc54385070a06142446a8faf060e3ada0edcfb90dc2320c25084991f9a3f0c0ec818d032a3ecc69c8fb683a306040c18ebc8397054c7e484890f2e36cc6d88ae71f6601044d484a109323f347e181991f96102436a80791bd61e6c3d28fbf271a21dc1b284bf0b5e3f1c20783dd09f6146c28985191f5e4c3c0c08a6b03bd06660cc864482a7127c0a982571351054e0a98fc7080e127c6d98db11f72072c1f084fb0a4614847d782010f364e340ed81d90572098c08c817f1f79072e0a98fc7080e1e5c01b835d06ca0db47df8fc3090a3a8c4a48fb71f9a1b746ef4153893e3ae40a985151c9e3efc1f08bcd082a010c0188fc31f9654f47dc86e11bd5054e1f184091f961854727414f990628f209cc3651906391c25f8fcb0dba37f47e640e59f7e010c20384331bd63f0c3d287a32722090c6418e2f179a13ec28f8fc90a4602dc7de843304e902de7d7817f0e4902d624a8247190602d47db808913223f1c1fa93831b423ef41648faf0a0205fc6e940b59d462642013c5c10be9005e28481391f5d003e036893c801b13f46f6400180023f046ba8fc50cf600047e081dd0b663b9455d80011f8203947da85b3005a009c0078fcd001a3f249588fb903ba3b945cd85ff1f9617e400b8faf016a019c0a981cb0cf6053c42b817f1f7a308c37184a3016e3ec401a8b89077a3f0c1af8575089e3efc235822a801f07447dc8153002e3ebc0728fb50cf602d40008fc10c02003c73141d180023f0407289908397054c0728fb500023f0400b8faf016a19ec0e58fcd0c02003c7de825913263ee20e5c15301ca3ed400b8faf016a037413382611f7a3edc0bf82c315f5054e33d80011f8213ec0728fb5001a3f2405a81dd03963b947e68fc50b662c72091c8970c91039e24d80ce81cb00347e480171f5e019c05a80e5019a0974131825704ca3edc7de8fb91f9a02240bf8c830f7a039c0a9827703ba3b9409185f9002e3ebc03380e504ae3ee464180b504ba3edc04482631f7a05fc9e593c3016e3ec407b80f500023f046d98db116760f0c39c83f703a1054e05b8fb100023f042b0857511ca3f0a091c0e504ba3edc04480b504ae3ee464180171f5e019c1318fbd02fe1ef407382651f9a03340068fc9016e3ec40008fc1024613ec08d85a51f861584472412381ca095c7dc8c83002e3ebc1318fbd02fe09747db8089016a0374019812281cb03947e280011f82005c7d780dd0066077477283f105c217e41e18853258a392c0eb40e58c9200047e080171f5e13ec7e2800d1f9219ec05b8fb101ee03d405a80dd006a007c013802d006636cc6d8815301ca05fc7de81eb0b4e058c2b5834906a60b541638b8b069a2e1c54487171f66178c70741eb89f616aa0e8c7170c163f2a0e5c4a30b55054e0068fc9016e3ec40458fc30237126c6a4400d806600347da811b04c6152c0068fb50236))) (q (ReplayFast.packedGroup 6 0x5e40c08fb11f92023c61180cf0dc60c443b8856b02cd01060018fb50112121c0ee8ee507e2005c1218c83005301949c3400780063ed40c58089090e077477283f1002e090c6418065270e077477283f1002e000c7da8243190639940bf8faf00063ed415d81cc8007005c001823f04ca3f347e280611f8200a42fc80068053077477280171906000c11f82651f9a09747db8fc500c23f041f880411f6620547e5807d018a00040148fbf008607740568ee480c301f47e2800304ba3edc1328fcd019a005c64181dd1dca028c5c986151f7e38bc0308fc2814701f400182651f9a005c7e286dd04d607747728fcb0dde1024568407d800609947e680171f8a1b74245825d1f6e02241318fbd047e03140388c8303ba3b9400083e300823ecc0c680a31f8201f47e580b11f92054c2fc83cf03aa04947d7817f119102c60ee8ee500ca00040c1863d114200ec43781c28147077477288151f96001c2fc80a3015b355c05640a39b42063403881dd1dca000401d804300723efc1c6841b086a06f405a8466800f20540038fca80fb0774772861500fa054c7e44041808208244ec402980e2063402f85eb1b4200e433181bd06d60da439b828905ea3312001cfc500e2005c641826b03ba3b9403280291f961fa43708409019e120c05181db1f8220547e68185094612740ef8fc91f860ae40e8808b00063ebc1698b571f79000e28487f51712000ca3987a50159028e0ee8ee51f96102400b86e104d6028c7e08621079a1bbc56840a38bf207747728409002e320c40a81231f9900a600b80291f82028c2fc860f1f9a091c003c6dd0162320c0ee8ee5015a00ec0038043008223647df8fb310aa17ac0c693910376081c13840b18dba121c0ee8ee507e2320c3cd87a526c221dc2b840a380523f0400b826b03ba3b9474d8fb3008202b43d193911b2207640c289a8805318540cc8615094226a200bc1dd1dca3ee40148fcb01463f1400b8fb504ae18540e540179f8a1e5c7dc80a300e6005c0588fbb03a6552c0c48483093e12642508fb31f923f0c7e6808b1d76094498981ec83a702c47dd8fc50f2e3ee40518073002e00a47e58fb7011209244e4940b2626074c0f480cf0906127c7e481ed826227947d741e99f6e024c49c81e91f85074e7db80890f2e0774772806504b609647e68fbd0c26226a058cfc51f72028c039801703ba3b940588fb303123edc4e493750f36074c0f68fc30126033c12d82591f9a3ef4245889883db02c47d981891f6e3ee400b89c926ea1e6c0e98fc5014601cc0148fcb03ba3b94216848511323ef412c80cf127207a6304860d0d163f34336893a83a73f147dc81dd1dca120c44c8e6283133f147dc80a300e600a47e581dd1dca552c08f898f09321b4c7df8fc30197010c1fe8dea81633f147dc80a300e6005c058879b26ea062475d8fb71f9a1284aa540b183ba3b943cb94a481473f0400b8fc501463f0c0ee8ee52a6251cc3d283f10f2e225a051cfc50196028c049953d1f6a3f0400b80b11f9a074c1dd8fb683a7121c0ee8ee507e21e5c1248a08823f09542ca40cb8146024ca9e8fb51f8a3f040148fcb0dca3f34058c251023d028e7e080cb002e028c7da835906a63eec7de824f197e1fe4a3980b11f9a3f1408fc1dd1dca1e5c70d40b183ba3b9424e811f1f89028e051876f0ed602c46eb41a5979e514c11d40b180523f2c3078fcd014609f47e28e6304a600a400b84831f960774772879707e202c47e487790306251c9e340a38052005c24180cd1f9607747728c3d04fe3f347e2879707e21e541ca80a31f6a061c7d980411b3e02b43cd93612a623f0c24d8e091f91061e57394530c962f12065c0171f8207747728fc50f2e0fc40658123893a08aa065c4831f82077477280171f8a1e5c1f88795072a36cc6d88fcd01463ed40658fc309363f2419c8fb7043a086410e899b10a1032e2418fc1002e07747728fc507e21e5c1ca87951f9a028c7da80291f9636cc6d8842d2a6212949e19473016221cc3d286d30dce02b425d87710076010473d8fb30bd6089421a40ad87e2222a03ac3fd08be37ac1b0888b0d4a1e6c421843880c319b4248804307fa117c1b080ad1bbe17445fd401780ea3ed42fc80291f96005c36986e504f609f47e68fc504a218047e080730196048caa5835300c1048e24f84991f923f0c045807c81971e5c10f81dd1dca01940918e2f093e3f0c7e4808b06a63ef43bc818303d21ef4a428841067a1acc6ea83050cd2262c7db401780ea3ed40148fcb002e30f413f8fcd047e096412a80619f6e3ef40ee8ee51f8a1e5c245885b11320d647dd401780ea3ed42fc80291f960774772806504f23f143cb81a5002e3f0403984111f7e010c0308fb7011209240c5807d1f92127c067808f0062024c7d883e11f86148c242836101963eba03ec4111f7e10547e381dd1dca13441a0406180523f2c208807303ba000410b954b00c20f1c1e5807d2579005e0d283e3005201d47da8fc50f2e081c2fc8fcb03ba3b94300848703da3f347e480171172061c7db8ccd042e3f0c7d9804100f21e6c9b08b8909fa15747e341879f921e5c0ee8ee500ca0224124818b06a63ef40c185e7286a19a451540179f8a121c1d983e30f2e081c0148fcb03ba3b942e881871f6617ac10b8fbf084a3edc1af80890492) (q (ReplayFast.packedGroup 6 0x13ac2c3876b09ba0f341fe83f121b6408c91a81810a620fdc91b816708ba00d465b8cc107ba088c2c88da700950f3626e84eb07ce13a438e9025079a48e41f5913b02ce00d407a90e1247a0f742fc824b13a6465a1fbd1390202408a14fcbbb056e0f9c1fb829f081b41a41f083fd20d50fde8b283e107fa45a214fc29f152d0f9e8fd83e107fa48021f0cc7b191a164464443cf8bbe29021e6c17d02010f2e341868909423b42080c7af0fb204021e3c1791949094e1299486878b15d495a43c18e0e29ea05ac0b5077f37e41fa83ed07ce3e1205ac0b5077e10041fc8f8e877f493c2038f80816b02d492843bd884e484a1ddc85908190e6e3998b8f1fb225941328e92872b042c1cd84f486d7128c36643698e6638c205ac0b524d1030619780c086c303f427343579a86055453a434f869e35cc3558d78869f1a9c3548d6e838f35dc6bf86a51af90466042806501a2245200ac0d1007a21343cd938d26c202140328181092623b42849389002a04640e383c486833634a3f8c36867b0a442aa43398e7214ba188c2f3151204249844307872e1b6a182c58709e10a6e14d837085eb195c17842c985ba0b7c13182c885e31a542f842e1865a0bfc15887090ea5009e347802685b7288c5d442d79a42153c67c42d585f63a92169c74117710b1e03989be800f124400342779f0a11747c1425d83ca43aa12cc25904ba2b72138c37107b10976562825906f62b2a12cc9b31589095617e83b6846f123c738422d80ca0d5a112c18b0db2257a10ec0ed1061030e0618a1f063907ce197869919c5015602a80aa80971d94025855b0a9e349a025c7650b0e012c2ad8ce080971d94025855b03e5012e10e87650b060894025422b85ea4c22025c535043e156c6a28d7708621634263804b2615089610e876509d6160c10f855b095635142c680b117720df437c8d6a843f156c6b1421d8eca156c6be421989b2135c94d42098d1208ec24e8d1c840311946b141f18d22145a0f6c5cf008107ae7ac91db07fa475a0f4c033003e06ea0f3c69303ee0cac11d41df8eb238ca0eec55d0e6e1d520edc699144d074e35e8c2c83a30cc44bf82b4839b0e841a541cb865a385a0e4c32d1752016c5af41c38b920f54312419980b601440a64189807204145b0418585120bcc48c4175851216fc3f2867882a70cb41448ba905e22d7c1ad82db00b63a820a7c09300e20994a9540e78126039a09cc76d06b5048e2c68d2481d734b440e8d4281cb1c1c38a82dc819329c42de8604818309f41ad40b79f4a3ea43bc8f7c816b37e41fe8f90816310c44348cd6815b0a140d08d2b03ce3a540b782a4814703f47f284e680fb1d6c2c280758e3e2d22030c39d0a19014e34981f70d1101062248c40805311bc0ba401781d6059a009c25728a60634573827f178a1be402f81b7001b0cb45af400786c21e9a002c5e70d9e1274344400388861a446d3400183ba3b9400b80071f823f140098001093e12847e48fcd03023ebc0998fc7080e16bc6224001800e3f0400b801300023ebc0bf8fbd02f23ec4047807303023f2460c8fcd1f8a355c020400180523f1400680071f8201cc00b80031f6a090c0ee8ee50002049415c80410f364dd435681c9039e3edc00285f901222f345e080cf1f863efc13080751f9901060148fc5000e3f040ee8ee5002e320c69a88971f7e0f8c1b283d880533f140038fc100e60774772801700063ed464180291f7a39ac7db80410bf227249ba879b00a6146c432405383ba3b940018fb51f8a001c7e0807300523ef47358fb7008217e44e493750f3634d47df83cf00263ebc0bc81811f623f24047851d0a2a033c02980c8808300a47de80131f8a00340038fc100e60774772801700063ed464180411f5e05e40c08fb11f92023c28a8c191f8e3f34203822d112e3f2c62a80e4808313ec7e2800d000e3f0400b8c8303ba3b9428d85231f8e3f2420385af0856053c7e18873097204e473d40298026001c7e0817f030607aa009cfc5001a001c7e08073002e000c7da824303ba3b9464180411f6e02440098fbf00860ff469a8b990f46022c9c88fc30932033c1308b5d1f99004e0208fb701223f1400680071f8201cc00b80031f6a090c0ee8ee5190601941b280292796022c7e184991cd6033c7de82611f9a01842fc80130dee0f8c4094061800e3f040458fc30932000c7da8c5513d217f47e5402980823edc0488fc5000e3f040398017005201841ed8e6b019e0f647de8261002501860ee8ee500ca005c64180031f6a090c0038fc109323f0c24f8fc91d1e202c7e284a11d6a3f32020cfc5001a001c7e0801700063ed412181dd1dca320c032808913ce4f2c2fc94091a6a3efc1b280291c52115c7e6402983ba3b9400b83e3029d00367e286471f92005c0018fb50486320c0ee8ee5001a02dc7de80071f8201cc24584851f9a3f0c0498c18801b001c7e080010faa049429180c0800f3f141d9801700063ed412181dd1dca320c70e800d07e2121c7e68a090bf217fc7e580071f6e024413080cf00de3ebc02088eb005101060bf80611f79001e0018fb503ba3b9400b8243090e320c1f88a090bfe3f2c2fc8e1d1f9a0ecc006818b000e3ef4133804100c23ebca93808f01263ec47e18363143e053c33487ff10be07c40ac843c80c3099c0008db31b62) (ReplayFast.packedGroup 6 0x3a640528c6f203646f4022816f01a6082c6084065856e418c52e80851b2644c40708087053a09140bd8065014a406c022816f01a605748de88511d02462c1308069245203fc3df87c300f622846e187ab02be125490e80a10ac215cc909406585660adc9848a5d010a418c1a781af1b2644c4761806500f304bc7b5406582f609140708087053a019401f80d700f21e6c3ce88a1269603fc099816f2446406c081920d17760b1c2379213091a4872042ca5d20c6434c03380df010a06948ed832d26120adc15980a50e2606441478207044208c42aa8383237a44c49118089048205e40a38f6b007e035c10b82250612462c0388da103ae17e413292290d0a05843ce87cb28d201e408a849509220f8c27d9213102648720b0d3e726e207bc0b0866d0ac2487496c8ba12426483424a8da4842f035c1209201265226bc8c541a5810a51340d24085810a069619682b6810b418c80d804521a6037c52e829d010a081c19882b3051e0594898816f034a476c0698c10834b2974042833105660a3c0b291312612081c8698229042e06948de918b06a608949004085a0c6406c02290d301be0a7404291db0026462c1a992011b061f2c9a580ff02de44c46c58e0a810b418c80d8045010a434c52e829d01a60e940c788511d022174130918b047e4804914817f05860eac898816f01be2f1c4ac43aba0c6434c06f8a5d26824ebc248849707550e9680d906314ba0a748de83a502de44c40b280f51c150eae912857524390e9610580d320c6011486980df18210e0e06f829d00ae02341d2806d27b2278c6ce833103520f8c22c8a8906ba0e24906804d0206137c1c187c6874b14d4088898286ab021c02681030f7e01ec3c383550316462a1aad329179e480461b91bc869f0cc415b83e3069e02ec7b5434f86620acc15b81af26123b0c1a7813324450d3e1fa840124260b1c90640ed8e2e0acc0768e5e838f0d3c0e342e78e121c4c31342d788fa0ed423b42c98c6e16e44ce42958a7a131c2c68888821f00d4011810e843f1cf410f42238d8a369a10fc52f040b039413183c0840303445f641ff8e260b220fac713052a1d0a0e6cec90549066e38487010e1e1c54357419781e20492085c1650afd02c6039829301621e0c60582810a6a153c2ac881307b2127c2158073051a0a4c14b87130446066c345870907ba065c153863101621e0c10f854d018e042c6988d5d1746312c26382e70e92237c40c94ad285616ec07d81f51a9d042e3bd80b18a9e156440983d9093e1c4c111807303361a2c149855b0a6a0a041d980b1039a042c6538c8505ae2f5a085c54f0ab2204c11183dd07b2127c039819b05261c4c215802103221a2c05883b30a6a156c08581cd050213740ff83ab0402081465e8be505af1cc4268420589560d54683858d06fa3462100c2d719b635942c684ca83ff153c2ac881304460f6424f807303360a4c389868b016214d42ad81cd09661e140ff82011af107fe11183d9093e0a041d984db09aa13420e6c55b08562c02085c42b25ca19e433985b502161e1466f410b8216163457a410b86aa2c92058c55b161901ce2a7855910260f742ad8073084e2ee2039c10b00e6153c2ac83d9018e041c24f80cd0446204c2ad853505020ecc05889d719021c8c26384e7039a325c1d2859725ca142c64788e111090736263871305021c541d980730b1a134428584bb040a07fc4428557295a073433b85bb18d1139e08585590a9e156c03983d9018e041c0588c81098e1c8c29a89d7093e0334111871305021c541d984e70b1a13443c2850b097608140ff88850aae0a8ca5681cd0cee16ec66844e7821615642a7855b00e60f64063810701623204263872313ae0f74111881305021c543bd804b09ee0de40fa8d4f0b7619042ea41f580e607d43c08d60843f1dec68a420185461c542c381cd0d2e02a423e40b193ae204c1ec849f085614d414083b309b6131c0588201043e1ca425d850b1996221497288e11a9902c6039881307b2031c24f84db019a088c29a83b30b1a02c425d84e725ca1dda058c7150e5213540258caf12ae13dc0e6837901623382273c58d098e0a0438a83b300e612ec268850b040a22142ab94ad039a16ec66944db9a261dfc69344d58c7e1cc460d44d1898e16342858885111e52b4948866b0cde475225dc4c70f310e9664a8c7d192e32446338721098e165c3cc40b18b1a12ac05841f58e261c2497286f90cf2192c34a83a50156189c69b86ef12ae0694009410b8a9e15641ec8813093e10ac2ad81f50a9e156440983d9093e10ac2ad877f02150406836913d0202409a085c6c91a89041e083810b007112ce2c384ed021611e4726847684a7060c1294493892617ca247c3ef1b9111ae2228d7088cf1a345d5415d82f605721cac5590729077617d81dc80fb1a7c03e41c38e72070a22fc221117d115e02884348887127c31c443d8b0e225221dd36f121910e613e8788886713f45c643f78d320fda215c5831be110a63478c3e884f1a346634425810a305a20dc06d16a110561978b3e8823122c425440d8e6625421fbc32f147d0f9e2c285d6879b19042b4436f86ca0dbc27b429f8f6e161c275829f1eea3c541e68f770a1231ec1f28f7a879b14c47bc8f7b08b632dc660859119850a7e275840d0ede161c275829f07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac39d898101ee0b740a780e926dd022e0c68051037a17b45e794531b6901c60278413031a014419881b116c2075c6d082651b0a0514159404f94160034994814500c1011600987e908260634028806d026a0112009c0dd002604bc883404581de0e7421a81bd06624c2415981d71b4209946c24013827601440c6816304ca3a4c5b0816304ca3a4c0c689490c3217e430f801302be0f8c209813b01ba045c24380511bd201b41c685ed072e022c048946503ea0e74485807101ee0b4482191012192425c15080db109e1ea40228fdd0442013a022c04502de39ca045c18d02c625242fc801302be0f8c209813b01ba045c243808b011e023409790432202432485a90971fba0a8406d8045041605bc4b9884e811717b41c6816304ca3a4c0c689490c32004c0af841301ba045c0288de900da07d41ce808b197203cc03b89c081170e741c689490c3217e4132848700d60f8c70c9101219242d4485807101ee022c15080db0482425c9e193cb0fc633b20b1c01302be037409d841d00a237a40c6806d0dde058c18b8ea303b2288406280cd140a2d840ee85e507322dfc1ce890b023a443488090c9222a42d433686dd1af2347c29d8cf682c7004c09d818d179e36840a28163065a01440bfc32f036d058e2098d8500a20acc0db81bd0bda0e5c6ce823882c31b740f7415f82760634028836702be058c5e781d71b4203340b08435037a34a4198845108de11b411c416186ce05820b1c3670276063402883171d4607640668b6102c30e5c5bf845082bf0d9c028806d031a083c0498de904ca127474993c912ae058c1cb8324802704ec0c6805100da2b9ca29825700262d8418b8229071a0e5c0af8383093a31720afc051083a03740af9453027606345b08399072e0e340098ae7062e18640ee8227082637a4036835906a604bc07480e51fba44044e0833908ba14fc4d3415f825e443208bc12f21f5037e24586dd097d037609d841d08260f8c0c6806d022203745e7945303ae4ca46d0929704ca0ce408b926d20f649dc8f691cd2482051406f848b01b605fc90c82bd1b71045e37785f900ce045c243815f02c214041e193c3069e416482e833f20dd0d3e69d924d23be1b745794161a106492c0a289df2459057e24387d3273a51cc1a785010785045e8409283248e4a242808d3b092a17ea06ec13b083a104c1f180511bd2063403682b901ba4204941926d1da614046a38b610fa60e342f6839728e62e2493d8093041e07d40af816313022dfc79581d881bb0ae409d841d08260f8c0c6805100da05842538ea303b228844a480c5019a2d841c6839716fe0e7422880dd022e49dc8f691cd2482122c06d817f1b71045e1aa81171bb614040bf924a86ab121c03387d3273a51cc1a785011712473c8f8833f24850d3e03391f723a6492c19fc0db0991058620e83e300da17e40ea8161090e0d3c3e99473067e124c1e1850101ce4a2a1a7c3170c320ae409d841d00a237a40c6806d12b22d841a78d470a023b6c07b914c869f37ec07b904682c30c5c30c81d50bf20ae409d841d08260f8c0288de9031a01b475f927120f605145b0838d0bda0e5c0b080f7228a0e0c0bc89590fa621dca399267090a1a2406f927100da0d5427f834e8707024c24e844f03ea01c21aac0df24e201b4344926706aa0d3e93984a3070636fc1a780d5206d0e0e4d58cd5206e1b4c6c340f7871a023c1ce80f7138105861cb838d1d7e1cec088809102c207d41ce89c124ce0b7407b848518324514676927309fe0d562b185af079d0d3e19f91cd2482499c2428db8867f121c19f43178e7604ec20e841300a2260418b8625086a1dac34f87110b9213cc1d7433f87860a84280927e862f0c5c192c18d00a22d8218bc98108261432122d3090eda17ba030ca0b065a115c0c6806d048a04e405d813b14ba4c2415980831b420a3c030424580a23a82118c2fb0e6e23e2112c4751b5d085e029849d16cd07be94a8d5f1a4614dc67e41a59a96345c2c88d688323059c192407180e200e40ec81d709b20cfa0b1c49d12921f7426c86b482c312745bb415f81262f3c751873b12ae3b6447e84550c06058c26c80f882bb10642c9413781223b8208ac3170aa9040e6358cb306fe333a07fcbd318060ee45f740e1aa460cda052c58f0b1a321a050c71d1679027e93291c70cda4962042c5470a8a2d0203dc887154101e6245897080df4a1436b91f280330cb400c4065808a034c10580a08033418c52e80851b2644c4070806f053a4c2415b82b31d860644147806523b651347419453203646f48c5804502de062c034807900f63dac00c835d0072017c906835f2426049428d87c1244500660708087003101ee831808514ba364c898808701c24c2415b82b31d8601948ed944d203605bca29918b1d0646f40c5806900f60a3c0c887090e2a01bc14e8e971d32014405d841b026e34f41ae9223073a0d54906407b808a01bc10381af12fe0d743c687ab013e01e6068807880cb0acc15b808514ba4c247618d93226201bc8318065240201ec0d7932912fe462c1ae80ff014a035c03c40ffa0c6011401f804d20363dac9068bbb07124aa2052c20701c20a74050901b044246f4282879d0f1e01e2050c0e102de304203dc2b3010a019490087090e2a0adc8318a5d1b2644c4070829d1d2e) (ReplayFast.packedGroup 6 0x1c670f8715021a0a3c06f80c5039606bc01c843d065a0bf413c826704c2045c09c82391b5e01c2079c7130e121c3c38a862b0fce3612078c6670cc603040788d0e81bf0cb408682fd2612218c49740958cce18aa007c32d021a0bf49848863001e24bc08681cb1c3e1c5427a805f09e6161c17e8863051e388c07787091c420cb406280df00720e4c04a80f305a5046e02f8d3c822f033412d80e082231a0c3448261194103e612f819a81e7017c07981ba812b072c1478ba100be0b1c3b593190e260a041968095161903de0668348812b017c0cf81bb15be0de404a8c9b1472322c07c80f7095e32ac079cdaf01e50256255809514ce34cc0aa914922860fcc8a3914b0862199c33184271ac90256255837901f211a404a811101ee1e140798d4082230254079878514e503e631881db00a103de0aa85dd114622ac416886b061a118c0f084310d12275a07ac9cb091e3e52077c2fd10c6387c3848e2101de2afa079c27d0d32076c15182390d82198a077c78301dd03c635f952281df0bf44318e1f0e1238840b940df872a2a241c5814e818b0a3470f40bf9a7e2a62059ca511496165c531408b8daa1b848fc408790120842028c051118226f458a40519652190c569400780a2001c954406d86c203f40e640119ba6004423d40618112021c89340078276001a022c32b0639004e39e852f12461c3438a806c800f06340228da100a22d8451080070222004c00682f7036e0184060865b177101c626784f680d70d7c035406d8ee62cc2022c1450089013e28084ff23d5013604380be808b0144022890302da2ee2022c013031a0144036808b009e0a240eb80c504ca01c2003c013031a01440368007008a04a409a804d0116013c0788289055a075c7618a8904ca070c092404d826a04a40c6805100da36840ec811d16c203146fa804c808b04ec00380451b420634510801300a22d8417b8061955201361228bdc808b001c009818d00a201b4045804d00c201140eb80c5028a04ec02780719b0a0f244bf406b80d612549e24061831a004c003808b00a24e0c99482cd0276013a026c04d0026001c3108422809b063400980070116014420b81430296013c1448d8504ca075a022c73b01bd001e0268709000e19640384007831a03bc0ec80cd000e3684026873d0b561cdc16587050e121c1c097823f018a0ae44a48a211d46129c210815d00260f8c028865f0bd203d45ac80f301ee060c07c80b3011201841978239015611640229109220643d48768253086651cc41f40f58cbe2dfc2d580f5006a0ddc0c893191d6236b422c8cf501e603dc07c80b30112011409d8162808b16bc887804521ed03d603680f5007103e686185af218903d609d89b1268203e2026c12f031a03bc0ec80cd018a28846d0842102ba01446f4806d01be06f42f0804d01ea0b1408b85a881eb033410f85aa816742bc85b8161216101360c6805101de3684510812f01be06f432c804d000e10840ae80131cfa02ca06fc28905e60b72059c18d129228840ec8ea31b42129c17b89b1066e081416e813b09e2155407980f700c236b42bd8163040e16bc88790c521261b743bc835701e9013617d865b05ba0a240de4007825e03bc0c6813b1292288425383e3009a001c87090bb01be439a026c2f71b41001e0c680ef12923a8c6d0805102762d845bf85d103b208fc06682b9094e10840ae801307c6001c86190bf218a40fc85690bd21962034026835f09be0e1c4248845108e16649b0887304a60cec0ca90c72116077425c84b7016651c2003c0ef031a04ec4a4815d07c6001c87a80df21f9001e0ae842101de36840c681d9043e04ec4a48ea300a22d845bf85d1019a0ae400983e302be442488190ed215e41041af84df009a0e1c42488450b32210c129833b220a42440ee8007023643fa0eec4590156385402a415f827610840778da100a206345b089490ba2004c1f1848701b6037c822910f21e601341af84df070e211c43984b908b211840558fde81bf036c0c681d9047e368436e80df10ea4e441398207001a282a077c051031a193c077815e82ff42b4865866d2181045e3ad811682c74424881909121da42bc820877909be0c24619415f80a2063432781bd2652514c21a833105fa0d6a0a7c4cf1759045e38b80dd89b2037207bd10b220a431c0b0911281eb036c36e92cc81e7438485d90e302c2439a06ec4d70071022e02881bd0b7e2f7202ac1e504ba3f5c23090fe809f013c159876d0a19011603580788027107c00987e900a20634036812f00aa129c6d08a2112921bbc0ee8633071a0e744ab81450276011416e405581e60e5c6ce80f7083e0154079806d031a004c3f4812f0e760144209808b071a255c07a81b70bda18646f4814501ba0b74a9186c306a608e46cd8b1081ef107c02a80f300da063400987e900a20e340bf80f5865a0c42079c05100aa0634077c13b16c1022e39d818d1302189421a81bd0b920cc418840558826107c0c681d704ca361402a807180a2051409d804e80ab104c0c6841f00da075c13280130fd217941cb839d0c4a04bc0c68051008a04140db80550115011620f8045165d013e0c68435037a0cc41594045831a01b400987e900a201c40de839d01ea0e5c2f685e5009e01142098de9028a02ac04580dd094e3a8c6da40dd872e)) (q (ReplayFast.packedGroup 6 0xfc400c43579aa634441dc8c92845b08b41aac13f11cd08b62f382fd065a0dbc1aa822d027e0d6c18e82b3056e04cc38487510cc206c413f8019019a08fc25884b507be271486c913724360134919422d85fa0cb41ab80f707be0cb417e811506de179c3308395027e04cc0a38353138a34348338f730306006419891dd00c24644919803f09520604116435585fa0cb41aa82fd065a1d44330813f028e0adc2f581b1071600641cc835b04fe03341ef838e873303dc1ef839585fa0cb409f8147056e00642f5838f877a0e367d583e51ec90e2e3bf8cac86df0bf41968e4f027e16ac15980c7019a1c243a8836f0cc10e2607b85aa850f28b451b8a4d14da28cc522828712350e1e05c872b124d0dbe17e832d06dd0e0e4b388a3111a0e0c43d8816870733946188b7519d10dbe09f82b3056e039c38a8713051e2a340ae415794ca29340ab8a4486db0234049847886c32ba458a815715e50d7e3ab83578ea20d56384813f05650d3e09f800c869724046544331a1b2434c36e90b8859f31446108c3910da313215ac4a10a55074619881d111f606c43c582b102120b3a0e8c1b10d3e0ad40e887130ce107460d888fb056a074438986f2863b362c18e43418d320b460488dba859f0e440ca4171841205740b842478d3618b46644129a6522f3c6ca40ff825203fa0c3c27d030d05c61048170822f0cac08b42098b860b4207cc31501f1065e1678196837b08243424189831206f20f7c75d03dd08b606b822c81931aac0644079848e01e219fc64d0735038e071834086771a4c6ac4085810a258a0f2c56503c902164d080850a922d3219cc7130e121c541bb8b910c5d022e8e9922d157246ca037c08b00dd0cde1978699188e10e2062c331018903ce38080f2864b005c46d42a98552138208ac115063b35b4159431981fa130218bc94307d23e041fd8f8e8623273456a430d850a01b217dc77b15610bce0b1835a85a30e446c042cd873e3602165cea312921a12162c037004606ea094c3cd02520f3456542ad907a10ea155c14902660b7a083c587055613cc278838f020d0aae2c384cd02aa041c1d084f8848b08d4122823885430a441a18c491b3507560ea827e839b130c07e81cd09c50a7e269821484f315443bd945684ef0f842c7859718f909ce3bf8c8e84bb1b0c36280ce84a705bc629424580ae06f2120cf631bc2404a09bc13708ba116c80a4137a416118480c40f181e2265c22d84611de5046e155811a80e701cc09b401380e6004a06ec07301b9038603980e0801f01cc00740ed80e603b2083c073020d089e03983ca82eb01cc0ba41d180e6074210cc07304310626039818881cf01cc073421d80e6087210fc073114d085603988b283a701cc0e9420f80e62f2a102c073174107d6039952283df01cc4d241e580e6176a0eec073169d07660398a88838701cc107419b80e623d20cac07312fd05c60398170832301ccaa5418380e639aa0b9c0731b7d05b60398c1882c701cc975416180e64aca0afc07312d50576039929a819f01cc067403980e600e20aac073099d01d634f8074829f1a7c3eb41398f062f4a09ac5c7166d021e76f8087115904a631a8acc823b01cc5d88e0308921a3418c8c190d0d045e0fb821500a50446088831917610446348844900821a1c2e38c22821b380c38885850892010464c857c820301cc30e40f586324d02078c2771ddd037e1f591a0818b06c434e89b681633bfc7948eed1eca3da40408f6e815b1a5c7064073925a1dfc4a2402b898600aa008c509002101c639987528097228c456882d10122084056400f80e2037c70f828f0e2a031408681cb065a0bf400784f700be00e453c8d3c801f02c4038800f0a9e15640868e1f0e2a1c24710828f0e261c3c19682fd261203140e588630e3a1dac2c3858309d64c642f781bb0046015c03980f30b4e03c402580f50ef603fe5698b170c6e2c7a07ac77b08ca453c81d908502de285a078c111089e127406681fd0d0903be07a8fa116da49b2058c0711c3e1c54196810d05fa072c07780b109ed03be02f85eb1a7902c617e8863021a02c419693091c3e0d4c3848e210ed62532058c071001e153c2ac8535021a387c38a80ef0e1238841478713065a0bf498480c50396218c1ad8937017602c45348813174213dc1a5876b0b06513498c8133187a18bc342804b02020cd4078877f01fd040602585830b4e14d408b80f101fe04042c7811d227904066d6858309ba0a7c080411d82aa1dec51741178b06078c08b829f0b2e163c0aa8a4a81630314196810d05fa4c240e58e1f0e2a1c24710800f0ab20d6c49b80df00e20a3c38980b1023a199c33186e50c5d04762f58377253502c6007854f0ab214d40868e1f0e2a03bc3848e21051e1c4c387832d05fa4c2406281cb10c61c741d980b1087a0dbc3b58583066e044498c85a7126e02ec025813301e2044c19a811703c6158c14f4117a25a4484160908e81e318fc3bd846517e62f945fe84bb182901c606f8e1f051e1c54062810d03960bf443181af007210f4038836f06da03c43b5871303960d4c5dd83cb01f20e12078c2fd1c3e1c24710811680e31c7417e8e1f0e2a1c3c38487131c42003c2ac80df021a072c0d880f100e21bac5dc407180e20cb408682fd2612387c3848e2110c60d2408bc0c11771) (q (ReplayFast.packedGroup 6 0x40e40ab92610f3a1ea40249282813f096404f4173a3660b0404541578636157c9308fa71a6a4a0a09dc13b056d03ae12381d10722020c0ec40618c220dc495e827080572ee4196806105ca03ac015835e826f08141b381ad0759005e03e801681d70cb405d838681b303647a3402b865a0184172802b01c70adc052c13f05c1023613b83e1014a325a015c06105ca038c39987530c9a067c318832d0e3e02340b9813f0266239c159822b063a1c543878713051e0a34a2981970c1a30f40d782ab04b60b9439987530a6a1b3438a849d09464af42c0833906f200ac0ab80eb026e2dac1c18c0c80571e140154197a89a1934399862f10260cc422184790b02162466c82290d4105ce1a9808c829f24fc76f40d99e820f947a1408d80c20b9407187330ea60cb41ad813f056603e4155864d065a0b943998753027e0acc387871f06b6239c115871302de01d407b81af040e4ca408a81330a6a17e4318829d029e02340558173045e07d411f8471032e0bbc411882710524dd440787a1039e0c5c1fe80d904da45fa0e7cb53039e0b046f94317a3061b1c8284197873a0d5c1b084b1160a0dfc572414f8c9a0cb417287330ea604fc159870f00ea0d6c473822b0e2a1c4c07b829d070a053c0cb860d03ea0d3c049835501e20e3c4cf84b11345065e38f829d1a1e204c1a78259073901d61d3807508ea0e120b7d3291a7a020c01180f703ea1032071c061032e038c155407f9efe3c2477c8f571e463d34798816f00fd038e573944d0cc206c42f582e5065a0a741a9811f187a09fc6ca80cd047e0c741ef85ab062e04cc09f80d581aa00041cc40df81be0ff41f8919e81bf037c8d3403f9ffa0ff47fd4001807e00f400040d59b5a33ac212804d06aa038c1ae80d505d6208c41588a106de122c7cb435d87360aec16083e521b9038e7ea8f1d1e5a3dec782816f01c50d567778ef507ca3bc2026ceeb1e8e03540264197832e0aae568877d15a9065e196806105ca19840d6835b14420aac0d881b501524b742f5829d032e0e94157813f020a0c5c2f392bd06ba0bbc412882710524d6440787a107160d521d2c29d069d0aae98382890e6e0aaa0cbc6610bd20cb403082e506b606c40da80a908762f6496e81ad144217ac0cb82af027e179c18b80cd120a005c2b7839d06ae0fe41d0cf551f5219b47cd431787be02d20cbc32d05ca0d6c47382b3022a065c2f38316809b3c347928f43009a3d2a18bc32d05ca0d6c1a4823f084a0a741778823104e20ac9c6880f06d60c5c06a8349071203dc11f83df06de3e5c5918f5c80cf2714033439f940e3d1218bcf5f1ea6034c63b40ef862e03ba1cecf511f1a19b47c1439b918e0af47ba439985de20a43d0884d0402036481983eb20550e561fe83eb21e90d3e1a787a110520bba02ec05d00be0ada1c7cf5f1e5a3d4c0328f04871702d440983df019a120c48280170ac20e2c1c6c401080e0804815438b81e20d5c21b83f91f050e1e1708143056d0d561aa8dab04022134021902c86df0f9424388c713ca3e221b5cee71dd6309c77443579f463e643368f5286ab3e747b08b5d1f510d3e6d582011856000219ac7f70fbe0f943f74287877a0e3446b8f6a848309047b583ed1ecd09061fa89f481431a6c050406f80de4a348fb86dd2505048e1c58c9281d7048c075422d8e260dda0d2cc6d100a327204dc72910d9019e4e18cac80c32ee417e832d00c238c41b487090bce0acc09d80670e6a48bc7b988f7072a10041fa92111186486a033c06106d2179c3c2832d05fa0b847188709056604ec1b4875700ce32b463a89c30e8a48ba033c2fd00ce26342f5866080cf150c29e8ce480c30d3c29a82fd00c2019c04d864d0c6208b43c281a4845b055c51b406780c2019c52f81a58efa298a033c5e700c20d5429a82fd06de019c0d29233245212c451a85911475069635293d680cf2934143859114e9018629a82fd065a1c7c116809b0c9a18c40d28061027e0d6c47382b3056e051ca268e83063a1c543878713033e514c00c806704b62e441b586cd0c1a30f42c080c7040e06bc114819519b20ddc2c4837908b204dc0158bd3183e325c19a824080571df40154137992633bc1c38d4a80cf193429a863b1026110c2c0898701d60cc423c813700ce319a198c05f14dd01861aa822d034a04fc030406780561a9c7b9921107fa48a2015cd151a9e00ac679406181ee32d41c4832d05fa045404d864d0e661c7c15982b70e2a1c3c389819701f24ca40a383531a1e10341a48019102636dc011823f0b02261c69e820701d60cc4033818100c207ac13b8c9680c31b740308ba681d734446b0859701d5069617e809b0c62193419681a5027e0d6c47382b3056e3a0c18e87150e26514c00c835704b62e441b586cd0c1a30f42c080c7035e06541bb8379071e12c41c181231ad2303452c8c4e86af18ec40984430b02261c09184b106ad06961aa81a5071f1e141c54357814a0f820d2c13f0349048e40e812301d5069607b8cb507120cb417e8115013618c432687330e3e0acc38a870f0e2603e46878019102612c42c08987034a0e0c40e837f19fd08b617e832d0bce08b439a8357027e0d6c47382b720ce513418e902102de44da1abc22d0bce0d5417e873501ee0f7c90d8357071e0e563be8c96871f0bf409f81471ee6) (ReplayFast.packedGroup 6 0x34240fa82e68017002c01d804385fa0cb41598709060201d201dc2fd001604fc3ab8a4280572c1c3bf8b2080170bf41968125001500460328f4880170bf4015832d001600441db82b7021200ec1ad831b0abe03e421c80a9041a4c9201dc2fd002220dc0158ba91aaa0cb415b8109076e0a340ec828f0e261c24005829d04fa1b9c3728937131602a4093805506a60594031831b02c600ec16383d31c4a198a01dc043007602d4317806f06ce198c49585d1017a069c04540558016157a008c00b05fa0cb42af8011006f4c240ab401180160cb417e80370abe0c6c015835b053a03ec02d812700fe004499892dd002e0c4405a898d077e204c10784790dda1a5412c8f8700aa468a043c2c10179004619682fd06b606c400886630d7e0a8a03fc18d1442192c30782a3037500de00582fd065a00dc03ad3090abe055a031c12700c500de093802b006e061c00582fd00c70d4c09f831b05b2010c09c8bd6806f00ac13e810504f63664093803706a636540b24037801600ac372818704fa016c00b80370dce204c41e8e0d00c60abc19688db1aaa513423c83b301f609ec6cc82fd053a0d4c09f81630636162424f898d0b02086433185f9016e0154032d1a307fa46b202ac479007a0b0402a8adf15ae27bc56c406385fa049c02bc35305b100f655c82e910521e84100900507fa401a01bc02b04fa016c00b800b0abe02d200bc5eb0275002e17e832d01c650bc01586570ca20bf4196800b0a6a392471881290e12390c02d8057002e06ec09d803707ba0c4429a80b4802f0cb417e835b0a6a38c43848e43024e1c143838e490cae19443a086310da60a7410389210d32057c00880cd1312005c0f082a30d463a14039837706f2018c01e804f84e6327201ec24100ca00f429a8cb1009e0b045f8406580ca3d1c1f68f4280cb0fd420391a680af0cb429a8e310e12390c02d86570ca209f40dd813b006e0f7400ac0b50621002e0158657065a002c71887091c86016c00a81bb027600dc188865107ba02d2021c04300ae2df486a405785820aec87140439c82466200ac32d1c621c2472187050e0e0bf472481290cae19443a086d3053a081c13e89210d3203040af8127002203344c4801708be0a8c742807306ee0e9c22c80151e923ffc01d8de0802b010c7b6901d21aa485400a922a8087010c01ec243007a09ba021cf61218a47a48fa8015201d00ee7a491a907e246b200bcc5f002e2412008c92103ea0a8a005c02b0cae19443a082fd0da60cb414e874b00ea07a40968129027e239c7218d3d04061c5408d80230076015c1ee800b06b604cc0b28389069203dc3fd823f04ce0c440088043009a3bfc7948f4f00ca3bb2026c0d704ea527c4264043a3b2475c1f58f588023004402182ef1046209c9c6880f04ea035c069836a808739e40bf82c105d6208c9c689591706351a008c39f0022035c13a803d84660bba008d17f07d64602005c02b0ca20cb432b807505fa04fc69e802307ba015c01d8e4302360a0438788e704061d2c0968d55025207a40cf8631053a09ac37386e506a63834179848302660594021803d00fe021c5d2800b003200440269207202647f47b191fb01a22782026c01105861d347898be904a64232008d1851fee3cfc129911e80170134008849b02262f9c15e8be9210e16dc84e800b2149004624184a5085a00446398c790e5e0322026c2c10576096486d401180222a7c64e881b019100465b58dad0b763b7c0a788a3117a3734126804d00220afc3bc87910986321a008cff9213e464c0688010810f36f40468b6b03c6435c161918e80ff2ccc5ea8087177900f63a080d9050e01bc06a8dbd09360f9c01e839d06ae03c40bc807f02060d741bf86ab17d501be1248251049e4702021c06f032e010c63c877f18e1010e02184c318fe0e0463241978b0a11e46de808d085a41945b58b9480df1d0406c828700de035424d803d073a0d5c1f28f0280df30ec12482512381010e0d284e30e4e21f445487b1116a3b7c1678211168500f61cc803d008601ba0bccd8f01e20b045ef407585fa00ac196827d124206a40d78699018204fc0ec8e430e2a1c3c38980f91af60cdc03a823908e20a8c742837682e70bf406fc32d0249036606f80d882af2d140a6415185fa0b843ab83690362198209dc3b1075904b617e800d05122f1409682de80c31c7c157810500c104a6a29932906b500ae01582e2816f3d547a48f1f1efa02dc0a84125817604ea08fc13f1ada049c18d914d221a48b47d3917b02f2047c8fb81a3097a474c5e791b2823f0d4c49b924b0b4246ca075c2fd065a0adc08483b7051a20dc62d80ea817b0ba455c88231e1e294c793408b85d22ae44148fe70f420802015c2d3005501be80290290cda40c2024c55f06363e9c17e922d053a012403781e9011604940cc910d086a25840b9408b85fa0a7415c81c9178a2584045406fa3ee035c17e922d065a0a7410381a9017a01bc8d9824304da203ca04882718560ba484182c1024e4432037d329179e04a40eb831d04ca25040378abc817b035c14e82b9001a0ba409388271056443440793a9017a09b2024c55f06360bf4916832d289a0d4c08f8d952496474c18e914d009209fc12b84532365012618d855f20723e9c10381af00920eb41d3836508b223346f040498636)))) (q (q (ReplayFast.packedGroup 6 0x199c1d6808a805f001439c800105fa0cb40268697015a2e9402a82b30562016c094803f0066064c017862b0dca1afc0704055800a1ce419687150e2600ec01b82b702524e9c317404d800a1ce400082fd065a013402a82b300b600fc0d68193031a025202ac2fd000201340028713051e0a2c07986670bd60574547846b087e001419685a9006d01361db80f301d6199a01fc71f055e08740828214807b26644ca4001800a25ec0008bb8807704fc093852e80330f540794001800a25ec002800104fa006439e835302a50066000827d05fa00141968061001e006401d83d70932128424f83d1007a0adc52e82b31d061c4c147800d17fe057433180ff013e50ba01ec127027e04240828b470a5a4af415881ad0cc601bc13c403b8032000419682fd001e001401b85a30b1214a470683a70dce022a01bc03705661c54384943e806f049c09f852a805f1ce410f862e8033000413e806102c5004ea2b8cae801b0174163400185fa0014196871f06b6003c0008ba9001a0724144818502421cf41a3813f1a16004c5e482db0df22f12000c32d05fa003c1ad80d70692099c3768695074e0bf406b832d06b6001407b834904ce1bb413c868d04be0cdc0578263047e045400786d3005e0adc01b81330032000402a85150a6600ec01e804d016242f406590c2807700ec01f8b9d00c6060408c4063a07a02c485090a50102421a02ac28701b2014403140198ed60a7402a859d01a60354043801880ab1a5416288f2806f02d402a814d0a4614cc01b8001009900de0428ef71f3a3e947cd8f871e5e02047834011806e0042017c6ed0d2a09e419b80af0d1a1dac37786d309f604fc09380b50a66167413c80b50a66015421286630bf202dc6d580d1131a004412c802e816f02141d0942e810b02dc04240d7865a0d6c00283290516066c52e8837020a04fc09380d707ae12841e886ef02ba198a06bc52b1246128c2d1846705460c92031c0d900c60fc41fe91c302564782031cfd5025627ea01ec001053a018c160803c80c7018c0f540b1a1fe0ff487540198162006206acefb1e363c8478b8ee71e16020478e40d380763d1c77e8f251e8a3bac0408f4080271cf416f818d002608747138371049627c2068c037048609d4407939128124e741c680d107f23c5c7c4848913c9034678e83c71e59015602a80d10802101c8f140d19ebe0fe47ad405580aa3d82064c36516360f6c3748552815349141fe923a80df02a4037840b07fe10147c240b7816e0fe47a88f5b04163bba062c16d0dd902f646e829f007102de7af8ef504163d4a054c06f015210041fc8fa081533e2c203925e814b00d41d6408da20639bc78f407598361dfc604406f80ea01bc1fd83fd1f4d01be7ce840325050016007800480cf1a542e285f480a30b04463839500a100ee01d91ae80c30ca404140519b463c62024c77f15a9010e033834a80773d2c1fe91a4806f00dc7a38401234100de20383f91e8100160b98004805f450460790ee80170234924910b23620b0c4ff4005800a00dc01d8005006e010c082810900161a340ed804903a600bc6ad81ba809302a40488961020205c453b403785fa002c196871f000a077c3468037175209540e588370e260a340848d5503b2074c34185cd089a162201bc04905fa0cb4346855f006e016c082805106b601843318d5b0bc2074c34284670305018634686b90dd9014617e868d065a09f437280a90122063c4b0819103b2112c4f540498092195c17e868d00c204fc3a987050ace074c34281fb00a10186196868d001a390c4738d550e26074c34280519d061bb2002c0051752002c14e82fd04aa072c41b828d00c201bc6518051023d01be03080050396042412a828d051e002c33386651ab61a3c01381c313d6088c36180ce80c30014024c0a503950016002806f05160ca40058759065a1c7c17e8a5d00b60414093813f020230d402481ad085203b409b80b713d607e406786c31d361cfc1a182d880930124002c2fd00c2002c03780bd0bc217a4326800503f229742f581b5035a0ca419681d9027e1d4c06787070896089c1bb40059b2a2dfc1a28004817b01bc333866105fe1ccc52e813f0ea501fe7c4830f1f2501be17e806f00fe157c005832d006e016c08280bd018a06b42148137182627ac13081fc817b01bc024c07f00a2012205bc4290d1e17043ac832d0e3e304c25689c681531a1434380930201022e077827880ff0cb417f835e80df0bf403f80618abe199c2f581b5035a002c3328759065a00dc030806e80ff01fc005832d0e3e0bfc1ad808b260e1d4c382873301ee0d24955816b04be17a4342408b865a01fc17f835b00161d6438f808b1ab606b40d885e10bd221745c386850d121274070408b80fe002c33085c7065a0bfc1ad813f001a390c07b816f03061a4c0d78c5f13ba1a24223819480ff002c741808b00fe199a045c1b1011501fe1ac807f027e0da40a88661011730f45bf407f865a003472194530e2601fc61e8b7f0d16346c330407f8d2606c40d789690d0a198404986c303b901d6930925b08123e1a037c0b504f1019679d917907e245d2031c2430099015667d91f280170cb417e8125001500ee17e83b7051a0cb40218109175220dc6aa81d90e260bc438483010e1e1c5438f829d023e03fc07983d305e6) (q (ReplayFast.packedGroup 6 0xa6207833e804b128c50f400d8dfe2c32004c6950cae15b41ba84a306e620ca003c70b0de64d0c3ad87590eba1a7400382091a020b342f7819f03620de41cb8009289a00a44f18e010f9e1fdc3da86e102460fbc20287ef0ffa3ae44678ce9188629541868b9680134aa43ad870b0e061d643da800d085a4b6462c883b0fee12741f786e90c4a010c40140078ec21a7400380090bd6088424040098eba1d6400388fd268638143b1875b0e1e1c2c381870d08b21a741038031072e0e446c487b90f8a1f240348009047a1eec41e804716b600943fb880302fa0162004c75d0eb223f43e4806901221d6c22c82070052086c03b87f30fee1f3c24280db0486002440188f102da1fbc4008363046e05f40ad40098d461b7420886ed15fe056455e40078e161bcc3b1875b0eb21a74003823b1cb21bec01480e8800f1d8434e85eb0902513434e87610bd611fc3858763040e11dc003806b0012278c0a281c5060e05a41ad40098eb61d6496c93bb085a1ee43e687cf0fee20ec9a887c91006121c0c5849d03ea1edc184817b0279001e3ad87590ec217ac34e847725b210b4a2686a30dda015400480070fbe1ee43e687cf0f6e0cd43fb883b26a20c240bd805a80ab1a8c3ad87590ec217ac34e847725b210b4a26870b0e061164317943100aa278c32d81c70f061cd202ac6a30e061c2c31793bb268638143ae87b90f9e1fdc41d87c900aa1b74682860127c101ae21780071005016e474806a80ab0cd403c87f680631c6c2fa875f0e2d006601880190179010639b82f9018e4c1a013c69d0b8207dc013805b00820152057c5bf0c9a1ccc1538e93019a09941ec8b8e812f1a3419381f704fa10e41228193052e025a032c0651a06101c1f68f36815b195c13c40a7836606ac01c40898efe2bda035c089049a01aa052ce070e26014a04fc813118611da04cc5b90c0d012e58c804b15d5007e00f80a48127055427a405d80ba06fa040c58f012501fe34e802103660e8c05380270829017603f83f107fa494a02bc69d0b8a06ac2fa400380061bf43c18003800620ba017c02f1375000e17280051c72000c026c04d1631000e52180570462000c983897b0aba1fa42e88913124a24a448e80b906fe253c49d887d11522574487832f0d260b4202bd3070093157400040038e6e0b9404c800305ca08c400280490e6e1d44318875305aa219c38c827d01820d1c09980cf0102119c02b4049800608c400282e50e6e1d4c16a88670e3209f406083470266033c0408467007a01243bf804b95ee2c840688b26807b1dfc575400581a60252001c2e50e6e4c1c09987190006219c04081470ba2157400081b91c4225ec49886310dfe0ae417688290f4200f43e280af0d2e012c5ec85850542001402b877f15822c845818af7154202dc56a404ba60e157439b8e2102661c64433808112f624c4318876f064e0d346e780d705ba0394165828100ba012c02bcae516122bbc05c8ac880971dfc5908b0315ee027c56a403da60e157400080d8800b074c346803d10a2015c3764003a60e051c2e8855d00021cdc71089310c621bfc17282b90cc200140568343068e033c2e881b905da20a43d080d9173e02bc001804b0f0a1dfc59540af874e02bc12c8feb04023cd2056d3070266373c0ea835a800b4c1c2ae85d11262198409980010e6e38844bd85350c620b943b6876f064e0d346e782dd01ca183c30a833d026a001406a8b9f01be02b43c2804b956e2844542804b1611037e2ee88ab180e21fc15440d98ba202fc3bf807a81af0a4c6a840d58ba202fc5cf877f110d034e3c2877d161d034631b80b881971cb431b8985115e21b2064c37d07760b22025c1a1009502e626185390171031e14883431aa102de142809e8163380c0f88073008102b6568837f15d1025604a8b2a815337140a6400384ba000a04fc5b90529021e2248053022e1c44043409796d2085c0cd40958efe2c2a049c5911491023e01a81668097012c76f408b84fa0cda043c11d02220432042c2f706860302041c08f012615f2040c7110e1607fa037c2f70181018e523807680c319640ed405d8aaa001202dc32b03ee06f202cc251012d015619d805903cd014639c81ee809b1dfc582403f8b0a1dd201ec1d30d0900ee4d68711166900de38a822c805f26d4204891f1f250076143805101b1005e0548f7c800b15042bd400185fa037c19682fd00021c3c159875b0e061c34002813f024e4c5a006c2ad00ed0006002897b001a2ea400b81b103520004002873d0512072438f800f18520db451182890e3e224c0c44017800a00345d48a23001a00140e48ba900022ee434b8ba5002e05d432580c70fd200f437485a9030a18844dd8eaf13e6276a00bc435030900360008bb90d2e003400e832d05fa0d6c378820f0dd900365dc801d00020bf4196827d00c200bc7178017056e0acca26800c802f00bc5dc827d00021a5c00e800f266200dc02d8e2f08f2005c0644037977209f4998802f003a38bc030800105fa0cb41db800d801a11e2017cbb904fa018400e800507ae058a00ec00105fa00141968bb90d2e2e9400e80370d2e4e9c376401d8002003c00e802f17721a5c17e8005065a09ec01d944d006e039c0b084790bd6198a01dc005065a0adc1db87150e1200ea00ec01d00620ca40418d5511f6) (ReplayFast.packedGroup 6 0xa0c036802d016602045274011805220e2006c02326422cb41048aec80171b4c03d8a98800f2484005800700aa01ba003c69d04fa1bb400581db0cb202143f08015065e1c6c35d84a1001a001c03f8771255201a402b8b110872067c17b800100060304143833300860112006cc5f16220084055804a8017076c151800b002a0cbc1308017001a17ac00885292832014a008c069001b018400b869d04fa002c325800d04c2005419789210e36015c008814b0282278c1fb826908f206cc3b880930b11004603080170026002c3258261002a00640088e8480330b94023401780261a7413e800b0c9600341308ea300c20054197871b018203d49d3834913360c5405280c3094201a400b80b50266006200bc0bb13c60fda009c0610159004649093a7029201f2006c26113121d1a005c27d065e1a7421c8239177610e403081db0bd6195c02f805b0d3a0cbc13e823913c606cc000800d002a248438d800700b21bb49d38013014e002c742820f009e0a6c29380c1029209e4008801d002e023416182fb00e900762a486530072163c580400b802a1a7413e871b00c2076c1978239000e1bb402f877108e2004c0b393a700b210e42f5865700b6278c490800b006e099c191834880271a7413e806103b60cbc11c86ed002a017c9d38059087217ac32b805b13c6003401a801f0016099c1a48299064630bc1a880130033017400e89091561004e3bf8012801709f436980c105ca052409880471522286c005401580c21c6c197875b007e0134197875b0e3600fc34e82a303b6192c00a8019004a0fdc3888daf0be9005615180270d3a1c6c197875b0ee207cc00a8a25007e09f4490808500ce1aec070402786a2005200cc0151b960a8c197875b0e3600fc0f989210d3a06cc0d580dd004a16fc32586c10d7e252c00c896e804b00546e5869d0e360cbc3ad8a25007e09f40128581131219fc50f4025804a009c1a44015865e1d6c38d803f0116005413082a2802b0cbc3ad871b007e019434e827d018200543768149124201f609882b5019d005603080c106060cbc3ad871b01821a743b881f304fa157c3788069028a0a8c3258e850029019e518936b0cea019a028c6d3154e0144555407b80a22a5203ccae50da601445714063817637142fb40538d3a1d6400380628037224432b86950ea2076c383870505ea11cc029932114b606dca3583a903da006c2c2810b088220ca03bc55b001d01ce3bf8b0280e31574007406b87ca0c42024c049001d019613e86990dda01cc0454055868e033a019c0331531013e0f2808f0641013634c8c60809751d411e40438ef6004a016c4fb01661644016403b8e5a1cc4556402b81122bba007c303001d007e47882a2801f1d5c007865d0002007c109400f80760b84018819f0eae000432d8095005601547548b19119622ac43f800f15ee2c3c71e8aea80772e7c00fc01f000900e601c840107f23e7a01cd25d080e3e2200fc7570cae01343a987070eae00ac02a87050e1201c47549307003e159c14e8657007618c402182830072070404e82a4807703040358a25069100e6141865d06221dfc2dc8af7161e00e414a8ae101622c0a00fc7530e0e007c3ab86570cba00ac0388ea9062200ec57b8b0f009600e41828ae080771d4c3ab863100561974383801f062216e4754877f15de2c2404d80cb11622b944528305133a2b6a00fc29d0eae1d4c38180711d524c1c03b80050cba195c6c488c3009e007c4838ddd09de01e40dc8065007602fa03bc077260e010a03bc02b0b7217441bc829d00aa1d5c31887530e063aa49838283000a19746c4801f120e3774277807900ee174414e81c100771dfc01d4079865e35ea03bcc630bb1007e00f8c0480d7025c10b8b6702d62da2015c0710055015607d806b00aa0012035c06b15d615dc035c07701fa01ac50c407780d61d4c38480fb1c162a82035c06b01fa1952035c7530e1203ec705817680ab1d5c32b87530e0e2fd432e84f5180a3aa49838055025e241a019d42b156d00b62c68a56803f00cc0168107003d01661978007014100c63be809480531a5437c80290061014604a855d0efe195c3f080010a6a2ac455082830606156c3a88aeb0e0a0bc40cf81cd1431009e6ad8026807318dc06440198eba16fc38d869d1526014c02880bd05220062018c64d0d2a00e437c8059072600c2006c1db0cae0032034c5eb044a0fda02fc64b03b5016e6d08807087100e63288679041202ba013c039004d0166057896480ab38842ad830301521c1c27a405394c217c201bc5eb006e029a023c0b502920a1a022ca39184a2e041858c8a8087010c558403b80f62c6200dc5850d2e011c01d80450eb6014c00d8445078a01544cd403b8d2e1614224803b03a61a1a02ac7690e024b42023c3270eb6161434b80450892011c3b887010882060c18f40538e3e3fa2023c75b062615d43b8871f0035011602285850d2e0b5a022c6970656011c13e8045046a01cc376404580a61a5c2c2832b0eb61dc4294807d008e01141108974808b09f4380832b06821a5c062804480a7011c19586970b0a1d6c2ba84410ee20cac3808bf903064b42023c5850106011c2c2875b06561a5c0ce8578808f021c03e801a8073170402981ab0366359c226803880871dfc555403193f22f4419f805f17c1))) (q (ReplayFast.packedGroup 4 0x1dfc59080110a1e0b043c2809500022c640068098800f290c001801b000a007c0078535160e008c5728b0f0986138c43c8955160a000401840039486006c00785350032001c004802315ca2aac26180030082005a004ca43000e01c4002801f001e14d400d8009154a2ac45568a0d007616440088cdd12a5002652180090082000c00f800b0efe28645a58ac08017006c01e40099486006c038881f10fe002401e8a43003e003c29a80208013007452140079486006c038897b003e003c29a8aef141e2b8c55380fd0006010455980a32856002440f8af110fe138c521800100e225ec002801f001e14d437a84c506320de4005801520c6004c0358cbb20c21a6c003809e802b290c038897b000a006400d800f021e050c00a4005948622440024023803e006c6978ae480434b844a980091425007e00c8212803b0004002401b80ee290a00ac3dd002900660248a42802f138c7648032802b006400a8f65002e482200ac06b002a3d9a00cd20d1ed6484c1f58310802f0fc4188401587fa0c42009c4b1062100461dc8310801b18dc188400b86f60c42003c585000d00261bf8310800f01cc57c40018606002432b83030ea21d9c34a8705000e000400684e50bde0de417a819f00361d3c3f0801107ba018c00785350622014403c800b005e) (q (ReplayFast.packedGroup 1 0xc3988071000a007c007853510f2220444188210002245c50c8a150b2200445b84001948621e4441887d116a130c00380030e6201c4002800f0a6a) (ReplayFast.packedGroup 0 0x290c1818a4312f600ac00d8007007a001c00f800112a63742000ca43000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39186 : (runProg 6 (evenMask 217) (s39186,get4 s39186 0) p39186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39186 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,Z6968,(R u1 Z4 1)⟩,⟨Z1073,Z4722,(R Z7736 u104 104),Z1073⟩,⟨Z1833,(R Z5488 u112 112),Z1833,Z1833⟩,⟨Z2632,Z6172,Z2632,Z2632⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3715,(R Z7165 u104 104),(R (R Z190 u72 72) u84 84)⟩,⟨Z1235,(R (R Z5064 u20 20) u84 84),(R Z7843 u104 104),Z1235⟩,⟨(R Z1976 u104 104),Z5675,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,Z6508,Z2764,Z2764⟩⟩,⟨⟨(R Z462 u12 12),(R Z4082 u78 78),Z7281,(R Z462 u12 12)⟩,⟨(R u76 Z1436 76),(R (R Z5170 u20 20) u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2198,(R Z5788 u127 127),Z2198,Z2198⟩,⟨(R u121 Z2953 121),Z6740,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4470,Z7581,(R u7 Z723 7)⟩,⟨Z1729,Z5361,Z1729,Z1729⟩,⟨Z2347,Z5954,Z2347,Z2347⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6856,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3570,Z7000,(R u65 Z22 65)⟩,⟨Z1108,(R Z4937 u78 78),Z7756,Z1108⟩,⟨Z1864,Z5526,Z1864,Z1864⟩,⟨Z2658,Z6248,Z2658,Z2658⟩⟩,⟨⟨Z269,Z3763,Z7219,Z269⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5087 u20 20) u84 84) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z5699,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2821,Z6576,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4148 u20 20) u84 84),Z7323,(R u76 Z529 76)⟩,⟨Z1497,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1497,Z1497⟩,⟨Z2232,Z5812,Z2232,Z2232⟩,⟨(R u57 Z3019 57),Z6761,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z882,Z4530,(R Z7607 u104 104),Z882⟩,⟨Z1756,(R Z5401 u112 112),Z1756,Z1756⟩,⟨Z2427,Z6002,Z2427,Z2427⟩,⟨Z3355,(R Z6876 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7048 u104 104),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R (R Z5011 u78 78) u127 127),Z7780,(R u7 Z1132 7)⟩,⟨Z1899,Z5562,Z1899,Z1899⟩,⟨Z2680,Z6376,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z316 7),Z3806,Z7242,(R u7 Z316 7)⟩,⟨Z1349,(R (R (R Z5114 u20 20) u84 84) u127 127),Z1349,Z1349⟩,⟨Z2083,(R Z5725 u112 112),Z2083,Z2083⟩,⟨Z2858,Z6652,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4182 u20 20) u84 84),Z7373,(R u76 Z586 76)⟩,⟨Z1579,(R Z5251 u112 112),Z1579,Z1579⟩,⟨Z2250,Z5835,Z2250,Z2250⟩,⟨Z3071,Z6810,Z3071,Z3071⟩⟩,⟨⟨(R Z916 u84 84),Z4582,Z7659,(R Z916 u84 84)⟩,⟨Z1789,Z5422,Z1789,Z1789⟩,⟨(R u121 Z2538 121),Z6056,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3413,Z6894,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3668,Z7130,Z87⟩,⟨(R u71 Z1171 71),(R (R Z5040 u78 78) u112 112),Z7813,(R u71 Z1171 71)⟩,⟨Z1937,(R Z5585 u127 127),Z1937,Z1937⟩,⟨(R Z2715 u84 84),Z6444,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u1 Z392 1),Z3861,(R Z7260 u104 104),(R u1 Z392 1)⟩,⟨Z1392,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1392,Z1392⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5752 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2897,Z6708,Z2897,Z2897⟩⟩,⟨⟨Z625,Z4334,Z7524,Z625⟩,⟨(R u1 Z1666 1),(R (R Z5297 u112 112) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2295,(R (R Z5851 u112 112) u127 127),Z2295,Z2295⟩,⟨(R u126 Z3198 126),Z6835,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z1023,(R Z4650 u112 112),Z7705,Z1023⟩,⟨Z1817,Z5459,Z1817,Z1817⟩,⟨Z2590,Z6118,Z2590,Z2590⟩,⟨Z3451,Z6918,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3534,Z6978,(R u1 Z10 1)⟩,⟨Z1077,(R (R (R Z4904 u20 20) u78 78) u84 84),Z7741,Z1077⟩,⟨Z1837,(R Z5492 u112 112),Z1837,Z1837⟩,⟨Z2642,Z6192,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3722,Z7176,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),(R (R Z5068 u20 20) u84 84),(R Z7848 u104 104),(R u121 Z1265 121)⟩,⟨(R u7 Z1986 7),(R Z5680 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2770,Z6520,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z480 76),(R Z4108 u78 78),(R Z7286 u104 104),(R u76 Z480 76)⟩,⟨Z1461,(R (R (R Z5174 u20 20) u84 84) u112 112),Z1461,Z1461⟩,⟨Z2207,Z5794,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z6747,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4486 u112 112),Z7591,(R u1 Z817 1)⟩,⟨Z1739,Z5369,Z1739,Z1739⟩,⟨(R (R Z2396 u78 78) u112 112),Z5964,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3318,Z6860,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3585,Z7010,(R u65 Z26 65)⟩,⟨Z1115,(R (R Z4951 u78 78) u127 127),(R Z7762 u104 104),Z1115⟩,⟨(R Z1869 u104 104),Z5537,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2662,Z6264,Z2662,Z2662⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3780,Z7224,(R (R Z294 u72 72) u78 78)⟩,⟨Z1315,(R (R Z5094 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2038,(R Z5704 u127 127),Z2038,Z2038⟩,⟨Z2830,Z6588,Z2830,Z2830⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4156 u20 20) u84 84),Z7346,(R u76 Z574 76)⟩,⟨(R u126 Z1533 126),(R (R Z5190 u20 20) u84 84),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2236,(R Z5817 u112 112),Z2236,Z2236⟩,⟨(R u57 Z3030 57),Z6769,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z895,(R Z4552 u127 127),Z7614,Z895⟩,⟨Z1760,Z5406,Z1760,Z1760⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6016,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3373,Z6880,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7088,(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R Z5021 u78 78),Z7791,(R u7 Z1141 7)⟩,⟨Z1905,(R Z5570 u112 112),Z1905,Z1905⟩,⟨(R Z2692 u20 20),Z6400,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z328 71),Z3822,Z7246,(R u71 Z328 71)⟩,⟨Z1375,(R (R (R Z5131 u20 20) u84 84) u112 112),Z1375,Z1375⟩,⟨(R u121 Z2112 121),(R Z5734 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2873 u127 127),Z6668,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4216,(R Z7388 u104 104),(R u80 (R u76 Z591 76) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5261 u112 112),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2259,(R Z5839 u112 112),Z2259,Z2259⟩,⟨(R Z3095 u58 58),Z6814,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z938 u20 20),Z4610,Z7666,(R Z938 u20 20)⟩,⟨Z1794,Z5429,Z1794,Z1794⟩,⟨(R u121 Z2547 121),Z6074,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3422,Z6898,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,Z7137,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1177,(R (R Z5046 u78 78) u127 127),(R Z7823 u104 104),Z1177⟩,⟨(R (R Z1950 u46 46) u54 54),Z5657,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2719,Z6460,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z3881,Z7265,(R u65 Z415 65)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R Z5154 u20 20) u84 84),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2163,Z5765,Z2163,Z2163⟩,⟨(R (R Z2925 u104 104) u128 128),Z6715,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4350,(R Z7534 u104 104),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1694 65),Z5308,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5861 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3206 126),Z6842,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z1038,(R Z4655 u112 112),Z7714,Z1038⟩,⟨Z1821,(R Z5466 u112 112),Z1821,Z1821⟩,⟨Z2599,Z6128,Z2599,Z2599⟩,⟨Z3458,Z6950,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,Z6989,(R u1 Z14 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),Z7747,(R (R Z1098 u30 30) u54 54)⟩,⟨Z1847,(R Z5502 u127 127),Z1847,Z1847⟩,⟨Z2647,Z6212,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R Z7183 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),(R Z5689 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2806 126),Z6536,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z493,(R (R Z4126 u20 20) u84 84),Z7290,Z493⟩,⟨Z1476,(R (R Z5178 u20 20) u84 84),Z1476,Z1476⟩,⟨Z2216,(R Z5799 u112 112),Z2216,Z2216⟩,⟨(R u121 Z2961 121),Z6753,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4502,Z7596,(R u65 Z845 65)⟩,⟨Z1744,(R Z5381 u127 127),Z1744,Z1744⟩,⟨Z2407,Z5980,Z2407,Z2407⟩,⟨Z3323,Z6865,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z7015,(R u65 Z30 65)⟩,⟨Z1121,(R (R Z4965 u78 78) u127 127),Z7766,Z1121⟩,⟨Z1879,Z5548,Z1879,Z1879⟩,⟨Z2666,Z6280,Z2666,Z2666⟩⟩,⟨⟨(R Z298 u78 78),Z3786,Z7234,(R Z298 u78 78)⟩,⟨Z1336,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1336,Z1336⟩,⟨Z2047,(R Z5710 u112 112),Z2047,Z2047⟩,⟨Z2848,Z6604,Z2848,Z2848⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4166 u20 20) u84 84),(R Z7357 u104 104),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1544 126),(R Z5207 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2240,(R (R Z5822 u112 112) u127 127),Z2240,Z2240⟩,⟨(R u57 Z3034 57),Z6778,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z908,Z4560,Z7627,Z908⟩,⟨Z1764,(R Z5411 u127 127),Z1764,Z1764⟩,⟨(R u64 Z2460 64),Z6030,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3380,Z6885,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7102 u104 104),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),(R (R Z5029 u78 78) u112 112),Z7799,(R u7 Z1148 7)⟩,⟨Z1920,(R Z5576 u127 127),Z1920,Z1920⟩,⟨Z2697,Z6416,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z335 7),Z3830,Z7251,(R u7 Z335 7)⟩,⟨Z1381,(R (R Z5135 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u121 Z2121 121),Z5740,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2877 u127 127),(R Z6680 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z602,Z4274,Z7489,Z602⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5276 u127 127),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2276,(R Z5843 u112 112),Z2276,Z2276⟩,⟨(R Z3119 u128 128),Z6821,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z943,(R Z4624 u112 112),Z7682,Z943⟩,⟨Z1802,Z5446,Z1802,Z1802⟩,⟨Z2560,(R Z6084 u104 104),Z2560,Z2560⟩,⟨Z3428,Z6905,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,Z7145,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5053 u78 78) u127 127),Z7828,(R Z1205 u20 20)⟩,⟨Z1959,(R Z5665 u112 112),Z1959,Z1959⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6476 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z3931,Z7270,(R u65 Z427 65)⟩,⟨(R u96 Z1421 96),(R (R Z5159 u20 20) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2183,(R Z5772 u112 112),Z2183,Z2183⟩,⟨(R (R Z2930 u104 104) u128 128),Z6724,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4380,Z7545,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5316,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2332,(R Z5865 u127 127),Z2332,Z2332⟩,⟨(R (R u126 Z3210 126) u128 128),Z6846,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z1049,(R Z4666 u112 112),Z7721,Z1049⟩,⟨Z1825,Z5475,Z1825,Z1825⟩,⟨Z2608,Z6144,Z2608,Z2608⟩,⟨Z3500,Z6956,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z6995,(R u1 Z18 1)⟩,⟨Z1104,(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127),Z7752,Z1104⟩,⟨Z1854,(R Z5507 u127 127),Z1854,Z1854⟩,⟨Z2652,Z6228,Z2652,Z2652⟩⟩,⟨⟨Z263,Z3754,Z7203,Z263⟩,⟨(R u121 Z1280 121),(R (R (R Z5081 u20 20) u84 84) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),Z5693,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),(R Z6552 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4136 u20 20) u84 84),Z7309,(R Z518 u12 12)⟩,⟨Z1487,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1487,Z1487⟩,⟨Z2223,Z5805,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6757,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4512 u127 127),Z7601,(R u65 Z853 65)⟩,⟨Z1752,(R Z5397 u112 112),Z1752,Z1752⟩,⟨Z2417,Z5992,Z2417,Z2417⟩,⟨Z3333,(R Z6869 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,Z7032,(R u65 Z34 65)⟩,⟨Z1126,(R Z5000 u78 78),(R Z7771 u104 104),Z1126⟩,⟨Z1894,Z5553,Z1894,Z1894⟩,⟨Z2671,Z6352,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z309 7),Z3799,Z7238,(R u7 Z309 7)⟩,⟨Z1341,(R (R Z5110 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2052,(R Z5718 u112 112),Z2052,Z2052⟩,⟨Z2852,Z6632,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4172 u20 20) u84 84),Z7362,(R u76 Z582 76)⟩,⟨Z1569,Z5224,Z1569,Z1569⟩,⟨Z2244,Z5829,Z2244,Z2244⟩,⟨(R u121 Z3058 121),(R Z6801 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z912 u84 84),Z4568,Z7639,(R Z912 u84 84)⟩,⟨Z1773,(R Z5416 u127 127),Z1773,Z1773⟩,⟨(R u57 Z2509 57),Z6040,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3386,Z6890,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,Z7116,(R u65 Z68 65)⟩,⟨(R u71 Z1163 71),(R (R Z5036 u78 78) u112 112),Z7806,(R u71 Z1163 71)⟩,⟨Z1924,Z5581,Z1924,Z1924⟩,⟨Z2704,(R Z6432 u104 104),Z2704,Z2704⟩⟩,⟨⟨(R u7 Z341 7),Z3839,Z7256,(R u7 Z341 7)⟩,⟨Z1388,(R (R Z5139 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u121 Z2128 121),(R Z5746 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2886 64),Z6692,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z615,Z4313,Z7505,Z615⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5292 u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u76 Z2283 76),(R Z5847 u112 112),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6829,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z966 u84 84),Z4640,Z7690,(R Z966 u84 84)⟩,⟨Z1813,Z5455,Z1813,Z1813⟩,⟨(R Z2584 u58 58),Z6102,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3445,(R Z6912 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3707,Z7154,(R Z163 u12 12)⟩,⟨(R u96 Z1210 96),(R (R Z5057 u20 20) u84 84),(R Z7834 u104 104),(R u96 Z1210 96)⟩,⟨(R Z1972 u104 104),(R Z5671 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2745 u61 61),Z6492,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z436,(R (R (R Z4052 u20 20) u78 78) u84 84),Z7275,Z436⟩,⟨(R u96 Z1427 96),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2188,Z5784,Z2188,Z2188⟩,⟨(R u121 Z2949 121),Z6730,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4392,(R Z7557 u104 104),(R u7 Z716 7)⟩,⟨Z1712,Z5322,Z1712,Z1712⟩,⟨Z2342,Z5869,Z2342,Z2342⟩,⟨Z3231,Z6850,Z3231,Z3231⟩⟩,⟨⟨Z1064,Z4698,Z7729,Z1064⟩,⟨Z1829,Z5483,Z1829,Z1829⟩,⟨Z2613,Z6158,Z2613,Z2613⟩,⟨Z3506,Z6962,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z6973,(R u1 Z5 1)⟩,⟨Z1074,(R Z4728 u127 127),Z7737,Z1074⟩,⟨Z1834,(R Z5489 u112 112),Z1834,Z1834⟩,⟨Z2634,Z6180,Z2634,Z2634⟩⟩,⟨⟨Z194,Z3716,Z7168,Z194⟩,⟨(R u57 Z1239 57),(R (R Z5065 u20 20) u84 84),(R Z7844 u104 104),(R u57 Z1239 57)⟩,⟨Z1977,Z5677,Z1977,Z1977⟩,⟨Z2766,Z6512,Z2766,Z2766⟩⟩,⟨⟨(R Z464 u12 12),(R Z4084 u78 78),(R Z7283 u104 104),(R Z464 u12 12)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2200,(R Z5789 u112 112),Z2200,Z2200⟩,⟨(R u121 Z2954 121),Z6741,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4474,(R Z7583 u104 104),(R u7 Z725 7)⟩,⟨Z1734,(R Z5362 u127 127),Z1734,Z1734⟩,⟨(R u126 Z2380 126),Z5956,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6857,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3581,Z7001,(R u65 Z23 65)⟩,⟨Z1110,(R (R Z4945 u78 78) u112 112),(R Z7759 u104 104),Z1110⟩,⟨(R Z1865 u104 104),Z5528,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2659,Z6252,Z2659,Z2659⟩⟩,⟨⟨Z270,Z3775,Z7221,Z270⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5090 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u71 Z2023 71),(R Z5701 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z6580,Z2825,Z2825⟩⟩,⟨⟨Z535,(R (R Z4150 u20 20) u84 84),Z7329,Z535⟩,⟨Z1498,(R (R Z5187 u20 20) u84 84),Z1498,Z1498⟩,⟨Z2233,Z5814,Z2233,Z2233⟩,⟨(R u57 Z3021 57),Z6763,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z885 u20 20),Z4544,Z7608,(R Z885 u20 20)⟩,⟨Z1757,(R (R Z5402 u112 112) u127 127),Z1757,Z1757⟩,⟨Z2438,Z6004,Z2438,Z2438⟩,⟨Z3357,(R Z6877 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7051,(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R (R Z5014 u78 78) u112 112),Z7785,(R u7 Z1135 7)⟩,⟨Z1900,Z5563,Z1900,Z1900⟩,⟨Z2683,Z6380,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z317 7),Z3808,(R Z7243 u104 104),(R u7 Z317 7)⟩,⟨Z1358,(R (R Z5127 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u57 Z2086 57),(R Z5731 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,(R Z6656 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4184 u20 20) u84 84),(R Z7378 u104 104),(R u76 Z587 76)⟩,⟨(R u96 Z1580 96),Z5252,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2253,(R Z5836 u127 127),Z2253,Z2253⟩,⟨(R u64 Z3088 64),Z6811,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z917,Z4590,Z7660,Z917⟩,⟨Z1790,Z5423,Z1790,Z1790⟩,⟨(R u121 Z2541 121),Z6060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3415,Z6895,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3670,(R Z7132 u104 104),Z88⟩,⟨(R u71 Z1172 71),(R (R (R Z5041 u78 78) u112 112) u127 127),Z7815,(R u71 Z1172 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5586 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2716 u84 84),Z6448,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,Z7261,(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5148 u20 20) u84 84),Z1393,Z1393⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5754 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2905,Z6712,Z2905,Z2905⟩⟩,⟨⟨Z644,Z4340,(R Z7526 u104 104),Z644⟩,⟨(R u1 Z1672 1),Z5301,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2310,(R (R Z5852 u112 112) u127 127),Z2310,Z2310⟩,⟨(R u126 Z3199 126),Z6839,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z1025,(R Z4651 u112 112),(R Z7707 u104 104),Z1025⟩,⟨Z1818,Z5460,Z1818,Z1818⟩,⟨Z2593,Z6120,Z2593,Z2593⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,Z6983,(R u1 Z11 1)⟩,⟨Z1079,(R (R (R Z4905 u20 20) u78 78) u84 84),Z7742,Z1079⟩,⟨Z1838,(R (R Z5493 u112 112) u127 127),Z1838,Z1838⟩,⟨Z2643,Z6196,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3729,Z7177,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),(R (R Z5069 u20 20) u84 84),Z7849,(R u121 Z1268 121)⟩,⟨(R u7 Z1987 7),Z5685,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2771,Z6524,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4120 u78 78) u127 127),Z7287,(R u76 Z481 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5175 u20 20) u84 84) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2210,(R Z5795 u127 127),Z2210,Z2210⟩,⟨(R u121 Z2958 121),Z6748,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4488 u112 112),(R Z7592 u104 104),(R u1 Z823 1)⟩,⟨Z1740,Z5371,Z1740,Z1740⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨Z3319,Z6861,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3586,(R Z7011 u104 104),(R u65 Z27 65)⟩,⟨Z1116,(R Z4962 u78 78),Z7763,Z1116⟩,⟨(R Z1870 u104 104),Z5538,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2663,Z6268,Z2663,Z2663⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3782,Z7226,(R (R Z295 u72 72) u78 78)⟩,⟨Z1316,(R (R (R Z5095 u20 20) u84 84) u112 112),Z1316,Z1316⟩,⟨Z2041,Z5705,Z2041,Z2041⟩,⟨Z2836,Z6592,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4160 u20 20) u84 84),Z7350,(R u76 Z575 76)⟩,⟨(R u126 Z1535 126),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2237,(R Z5819 u112 112),Z2237,Z2237⟩,⟨(R u57 Z3031 57),Z6772,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z897,Z4554,Z7615,Z897⟩,⟨Z1761,(R Z5407 u127 127),Z1761,Z1761⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6020,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3375,Z6881,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z7090 u104 104),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R Z5022 u78 78) u112 112),Z7792,(R u7 Z1143 7)⟩,⟨Z1909,(R (R Z5571 u112 112) u127 127),Z1909,Z1909⟩,⟨Z2693,Z6404,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z329 71),Z3823,Z7247,(R u71 Z329 71)⟩,⟨Z1376,(R (R Z5132 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u121 Z2115 121),(R Z5736 u112 112),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2874,Z6672,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z592 76),Z4224,(R Z7390 u104 104),(R u76 Z592 76)⟩,⟨(R u96 Z1633 96),(R Z5267 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2267 u12 12),(R Z5840 u112 112),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3105,Z6815,Z3105,Z3105⟩⟩,⟨⟨(R Z940 u20 20),Z4614,(R Z7668 u104 104),(R Z940 u20 20)⟩,⟨Z1796,(R Z5430 u127 127),Z1796,Z1796⟩,⟨(R u121 Z2548 121),Z6076,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3424,Z6899,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R Z7140 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z5047 u78 78),(R Z7824 u104 104),Z1182⟩,⟨Z1955,Z5658,Z1955,Z1955⟩,⟨Z2731,Z6464,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3903 u20 20) u84 84),Z7266,(R u65 Z418 65)⟩,⟨(R (R Z1417 u12 12) u32 32),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨Z2173,(R Z5768 u112 112),Z2173,Z2173⟩,⟨(R Z2926 u128 128),Z6718,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z650 u78 78),Z4356,Z7539,(R Z650 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5309 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2325,(R Z5862 u127 127),Z2325,Z2325⟩,⟨(R u126 Z3207 126),(R Z6843 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z1044,(R Z4659 u112 112),Z7715,Z1044⟩,⟨Z1822,(R Z5472 u127 127),Z1822,Z1822⟩,⟨Z2602,Z6134,Z2602,Z2602⟩,⟨Z3489,Z6951,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,Z6992,(R u1 Z15 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4915 u20 20) u78 78) u84 84),(R Z7749 u104 104),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1848,Z5503,Z1848,Z1848⟩,⟨Z2648,(R Z6216 u104 104),Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,Z7184,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5073 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1995 7),(R Z5690 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),Z6542,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4128 u20 20) u84 84),Z7291,(R Z514 u12 12)⟩,⟨Z1481,(R (R Z5179 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2217,(R Z5800 u112 112),Z2217,Z2217⟩,⟨(R u121 Z2962 121),Z6754,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4506,Z7598,(R u65 Z847 65)⟩,⟨Z1746,Z5388,Z1746,Z1746⟩,⟨Z2408,Z5984,Z2408,Z2408⟩,⟨Z3324,Z6866,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7017 u104 104),(R u65 Z31 65)⟩,⟨Z1123,(R Z4976 u78 78),Z7767,Z1123⟩,⟨Z1885,(R Z5550 u127 127),Z1885,Z1885⟩,⟨Z2667,Z6284,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z304 7),Z3787,Z7235,(R u7 Z304 7)⟩,⟨Z1337,(R (R Z5106 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2048,Z5712,Z2048,Z2048⟩,⟨Z2849,(R Z6612 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4168 u20 20) u84 84),Z7358,(R u80 (R u76 Z579 76) 80)⟩,⟨Z1553,Z5210,Z1553,Z1553⟩,⟨Z2241,Z5826,Z2241,Z2241⟩,⟨(R u121 Z3046 121),Z6796,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z909,(R Z4562 u112 112),Z7628,Z909⟩,⟨Z1765,Z5413,Z1765,Z1765⟩,⟨(R u64 Z2462 64),Z6032,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3382,Z6887,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z7107,(R u65 Z65 65)⟩,⟨(R u7 Z1149 7),(R Z5032 u78 78),Z7800,(R u7 Z1149 7)⟩,⟨Z1921,Z5577,Z1921,Z1921⟩,⟨Z2698,Z6420,Z2698,Z2698⟩⟩,⟨⟨(R u7 Z337 7),Z3833,(R Z7252 u104 104),(R u7 Z337 7)⟩,⟨Z1384,(R (R Z5136 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u121 Z2123 121),Z5741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,(R Z6684 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z606,Z4278,Z7493,Z606⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5284 u127 127),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u76 Z2277 76),(R Z5844 u112 112),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3120 u128 128),(R Z6824 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z958,Z4630,Z7683,Z958⟩,⟨Z1803,(R Z5447 u112 112),Z1803,Z1803⟩,⟨Z2576,Z6090,Z2576,Z2576⟩,⟨Z3430,Z6907,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3691,Z7149,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u32 32),(R Z5054 u78 78),Z7830,(R Z1206 u32 32)⟩,⟨Z1960,Z5667,Z1960,Z1960⟩,⟨(R (R Z2741 u54 54) u61 61),Z6480,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z3939,Z7271,(R u65 Z428 65)⟩,⟨(R u76 Z1423 76),(R (R Z5162 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2185,(R (R Z5773 u112 112) u127 127),Z2185,Z2185⟩,⟨(R u57 Z2946 57),Z6725,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4382,(R Z7547 u104 104),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5319,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2334,Z5866,Z2334,Z2334⟩,⟨(R u64 Z3219 64),Z6847,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z1051,(R Z4668 u112 112),(R Z7723 u104 104),Z1051⟩,⟨Z1826,Z5479,Z1826,Z1826⟩,⟨Z2610,(R Z6150 u104 104),Z2610,Z2610⟩,⟨Z3501,Z6958,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R Z6996 u104 104),(R u65 Z19 65)⟩,⟨Z1105,(R (R Z4930 u78 78) u112 112),Z7753,Z1105⟩,⟨Z1858,(R Z5508 u127 127),Z1858,Z1858⟩,⟨Z2655,Z6232,Z2655,Z2655⟩⟩,⟨⟨Z266,Z3755,Z7208,Z266⟩,⟨Z1282,(R (R Z5083 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u71 Z2018 71),Z5696,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z6560,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z519,(R (R Z4142 u20 20) u84 84),Z7313,Z519⟩,⟨Z1490,(R (R Z5183 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2224,(R Z5806 u127 127),Z2224,Z2224⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6758,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4516,Z7602,(R u65 Z854 65)⟩,⟨Z1753,(R Z5398 u112 112),Z1753,Z1753⟩,⟨Z2423,Z5994,Z2423,Z2423⟩,⟨Z3351,Z6870,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z7034,Z35⟩,⟨Z1127,(R (R Z5001 u78 78) u127 127),Z7772,Z1127⟩,⟨Z1895,(R Z5558 u127 127),Z1895,Z1895⟩,⟨Z2674,Z6356,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z311 7),Z3800,Z7239,(R u7 Z311 7)⟩,⟨Z1346,(R (R Z5111 u20 20) u84 84),Z1346,Z1346⟩,⟨Z2053,Z5722,Z2053,Z2053⟩,⟨Z2854,(R Z6636 u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4176 u20 20) u84 84),(R Z7365 u104 104),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1574 u32 32),Z5227,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2245,(R Z5831 u127 127),Z2245,Z2245⟩,⟨(R u121 Z3059 121),Z6802,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z913 u84 84),Z4574,Z7645,(R Z913 u84 84)⟩,⟨Z1779,(R Z5417 u127 127),Z1779,Z1779⟩,⟨(R u57 Z2512 57),Z6048,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3388,Z6891,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,Z7122,(R u65 Z69 65)⟩,⟨(R u71 Z1165 71),(R (R Z5037 u78 78) u112 112),(R Z7808 u104 104),(R u71 Z1165 71)⟩,⟨Z1925,Z5582,Z1925,Z1925⟩,⟨Z2706,Z6434,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z344 7),Z3840,Z7257,(R u7 Z344 7)⟩,⟨Z1389,(R (R (R Z5141 u20 20) u84 84) u112 112),Z1389,Z1389⟩,⟨Z2131,Z5748,Z2131,Z2131⟩,⟨(R u64 Z2887 64),Z6696,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z618,Z4316,Z7508,Z618⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5293 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u76 Z2284 76),(R Z5848 u112 112),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6831,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z967 u84 84),Z4644,(R Z7692 u104 104),(R Z967 u84 84)⟩,⟨Z1814,Z5456,Z1814,Z1814⟩,⟨(R (R Z2585 u54 54) u58 58),Z6104,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3446,Z6914,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3710,Z7156,(R Z164 u20 20)⟩,⟨(R u96 Z1217 96),(R (R Z5059 u20 20) u84 84),(R Z7835 u104 104),(R u96 Z1217 96)⟩,⟨(R Z1973 u104 104),Z5672,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2757,Z6496,Z2757,Z2757⟩⟩,⟨⟨Z440,(R Z4056 u78 78),Z7276,Z440⟩,⟨(R u76 Z1430 76),(R (R Z5167 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2189,(R Z5785 u127 127),Z2189,Z2189⟩,⟨(R u121 Z2950 121),Z6731,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4395 u112 112),Z7562,(R u7 Z719 7)⟩,⟨Z1723,(R Z5326 u127 127),Z1723,Z1723⟩,⟨Z2344,(R Z5870 u127 127),Z2344,Z2344⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6851 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z1067,(R Z4706 u127 127),Z7733,Z1067⟩,⟨Z1830,Z5484,Z1830,Z1830⟩,⟨Z2619,Z6164,Z2619,Z2619⟩,⟨Z3517,Z6963,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z6974,(R u1 Z6 1)⟩,⟨Z1075,(R Z4730 u127 127),Z7738,Z1075⟩,⟨Z1835,(R Z5490 u112 112),Z1835,Z1835⟩,⟨Z2635,Z6184,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3718,Z7170,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5066 u20 20) u84 84) u112 112),(R Z7845 u104 104),(R u57 Z1242 57)⟩,⟨(R u7 Z1981 7),Z5678,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2767,(R Z6516 u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u76 Z469 76),(R Z4086 u78 78),(R Z7284 u104 104),(R u76 Z469 76)⟩,⟨Z1447,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1447,Z1447⟩,⟨Z2204,Z5792,Z2204,Z2204⟩,⟨(R u121 Z2955 121),(R Z6743 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z811,Z4476,Z7589,Z811⟩,⟨Z1735,(R Z5366 u112 112),Z1735,Z1735⟩,⟨(R u126 Z2382 126),Z5958,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6858 u104 104),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3582,(R Z7004 u104 104),(R u65 Z24 65)⟩,⟨Z1113,(R Z4947 u78 78),(R Z7760 u104 104),Z1113⟩,⟨(R Z1866 u104 104),Z5530,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2660,Z6256,Z2660,Z2660⟩⟩,⟨⟨Z271,Z3776,(R Z7222 u104 104),Z271⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5092 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2024 u104 104),Z5702,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2826,(R Z6584 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4152 u20 20) u84 84),Z7334,(R Z545 u79 79)⟩,⟨Z1499,(R (R Z5188 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2234,(R Z5815 u127 127),Z2234,Z2234⟩,⟨(R u57 Z3022 57),Z6766,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z887 u20 20),Z4546,Z7609,(R Z887 u20 20)⟩,⟨Z1758,Z5403,Z1758,Z1758⟩,⟨(R (R Z2449 u79 79) u112 112),Z6008,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3359,Z6878,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7052,(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R Z5018 u78 78),(R Z7787 u104 104),(R u7 Z1137 7)⟩,⟨Z1902,(R Z5565 u127 127),Z1902,Z1902⟩,⟨(R Z2689 u20 20),(R Z6384 u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z325 71),Z3809,Z7244,(R u71 Z325 71)⟩,⟨Z1369,(R (R Z5128 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u57 Z2089 57),(R Z5732 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,Z6660,Z2864,Z2864⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7381,(R u80 (R u76 Z589 76) 80)⟩,⟨(R u96 Z1581 96),Z5256,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2254,(R Z5837 u127 127),Z2254,Z2254⟩,⟨(R u64 Z3089 64),Z6812,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z932,(R Z4594 u112 112),(R Z7662 u104 104),Z932⟩,⟨Z1791,Z5426,Z1791,Z1791⟩,⟨(R u121 Z2542 121),Z6066,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3417,(R Z6896 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3671,Z7134,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5044 u78 78),Z7817,(R u71 Z1174 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5654,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2717 u84 84),Z6452,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u1 Z404 1),Z3868,Z7262,(R u1 Z404 1)⟩,⟨Z1394,(R (R (R Z5150 u20 20) u84 84) u112 112),Z1394,Z1394⟩,⟨(R (R Z2161 u46 46) u58 58),Z5758,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2911,Z6713,Z2911,Z2911⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4342 u112 112),Z7531,(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5302 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5858,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3204 126),Z6840,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z1028,(R Z4652 u112 112),Z7708,Z1028⟩,⟨Z1819,Z5462,Z1819,Z1819⟩,⟨Z2596,Z6124,Z2596,Z2596⟩,⟨Z3455,Z6921,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R Z6987 u104 104),(R u1 Z12 1)⟩,⟨Z1082,(R (R (R Z4906 u20 20) u78 78) u84 84),(R Z7743 u104 104),Z1082⟩,⟨Z1839,Z5496,Z1839,Z1839⟩,⟨Z2645,Z6200,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,Z7178,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1270 121),(R (R Z5070 u20 20) u84 84),Z7851,(R u121 Z1270 121)⟩,⟨(R u7 Z1990 7),(R Z5686 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2800 126),Z6528,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4121 u20 20) u84 84),Z7288,(R u76 Z482 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5176 u20 20) u84 84) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2212,(R Z5796 u112 112),Z2212,Z2212⟩,⟨(R u121 Z2959 121),Z6751,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4490,Z7593,(R u65 Z840 65)⟩,⟨Z1741,(R Z5372 u127 127),Z1741,Z1741⟩,⟨Z2402,Z5976,Z2402,Z2402⟩,⟨Z3321,Z6862,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z7012,(R u65 Z28 65)⟩,⟨Z1118,(R Z4963 u78 78),Z7764,Z1118⟩,⟨Z1871,(R Z5541 u127 127),Z1871,Z1871⟩,⟨Z2664,Z6272,Z2664,Z2664⟩⟩,⟨⟨(R Z296 u72 72),Z3783,Z7227,(R Z296 u72 72)⟩,⟨Z1319,(R (R Z5097 u20 20) u84 84),Z1319,Z1319⟩,⟨Z2042,(R Z5706 u127 127),Z2042,Z2042⟩,⟨Z2839,Z6596,Z2839,Z2839⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4162 u20 20) u84 84) u112 112),Z7353,(R u76 Z576 76)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2238,(R Z5820 u112 112),Z2238,Z2238⟩,⟨(R u57 Z3032 57),(R Z6774 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z899,Z4556,(R Z7623 u104 104),Z899⟩,⟨Z1762,Z5408,Z1762,Z1762⟩,⟨(R (R Z2453 u79 79) u127 127),Z6024,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3376,Z6882,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7092,(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R Z5026 u78 78),Z7796,(R u7 Z1145 7)⟩,⟨Z1914,Z5572,Z1914,Z1914⟩,⟨Z2694,Z6408,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z332 71),Z3824,Z7249,(R u71 Z332 71)⟩,⟨Z1378,(R (R Z5133 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u121 Z2117 121),(R (R Z5737 u112 112) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2875 u127 127),(R Z6674 u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4228 u112 112),Z7393,(R u76 Z596 76)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5270 u112 112),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2271,(R Z5841 u112 112),Z2271,Z2271⟩,⟨Z3117,Z6817,Z3117,Z3117⟩⟩,⟨⟨(R Z941 u20 20),(R Z4618 u127 127),Z7671,(R Z941 u20 20)⟩,⟨Z1797,Z5444,Z1797,Z1797⟩,⟨(R u121 Z2550 121),Z6080,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3425,Z6900,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3679,Z7142,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5048 u78 78),(R Z7825 u104 104),(R (R Z1203 u20 20) u32 32)⟩,⟨Z1956,(R Z5662 u127 127),Z1956,Z1956⟩,⟨Z2735,Z6468,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),Z3915,(R Z7267 u104 104),(R u65 Z422 65)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R Z5157 u20 20) u84 84),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2177,(R Z5770 u112 112),Z2177,Z2177⟩,⟨(R (R Z2928 u104 104) u128 128),Z6721,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4366 u127 127),(R Z7541 u104 104),(R Z651 u79 79)⟩,⟨(R u65 Z1698 65),(R Z5312 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2326,Z5863,Z2326,Z2326⟩,⟨(R u126 Z3208 126),Z6844,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z1046,(R Z4660 u112 112),Z7716,Z1046⟩,⟨Z1823,Z5473,Z1823,Z1823⟩,⟨Z2605,Z6136,Z2605,Z2605⟩,⟨Z3495,(R Z6954 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3551,Z6993,(R u1 Z16 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4916 u20 20) u78 78) u84 84),Z7750,(R (R Z1102 u30 30) u54 54)⟩,⟨Z1852,Z5504,Z1852,Z1852⟩,⟨Z2649,Z6218,Z2649,Z2649⟩⟩,⟨⟨Z247,Z3739,Z7185,Z247⟩,⟨(R u121 Z1277 121),(R (R Z5079 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1996 7),(R Z5691 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),Z6548,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4130 u20 20) u84 84),Z7292,(R Z515 u12 12)⟩,⟨Z1484,(R (R Z5180 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2220,(R (R Z5801 u112 112) u127 127),Z2220,Z2220⟩,⟨(R u121 Z2963 121),Z6755,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4508,Z7599,(R u65 Z849 65)⟩,⟨Z1749,Z5392,Z1749,Z1749⟩,⟨Z2411,Z5988,Z2411,Z2411⟩,⟨Z3326,Z6867,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,Z7018,(R u65 Z32 65)⟩,⟨Z1124,(R Z4993 u78 78),Z7769,Z1124⟩,⟨Z1888,Z5551,Z1888,Z1888⟩,⟨Z2668,Z6288,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z305 7),Z3789,Z7236,(R u7 Z305 7)⟩,⟨Z1339,(R (R Z5107 u20 20) u84 84),Z1339,Z1339⟩,⟨Z2050,(R Z5716 u127 127),Z2050,Z2050⟩,⟨Z2850,Z6620,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4170 u20 20) u84 84),Z7359,(R u76 Z580 76)⟩,⟨Z1566,(R Z5215 u112 112),Z1566,Z1566⟩,⟨Z2242,(R Z5827 u127 127),Z2242,Z2242⟩,⟨(R u121 Z3047 121),Z6798,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z910,(R Z4564 u112 112),Z7630,Z910⟩,⟨Z1767,(R Z5414 u127 127),Z1767,Z1767⟩,⟨(R u64 Z2471 64),Z6034,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3384,Z6888,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7109,(R u65 Z66 65)⟩,⟨(R u71 Z1158 71),(R Z5033 u78 78),Z7801,(R u71 Z1158 71)⟩,⟨Z1922,Z5578,Z1922,Z1922⟩,⟨Z2700,Z6424,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z338 7),Z3835,Z7253,(R u7 Z338 7)⟩,⟨Z1385,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1385,Z1385⟩,⟨(R u121 Z2125 121),(R Z5742 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2884,(R Z6688 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z609,Z4290,Z7494,Z609⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5285 u112 112),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u76 Z2278 76),(R Z5845 u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3121,Z6825,Z3121,Z3121⟩⟩,⟨⟨Z961,Z4631,Z7686,Z961⟩,⟨Z1805,Z5448,Z1805,Z1805⟩,⟨(R (R Z2581 u54 54) u58 58),Z6092,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3441,Z6909,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z7151,Z141⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5055 u78 78) u127 127),Z7831,(R (R Z1207 u20 20) u32 32)⟩,⟨Z1968,Z5669,Z1968,Z1968⟩,⟨(R (R Z2743 u54 54) u61 61),Z6484,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3947 u112 112),(R Z7273 u104 104),(R u65 Z430 65)⟩,⟨Z1424,(R (R Z5163 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2186,(R Z5778 u127 127),Z2186,Z2186⟩,⟨(R u57 Z2947 57),(R Z6726 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4386,Z7548,(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5320 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2336,(R Z5867 u127 127),Z2336,Z2336⟩,⟨(R u64 Z3220 64),Z6848,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z1054,(R (R Z4670 u112 112) u127 127),Z7727,Z1054⟩,⟨Z1827,(R Z5480 u127 127),Z1827,Z1827⟩,⟨Z2611,(R Z6152 u104 104),Z2611,Z2611⟩,⟨Z3503,Z6959,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z6997,(R u65 Z20 65)⟩,⟨Z1106,(R Z4932 u78 78),(R Z7754 u104 104),Z1106⟩,⟨Z1859,Z5524,Z1859,Z1859⟩,⟨Z2656,Z6240,Z2656,Z2656⟩⟩,⟨⟨Z267,Z3756,Z7215,Z267⟩,⟨Z1288,(R (R Z5084 u20 20) u84 84),Z1288,Z1288⟩,⟨(R u71 Z2019 71),(R Z5697 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z6568,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4144 u20 20) u84 84),Z7320,(R u76 Z522 76)⟩,⟨Z1495,(R (R Z5184 u20 20) u84 84),Z1495,Z1495⟩,⟨Z2226,(R Z5810 u127 127),Z2226,Z2226⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6759 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4524,Z7604,(R u65 Z856 65)⟩,⟨Z1754,(R Z5399 u112 112),Z1754,Z1754⟩,⟨Z2425,Z5996,Z2425,Z2425⟩,⟨Z3352,(R Z6874 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,Z7040,(R u1 Z36 1)⟩,⟨Z1128,(R Z5004 u78 78),(R Z7777 u104 104),Z1128⟩,⟨Z1897,(R Z5559 u112 112),Z1897,Z1897⟩,⟨Z2677,Z6360,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z314 7),Z3801,Z7240,(R u7 Z314 7)⟩,⟨Z1347,(R (R Z5112 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2054,Z5723,Z2054,Z2054⟩,⟨Z2855,Z6644,Z2855,Z2855⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4178 u20 20) u84 84),Z7367,(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1577 u32 32),Z5231,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2247,Z5832,Z2247,Z2247⟩,⟨(R u121 Z3060 121),Z6806,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z914 u84 84),Z4578,(R Z7647 u104 104),(R Z914 u84 84)⟩,⟨Z1787,Z5419,Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z6050,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3390,Z6892,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7126,(R u65 Z70 65)⟩,⟨(R u71 Z1167 71),(R (R Z5038 u78 78) u112 112),(R Z7809 u104 104),(R u71 Z1167 71)⟩,⟨Z1928,(R Z5583 u127 127),Z1928,Z1928⟩,⟨Z2709,Z6436,Z2709,Z2709⟩⟩,⟨⟨Z387,Z3854,Z7258,Z387⟩,⟨Z1390,(R (R Z5142 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2136,(R Z5749 u127 127),Z2136,Z2136⟩,⟨Z2888,Z6700,Z2888,Z2888⟩⟩,⟨⟨Z620,Z4322,Z7513,Z620⟩,⟨Z1659,(R Z5294 u112 112),Z1659,Z1659⟩,⟨(R u76 Z2288 76),(R (R Z5849 u112 112) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6832,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z968 u84 84),(R Z4646 u127 127),Z7696,(R Z968 u84 84)⟩,⟨Z1815,(R Z5457 u112 112),Z1815,Z1815⟩,⟨(R (R Z2586 u54 54) u58 58),Z6108,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3447,Z6915,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3712,(R Z7158 u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R u96 Z1223 96),(R (R Z5061 u20 20) u84 84),(R Z7836 u104 104),(R u96 Z1223 96)⟩,⟨(R Z1974 u104 104),(R Z5673 u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2758,Z6500,Z2758,Z2758⟩⟩,⟨⟨Z459,(R Z4062 u78 78),Z7277,Z459⟩,⟨(R u96 (R u76 Z1432 76) 96),(R (R Z5168 u20 20) u84 84),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2194,Z5786,Z2194,Z2194⟩,⟨(R u121 Z2951 121),Z6735,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4408,Z7569,(R u7 Z720 7)⟩,⟨Z1724,(R Z5333 u112 112),Z1724,Z1724⟩,⟨Z2345,(R Z5871 u127 127),Z2345,Z2345⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6852,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z1070,(R Z4707 u127 127),Z7734,Z1070⟩,⟨Z1831,Z5486,Z1831,Z1831⟩,⟨Z2620,Z6166,Z2620,Z2620⟩,⟨Z3519,(R Z6966 u104 104),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R Z6977 u104 104),(R u1 Z7 1)⟩,⟨Z1076,(R Z4732 u127 127),Z7740,Z1076⟩,⟨Z1836,(R Z5491 u112 112),Z1836,Z1836⟩,⟨Z2637,Z6188,Z2637,Z2637⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3719,Z7175,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5067 u20 20) u84 84),(R Z7846 u104 104),(R u57 Z1248 57)⟩,⟨(R u7 Z1984 7),(R Z5679 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2769,Z6518,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4096 u78 78) u112 112),(R Z7285 u104 104),(R u76 Z470 76)⟩,⟨Z1458,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1458,Z1458⟩,⟨Z2206,Z5793,Z2206,Z2206⟩,⟨(R u121 Z2956 121),Z6744,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4478,Z7590,(R u1 Z814 1)⟩,⟨Z1736,Z5368,Z1736,Z1736⟩,⟨(R u126 Z2391 126),Z5962,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3317,Z6859,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3583,Z7006,(R u65 Z25 65)⟩,⟨Z1114,(R Z4950 u78 78),(R Z7761 u104 104),Z1114⟩,⟨(R Z1867 u104 104),Z5534,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2661,Z6260,Z2661,Z2661⟩⟩,⟨⟨Z292,Z3778,Z7223,Z292⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5093 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2035,Z5703,Z2035,Z2035⟩,⟨Z2827,Z6586,Z2827,Z2827⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4154 u20 20) u84 84),Z7342,(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2235,(R Z5816 u127 127),Z2235,Z2235⟩,⟨(R u57 Z3029 57),Z6767,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z888 u20 20),Z4548,(R Z7613 u104 104),(R Z888 u20 20)⟩,⟨Z1759,Z5404,Z1759,Z1759⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z6012 u104 104),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3372,Z6879,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,Z7066,(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),(R (R Z5020 u78 78) u127 127),(R Z7789 u104 104),(R u7 Z1139 7)⟩,⟨Z1903,(R Z5569 u112 112),Z1903,Z1903⟩,⟨(R Z2691 u20 20),Z6392,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z326 71),Z3818,Z7245,(R u71 Z326 71)⟩,⟨Z1372,(R (R Z5130 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u57 Z2095 57),(R Z5733 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2872 u127 127),Z6664,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7383 u104 104),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u96 Z1584 96),(R Z5257 u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2256,(R Z5838 u112 112),Z2256,Z2256⟩,⟨Z3091,(R Z6813 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z935,(R Z4596 u112 112),Z7665,Z935⟩,⟨Z1792,Z5427,Z1792,Z1792⟩,⟨(R u121 Z2544 121),Z6068,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3420,Z6897,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3674,Z7136,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5045 u78 78),Z7821,(R u71 Z1175 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5656 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2718 u84 84),Z6456,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u1 Z405 1),Z3875,Z7264,(R u1 Z405 1)⟩,⟨Z1398,(R (R Z5151 u20 20) u84 84),Z1398,Z1398⟩,⟨(R (R Z2162 u46 46) u58 58),Z5759,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2917,Z6714,Z2917,Z2917⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4344 u112 112),Z7532,(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5306 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5859 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),Z6841,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z1032,(R Z4654 u112 112),(R Z7713 u104 104),Z1032⟩,⟨Z1820,(R Z5463 u127 127),Z1820,Z1820⟩,⟨Z2598,Z6126,Z2598,Z2598⟩,⟨Z3456,Z6947,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,Z6988,(R u1 Z13 1)⟩,⟨Z1088,(R (R (R Z4912 u20 20) u78 78) u84 84),Z7744,Z1088⟩,⟨Z1846,Z5499,Z1846,Z1846⟩,⟨Z2646,Z6208,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,Z7179,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1271 121),(R (R Z5071 u20 20) u84 84),Z7852,(R u121 Z1271 121)⟩,⟨(R u7 Z1992 7),(R Z5687 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2803 126),Z6532,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4124 u20 20) u84 84),Z7289,(R Z491 u78 78)⟩,⟨Z1475,(R (R (R (R Z5177 u20 20) u84 84) u112 112) u127 127),Z1475,Z1475⟩,⟨Z2213,(R Z5798 u112 112),Z2213,Z2213⟩,⟨(R u121 Z2960 121),Z6752,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4494,Z7594,(R u65 Z843 65)⟩,⟨Z1743,(R Z5375 u112 112),Z1743,Z1743⟩,⟨Z2404,Z5978,Z2404,Z2404⟩,⟨Z3322,(R Z6864 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,Z7013,(R u65 Z29 65)⟩,⟨Z1119,(R Z4964 u78 78),Z7765,Z1119⟩,⟨Z1876,Z5545,Z1876,Z1876⟩,⟨Z2665,(R Z6276 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3784,(R Z7233 u104 104),(R (R Z297 u72 72) u78 78)⟩,⟨Z1322,(R (R Z5100 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2044,(R Z5707 u127 127),Z2044,Z2044⟩,⟨Z2846,Z6600,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z4164 u20 20) u84 84) u112 112),Z7355,(R u80 (R u76 Z577 76) 80)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5201 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2239,(R Z5821 u112 112),Z2239,Z2239⟩,⟨(R u57 Z3033 57),Z6775,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z907,Z4558,(R Z7624 u104 104),Z907⟩,⟨Z1763,Z5410,Z1763,Z1763⟩,⟨Z2459,Z6028,Z2459,Z2459⟩,⟨Z3378,Z6884,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7095,(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),(R (R Z5028 u78 78) u127 127),(R Z7798 u104 104),(R u7 Z1146 7)⟩,⟨Z1919,Z5574,Z1919,Z1919⟩,⟨Z2695,Z6412,Z2695,Z2695⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z3825,Z7250,(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1379,(R (R Z5134 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u121 Z2119 121),Z5738,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2876 u127 127),(R Z6676 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z599,Z4266,Z7395,Z599⟩,⟨(R u96 Z1637 96),Z5275,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u76 Z2272 76),(R (R Z5842 u112 112) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3118 u128 128),Z6819,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z942 u20 20),(R Z4620 u127 127),Z7676,(R Z942 u20 20)⟩,⟨Z1799,Z5445,Z1799,Z1799⟩,⟨(R u121 Z2551 121),(R Z6082 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3427,Z6904,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,Z7143,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5050 u78 78) u127 127),Z7827,(R (R Z1204 u20 20) u32 32)⟩,⟨Z1957,Z5663,Z1957,Z1957⟩,⟨Z2738,Z6472,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),Z3927,Z7268,(R u65 Z424 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z5158 u20 20) u84 84) u112 112),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2180,(R Z5771 u112 112),Z2180,Z2180⟩,⟨(R (R Z2929 u104 104) u128 128),Z6723,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z657,(R Z4368 u127 127),Z7543,Z657⟩,⟨(R u65 Z1700 65),Z5313,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2330,Z5864,Z2330,Z2330⟩,⟨(R u126 Z3209 126),Z6845,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z1047,(R Z4662 u112 112),Z7717,Z1047⟩,⟨Z1824,(R Z5474 u112 112),Z1824,Z1824⟩,⟨Z2607,Z6138,Z2607,Z2607⟩,⟨Z3498,Z6955,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,Z6994,(R u1 Z17 1)⟩,⟨Z1103,(R (R (R Z4919 u20 20) u78 78) u84 84),Z7751,Z1103⟩,⟨Z1853,(R Z5505 u127 127),Z1853,Z1853⟩,⟨Z2651,Z6224,Z2651,Z2651⟩⟩,⟨⟨Z259,Z3750,Z7186,Z259⟩,⟨(R u121 Z1279 121),(R (R Z5080 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1997 7),(R (R Z5692 u112 112) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2812 126),(R Z6550 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4132 u20 20) u84 84),Z7308,(R Z517 u12 12)⟩,⟨Z1485,(R (R Z5181 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2221,Z5804,Z2221,Z2221⟩,⟨(R u121 Z2964 121),Z6756,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4510 u127 127),(R Z7600 u104 104),(R u65 Z851 65)⟩,⟨Z1750,Z5394,Z1750,Z1750⟩,⟨Z2413,Z5990,Z2413,Z2413⟩,⟨Z3328,Z6868,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3608,Z7020,(R u65 Z33 65)⟩,⟨Z1125,(R Z4999 u78 78),Z7770,Z1125⟩,⟨Z1893,(R Z5552 u112 112),Z1893,Z1893⟩,⟨Z2669,Z6292,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z306 7),Z3795,Z7237,(R u7 Z306 7)⟩,⟨Z1340,(R (R (R Z5108 u20 20) u84 84) u112 112),Z1340,Z1340⟩,⟨Z2051,Z5717,Z2051,Z2051⟩,⟨Z2851,Z6628,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4171 u20 20) u84 84),Z7361,(R u76 Z581 76)⟩,⟨Z1568,(R Z5221 u127 127),Z1568,Z1568⟩,⟨Z2243,Z5828,Z2243,Z2243⟩,⟨(R u121 Z3048 121),Z6799,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z911 u84 84),Z4566,Z7631,(R Z911 u84 84)⟩,⟨Z1770,Z5415,Z1770,Z1770⟩,⟨Z2507,Z6036,Z2507,Z2507⟩,⟨Z3385,Z6889,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7114,(R u65 Z67 65)⟩,⟨(R u71 Z1161 71),(R (R Z5035 u78 78) u127 127),(R Z7803 u104 104),(R u71 Z1161 71)⟩,⟨Z1923,(R Z5580 u127 127),Z1923,Z1923⟩,⟨Z2703,Z6428,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z340 7),Z3837,Z7254,(R u7 Z340 7)⟩,⟨Z1387,(R (R Z5138 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u121 Z2126 121),Z5745,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2885,Z6690,Z2885,Z2885⟩⟩,⟨⟨Z612,Z4298,Z7503,Z612⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5291 u127 127),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2282,(R (R Z5846 u112 112) u127 127),Z2282,Z2282⟩,⟨(R Z3123 u128 128),Z6828,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z964 u84 84),Z4636,Z7689,(R Z964 u84 84)⟩,⟨Z1808,Z5452,Z1808,Z1808⟩,⟨(R (R Z2582 u54 54) u58 58),Z6100,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3443,Z6911,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3696,(R Z7153 u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5056 u78 78) u127 127),Z7832,(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z1971 u104 104),Z5670,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6488,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3971 u127 127),Z7274,(R u65 Z431 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2187,Z5783,Z2187,Z2187⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6727,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4390,Z7549,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1706,Z5321,Z1706,Z1706⟩,⟨Z2339,(R Z5868 u127 127),Z2339,Z2339⟩,⟨(R u64 Z3221 64),Z6849,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z1058,(R (R Z4672 u112 112) u127 127),Z7728,Z1058⟩,⟨Z1828,(R Z5481 u112 112),Z1828,Z1828⟩,⟨Z2612,Z6154,Z2612,Z2612⟩,⟨Z3505,Z6961,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z6998,(R u65 Z21 65)⟩,⟨Z1107,(R (R Z4936 u78 78) u127 127),Z7755,Z1107⟩,⟨Z1860,(R Z5525 u112 112),Z1860,Z1860⟩,⟨Z2657,Z6244,Z2657,Z2657⟩⟩,⟨⟨Z268,Z3757,Z7218,Z268⟩,⟨Z1302,(R (R Z5086 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u71 Z2021 71),Z5698,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z6572,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4146 u20 20) u84 84),Z7322,(R u76 Z523 76)⟩,⟨Z1496,(R (R Z5185 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2230,Z5811,Z2230,Z2230⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6760,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z864,(R Z4528 u112 112),Z7605,Z864⟩,⟨Z1755,(R Z5400 u112 112),Z1755,Z1755⟩,⟨Z2426,Z6000,Z2426,Z2426⟩,⟨Z3353,(R Z6875 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3612,Z7042,(R u1 Z37 1)⟩,⟨Z1129,(R (R Z5005 u78 78) u112 112),Z7778,Z1129⟩,⟨Z1898,Z5561,Z1898,Z1898⟩,⟨Z2678,Z6368,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z315 7),Z3805,Z7241,(R u7 Z315 7)⟩,⟨Z1348,(R (R Z5113 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2055,(R Z5724 u127 127),Z2055,Z2055⟩,⟨Z2857,Z6648,Z2857,Z2857⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4180 u20 20) u84 84),(R Z7372 u104 104),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1578 u32 32),Z5248,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2248,(R Z5834 u127 127),Z2248,Z2248⟩,⟨(R Z3069 u127 127),Z6808,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z915,Z4580,Z7649,Z915⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨(R u121 Z2535 121),Z6052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3412,Z6893,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,Z7127,(R u65 Z71 65)⟩,⟨(R u71 Z1169 71),(R (R Z5039 u78 78) u112 112),(R Z7810 u104 104),(R u71 Z1169 71)⟩,⟨Z1931,Z5584,Z1931,Z1931⟩,⟨(R Z2714 u84 84),Z6440,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7259,(R u1 Z389 1)⟩,⟨Z1391,(R (R Z5146 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2151,Z5750,Z2151,Z2151⟩,⟨(R u64 Z2895 64),Z6704,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z621,Z4328,Z7518,Z621⟩,⟨(R u1 Z1663 1),(R Z5296 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2289 u112 112),(R Z5850 u112 112),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u126 Z3197 126),(R Z6834 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z969,(R Z4648 u127 127),Z7703,Z969⟩,⟨Z1816,Z5458,Z1816,Z1816⟩,⟨Z2589,Z6114,Z2589,Z2589⟩,⟨Z3449,Z6916,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3713,(R Z7163 u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z5063 u20 20) u84 84),Z7838,(R (R Z1231 u72 72) u84 84)⟩,⟨Z1975,Z5674,Z1975,Z1975⟩,⟨Z2761,Z6504,Z2761,Z2761⟩⟩,⟨⟨(R Z461 u12 12),(R Z4074 u78 78),(R Z7278 u104 104),(R Z461 u12 12)⟩,⟨(R u96 Z1433 96),(R (R Z5169 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2196,(R Z5787 u127 127),Z2196,Z2196⟩,⟨(R u121 Z2952 121),Z6738,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4420 u127 127),Z7580,(R u7 Z722 7)⟩,⟨Z1726,Z5359,Z1726,Z1726⟩,⟨Z2346,(R Z5872 u127 127),Z2346,Z2346⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6855,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z1072,Z4712,Z7735,Z1072⟩,⟨Z1832,(R Z5487 u127 127),Z1832,Z1832⟩,⟨Z2623,Z6168,Z2623,Z2623⟩,⟨Z3521,Z6967,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39186 ok39186)
