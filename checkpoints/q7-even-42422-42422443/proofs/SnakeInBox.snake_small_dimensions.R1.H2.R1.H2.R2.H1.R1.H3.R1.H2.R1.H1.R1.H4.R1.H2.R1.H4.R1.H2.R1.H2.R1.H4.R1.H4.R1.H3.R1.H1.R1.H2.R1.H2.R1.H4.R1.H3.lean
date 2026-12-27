import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s35670 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 765702101170208804) (lf 57349)) (node (lf 1053944579064430763) (lf 6641611578635998052380) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 51133264076821) (lf 135799618699284) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 1153014971685486606) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801155093) (lf 1116999920575774750) (lf 8560181056392919564330) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 1144001175227203614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117012018962530456) (lf 1071984266676387944) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 114852675792889672121417788) (lf 1062930883167911956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 837756402579759250) (lf 1035935129564659776) (lf 999902477678051388) (lf 837756402579759250)) (node (lf 68723839311931) (lf 8412580083304722071596) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930430971973) (lf 846766893925957640) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195139) (lf 1044919782924877850) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 6420241640352802766872) (lf 8560289158177139441734) (lf 1351717)) (node (lf 17114325167) (lf 1144019866924875840) (lf 17114325167) (lf 17114325167)) (node (lf 16846250155) (lf 1153042459476590600) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 999889283538255904) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3441021) (lf 8191201135623248773156) (lf 1597603)) (node (lf 130303739125925) (lf 9150449837458353291292) (lf 130303739125925) (lf 130303739125925)) (node (lf 990910679573217428) (lf 1044933530847346724) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9298276040562678857908) (lf 1044938474622779406) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6641530511650192507012) (lf 878297596391964716) (lf 9445795908718429044778) (lf 6641530511650192507012)) (node (lf 1466519) (lf 9371729708147047514152) (lf 1466519) (lf 1466519)) (node (lf 8389402717) (lf 122052099031048) (lf 8389402717) (lf 8389402717)) (node (lf 139104127525053) (lf 846758097833033748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10537361557) (lf 1117009268907638868) (lf 8191345264005464424508) (lf 10537361557)) (node (lf 68723570745373) (lf 1116988373153349678) (lf 68723570745373) (lf 68723570745373)) (node (lf 1062977070778040484) (lf 999892582073188360) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260687) (lf 84666959134746) (lf 3260687) (lf 3260687))) (node (node (lf 125906229469349) (lf 7822257240352062128152) (lf 8781695132953935151192) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 1144040757645852744) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 201219084509286) (lf 81368424022030) (lf 201219084509286) (lf 201219084509286)) (node (lf 3375425) (lf 118753161773088) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 954870333587488792) (lf 8191327236412815376420) (lf 13355901063)) (node (lf 130853629149350) (lf 9150611967044938924060) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798002144061571222) (lf 127555362160688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283609) (lf 999917870841004046) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642899) (lf 954870335063883822) (lf 129749620391984) (lf 14429642899)) (node (lf 3825541145) (lf 9371810772940340330536) (lf 3825541145) (lf 3825541145)) (node (lf 1576329145255452758) (lf 1062930883167813640) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304358985919) (lf 972858889278619668) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 52228882915343) (lf 1135032463510175844) (lf 999907975236206660) (lf 52228882915343)) (node (lf 106115557073053) (lf 9298023803242437673012) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266164902) (lf 891816085010481160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277083) (lf 972862187813503002) (lf 3277083) (lf 3277083))) (node (node (lf 15503515811) (lf 7896161310237346398232) (lf 9445804944504986124382) (lf 15503515811)) (node (lf 1468229559387742214) (lf 12012879880) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2105583) (lf 93461307195406) (lf 2105583) (lf 2105583)) (node (lf 3473749) (lf 118753161936928) (lf 3473749) (lf 3473749)))) (node (node (node (lf 148436083138566) (lf 963877533110681628) (lf 93463052156970) (lf 148436083138566)) (node (lf 1466531) (lf 783713201413275678) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 135804182265924) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980598971) (lf 1153051255569743886) (lf 16980598971) (lf 16980598971))) (node (node (lf 119309428007061) (lf 1135014320561684532) (lf 1044956066809086000) (lf 119309428007061)) (node (lf 94905178124558541550665754) (lf 6641611587432091074604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329633) (lf 1153006175592333320) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889394241) (lf 8191345242015231868948) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 35736342732825) (lf 7895909108658213191704) (lf 1044957166320730180) (lf 35736342732825)) (node (lf 4362592287) (lf 963875879145504832) (lf 4362592287) (lf 4362592287)) (node (lf 16712016103) (lf 972886377069330440) (lf 16712016103) (lf 16712016103)) (node (lf 3375401) (lf 8707854079378573721626) (lf 3375401) (lf 3375401))) (node (node (lf 127554691580068) (lf 8412426952121298173980) (lf 127554691580068) (lf 127554691580068)) (node (lf 1794243) (lf 16576151566) (lf 1794243) (lf 1794243)) (node (lf 2007267) (lf 972867685371379726) (lf 2007267) (lf 2007267)) (node (lf 3440993) (lf 1071975465952673824) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286727) (lf 3375481) (lf 9445498667844487168036) (lf 286727)) (node (lf 26941055131685) (lf 6862999529118679597084) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762089264516544363790356) (lf 135804584968224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564533) (lf 118753161773070) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840616371656237074) (lf 878297596123529256) (lf 8707836073776157229098) (lf 83418980840616371656237074)) (node (lf 466967) (lf 7084324435803647606824) (lf 466967) (lf 466967)) (node (lf 14832853203) (lf 1153051258992459884) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768189) (lf 7969732111551181389844) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 981886983952621714) (lf 116561319460936) (lf 1153024867290349628) (lf 981886983952621714)) (node (lf 33539064438813) (lf 6862999539014284247086) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280644) (lf 990882084149297160) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 738675005847797786) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 7822194189957278826520) (lf 9445777909713082318918) (lf 55528894308389)) (node (lf 35738356162593) (lf 116554675683400) (lf 35738356162593) (lf 35738356162593)) (node (lf 68726792429613) (lf 1153043558988234760) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522869) (lf 1153011673150554144) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 972867685371641892) (lf 2483101701)) (node (lf 12684992677) (lf 1035913683047874588) (lf 12684992677) (lf 12684992677)) (node (lf 1098999269854716052) (lf 1071955128611618852) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 974935) (lf 108856349327374) (lf 974935) (lf 974935))) (node (node (lf 7822230220957683957892) (lf 107213927022636) (lf 972880879511109680) (lf 7822230220957683957892)) (node (lf 1368215) (lf 8412526037910170271784) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 140746078404616) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 999880487445331988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832345243) (lf 1026938375871692886) (lf 9445723861019995635772) (lf 14832345243)) (node (lf 106115557187765) (lf 9150611976940543574062) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892455) (lf 1153014971685486600) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 1044919782925008922) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113757855906) (lf 8486340027006813945880) (lf 8707863122861712195676) (lf 8412526040113757855906)) (node (lf 140750441906360) (lf 1117009263874277460) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040943847) (lf 1071938082556772366) (lf 16040943847) (lf 16040943847)) (node (lf 3547567) (lf 129749620228128) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098481635332) (lf 1035935126880305176) (lf 9445705833427346587684) (lf 9740061028098481635332)) (node (lf 35737416622125) (lf 9298275991627431346204) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 140754065293360) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 1044956066809085966) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1253401) (lf 1035935128356700206) (lf 990900775847247920) (lf 1253401)) (node (lf 12416622761) (lf 1035920280117641256) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 738675003700232200) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099733975230) (lf 1062930883168206868) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365592731) (lf 1144040762276560998) (lf 1153030364848504900) (lf 122608365592731)) (node (lf 139100905971885) (lf 8412580091001303466042) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273498697) (lf 1044938474622779400) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359007) (lf 1062934181703090202) (lf 3359007) (lf 3359007))) (node (node (lf 8486285992611741450374) (lf 963853889584152600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457193447558) (lf 108856349188104) (lf 126457193447558) (lf 126457193447558)) (node (lf 2105577) (lf 108856349032462) (lf 2105577) (lf 2105577)) (node (lf 3424599) (lf 129749620391968) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204243) (lf 1116999920441557020) (lf 1062942977795948586) (lf 1204243)) (node (lf 33538661720085) (lf 7084360459103108497438) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 135805256138820) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250171) (lf 693635711039127572) (lf 16846250171) (lf 16846250171))) (node (node (lf 972878684850667668) (lf 954870335869190202) (lf 1044957166320730160) (lf 972878684850667668)) (node (lf 138001394393243) (lf 783720899605282860) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695256) (lf 103358119804936) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304359002361) (lf 9445723839029763080212) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10625612834976808796184) (lf 6346391613663047041048) (lf 1062977062656868420) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 1135012667535720512) (lf 8523341883) (lf 8523341883)) (node (lf 15638241449) (lf 1062958370958917640) (lf 15638241449) (lf 15638241449)) (node (lf 3522857) (lf 8707863086577828479002) (lf 3522857) (lf 3522857))) (node (node (lf 32438747504683) (lf 6420223628153316507676) (lf 32438747504683) (lf 32438747504683)) (node (lf 761925) (lf 16576282638) (lf 761925) (lf 761925)) (node (lf 2023603) (lf 1062939679260966926) (lf 2023603) (lf 2023603)) (node (lf 3391845) (lf 1062970465587003424) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 999889283538354212) (lf 1204357)) (node (lf 59926403964965) (lf 837755299040804892) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510599237843) (lf 130853897093152) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712114389) (lf 129749620228110) (lf 16712114389) (lf 16712114389))) (node (node (lf 99516071190675) (lf 107213658587176) (lf 8781641064469639168042) (lf 99516071190675)) (node (lf 93696104730989123072213014) (lf 9297933724652820332584) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 2147598344) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719085) (lf 8781388850795878055956) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129505521691) (lf 126456924258376) (lf 8707755018878469062716) (lf 51129505521691)) (node (lf 35738221977629) (lf 9150422825756193669166) (lf 35738221977629) (lf 35738221977629)) (node (lf 107598678076773038304034852) (lf 1071946878649925640) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211529) (lf 8781388854094412939290) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 7822203197156533583896) (lf 8191345279398627213400) (lf 88255274378863047984037892)) (node (lf 70922862567457) (lf 1117010363385823304) (lf 70922862567457) (lf 70922862567457)) (node (lf 16980484331) (lf 1071986461069115400) (lf 16980484331) (lf 16980484331)) (node (lf 3522871) (lf 990885382684229664) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3309953) (lf 1062939679261229092) (lf 4630814725)) (node (lf 1062952877763674276) (lf 9150539909450900865052) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103367511432038939215052822) (lf 1044933531249999914) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023639) (lf 127550328700942) (lf 2023639) (lf 2023639))) (node (node (lf 5838675991) (lf 1035935128222482476) (lf 1062952873400696880) (lf 5838675991)) (node (lf 1515577) (lf 8412553059507934543912) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 765693303332175880) (lf 138553297944732) (lf 138553297944732)) (node (lf 70927023825007) (lf 846758098370002964) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 121508719730837) (lf 1144031966183538774) (lf 9445732868219250393148) (lf 121508719730837)) (node (lf 103916399665325) (lf 837768493180338228) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108608643271) (lf 118753161773064) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375385) (lf 846761396904886298) (lf 3375385) (lf 3375385))) (node (node (lf 8412526040113757855876) (lf 7822284261949826400280) (lf 9445777921807710224476) (lf 8412526040113757855876)) (node (lf 5704851525) (lf 1144052852273938528) (lf 5704851525) (lf 5704851525)) (node (lf 16040911023) (lf 765696601867108366) (lf 16040911023) (lf 16040911023)) (node (lf 3293509) (lf 891816085010481184) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152083657170950) (lf 878294296783290396) (lf 9445723847825856102436) (lf 9740205152083657170950)) (node (lf 1369121227842879528) (lf 7084306415907579953182) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 48934106603545) (lf 1044938479656304700) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302006923448) (lf 1044957166320730126) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 48930482233353) (lf 878304193998700596) (lf 1071965570347876400) (lf 48930482233353)) (node (lf 12953526425) (lf 1026913080728879144) (lf 12953526425) (lf 12953526425)) (node (lf 122610177982622) (lf 84666958954504) (lf 122610177982622) (lf 122610177982622)) (node (lf 70927023841401) (lf 8707754996888236507156) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122058542669978) (lf 5829873772398985314328) (lf 1062968266563715140) (lf 122058542669978)) (node (lf 9298023808194401697964) (lf 1144016568389795898) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 57731273269289) (lf 108856349327368) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244321) (lf 8707755000186771390490) (lf 3244321) (lf 3244321))) (node (node (lf 57727112224777) (lf 6346391615862070296604) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 135804182265864) (lf 57730333745223) (lf 57730333745223)) (node (lf 958547) (lf 127550328406030) (lf 958547) (lf 958547)) (node (lf 3277145) (lf 999907975236206624) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10403111059) (lf 878300893987373086) (lf 891806189405896746) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 9150422816960100646942) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426767385) (lf 1062958375723958342) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926889558109) (lf 8781343814799604269076) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 32437673631771) (lf 1116999922454822970) (lf 1062977062656868400) (lf 32437673631771)) (node (lf 9224227824150620029098) (lf 7084360466799689891884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 120952453333000) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969537) (lf 8707908119275567382548) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10625756967207516209176) (lf 8412426949922274918424) (lf 1153051255569743940) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 9298113881832055013440) (lf 12953575611) (lf 12953575611)) (node (lf 16040960235) (lf 999917870841004040) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 8781713113267584204826) (lf 3309867) (lf 3309867))) (node (node (lf 1342104577746755618) (lf 756690505747988508) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14430150867) (lf 127555362160654) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 846770192460890126) (lf 1859795) (lf 1859795)) (node (lf 3457383) (lf 1062971565098647584) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1153011673150652452) (lf 1335431)) (node (lf 59927477755949) (lf 864776895194464284) (lf 59927477755949) (lf 59927477755949)) (node (lf 121510599237781) (lf 90164517298212) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549813) (lf 891816085010481166) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525703317) (lf 1035935127954047016) (lf 8707908131370195288106) (lf 117108525703317)) (node (lf 1515671) (lf 783718698971414568) (lf 1515671) (lf 1515671)) (node (lf 9224371956933029675162) (lf 103358119657480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 7969759133148945661972) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537319477269) (lf 963886881576763476) (lf 8560262131081817030716) (lf 33537319477269)) (node (lf 68723839311901) (lf 1026916379263565870) (lf 68723839311901) (lf 68723839311901)) (node (lf 134705812644005) (lf 93463052107784) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 8560054946807259938842) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436579) (lf 810731500642664472) (lf 9445723876413158424664) (lf 125906229436579)) (node (lf 96718788228421268288176160) (lf 1035953265466703944) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16980484269) (lf 738671705165299726) (lf 16980484269) (lf 16980484269)) (node (lf 3178813) (lf 1153014971685486624) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1105927) (lf 878300893584719896) (lf 8560181053094384680996) (lf 1105927)) (node (lf 61026184060943) (lf 1026906483659112476) (lf 61026184060943) (lf 61026184060943)) (node (lf 122610110881991) (lf 135802302988336) (lf 122610110881991) (lf 122610110881991)) (node (lf 113643749955258445950943288) (lf 990900775847247886) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671562903) (lf 878300895061114926) (lf 118753161936944) (lf 10671562903)) (node (lf 8120639541) (lf 864783492264230952) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 972858889278226440) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 8560136008302017871892) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 18144022454287) (lf 138551552344160) (lf 9445795918614033694780) (lf 18144022454287)) (node (lf 139100906021021) (lf 7822284277342989189172) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407143297191) (lf 129749620228104) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522841) (lf 8707709964190497603610) (lf 3522841) (lf 3522841))) (node (node (lf 11342766243) (lf 963853888912949272) (lf 8781695136252470034526) (lf 11342766243)) (node (lf 1630279) (lf 135800021008392) (lf 1630279) (lf 1630279)) (node (lf 16040960233) (lf 1044919782924828686) (lf 16040960233) (lf 16040960233)) (node (lf 3293511) (lf 1062952873400696864) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1417373) (lf 878304192388087836) (lf 8707908128071660404772) (lf 1417373)) (node (lf 434227) (lf 6420241643651337650206) (lf 434227) (lf 434227)) (node (lf 66526426882121) (lf 1071960077420576828) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523833403) (lf 1062977062656868366) (lf 8523833403) (lf 8523833403))) (node (node (lf 84628054252196339615170568) (lf 107214464090164) (lf 1044953867785797680) (lf 84628054252196339615170568)) (node (lf 16711622809) (lf 9150611973642008690728) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 999883785980035080) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 8560262109091584475156) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53328528793629) (lf 6862891440528599253016) (lf 1044956066809086020) (lf 53328528793629)) (node (lf 9298023808193998979228) (lf 1035930175722487866) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500509225) (lf 127550328700936) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195173) (lf 8560262112390119358490) (lf 3195173) (lf 3195173))) (node (node (lf 89464347826477860678582280) (lf 711654507863588892) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 48933166948361) (lf 129754385448968) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 765702099425329166) (lf 811091) (lf 811091)) (node (lf 3277151) (lf 990910671452045344) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1220629) (lf 954870333990141982) (lf 1044928579018194986) (lf 1220629)) (node (lf 134702859460757) (lf 9150449838557864919070) (lf 134702859460757) (lf 134702859460757)) (node (lf 136903762043033) (lf 1062971569863491678) (lf 136903762043033) (lf 136903762043033)) (node (lf 68726792364093) (lf 891794094777696276) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1270046982634954770) (lf 954870336271843392) (lf 1153051255569743920) (lf 1270046982634954770)) (node (lf 1548349) (lf 9297996777246626889772) (lf 1548349) (lf 1548349)) (node (lf 15772475619) (lf 130849265942536) (lf 15772475619) (lf 15772475619)) (node (lf 17249050817) (lf 9445804903823055896596) (lf 17249050817) (lf 17249050817))) (node (node (lf 15235063971) (lf 7084306412609045069848) (lf 8707836089169320017990) (lf 15235063971)) (node (lf 12819325103) (lf 1026926274868412480) (lf 12819325103) (lf 12819325103)) (node (lf 16040943843) (lf 999920069864292360) (lf 16040943843) (lf 16040943843)) (node (lf 3244337) (lf 90164517175328) (lf 3244337) (lf 3244337))) (node (node (lf 102815948431523) (lf 9371702679952213475356) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043744303020015894674) (lf 130853897093134) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 999892582073188366) (lf 8389599349) (lf 8389599349)) (node (lf 3342701) (lf 1071984262045827104) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 7969759141945038684196) (lf 155653)) (node (lf 1053944578930204834) (lf 6862972507520915324956) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 48933972254741) (lf 135800021188634) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 103358119936014) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801187861) (lf 1135014319085289502) (lf 8707755008982864412714) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 6420241649148895789096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006220952) (lf 1153049059969204328) (lf 136354006220952) (lf 136354006220952)) (node (lf 114852675792886373586534460) (lf 1071938082556870676) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 981871590655615122) (lf 1116999922857476160) (lf 1044938474622844988) (lf 981871590655615122)) (node (lf 33539064504365) (lf 9150449846254446313516) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930430971941) (lf 90164517175304) (lf 59930430971941) (lf 59930430971941)) (node (lf 3219847) (lf 1062934181702795290) (lf 3219847) (lf 3219847))) (node (node (lf 55528894275619) (lf 6641602569237720039448) (lf 8781650087062056714310) (lf 55528894275619)) (node (lf 17114325151) (lf 9371972915721065496640) (lf 17114325151) (lf 17114325151)) (node (lf 9224444023324234498218) (lf 1044957166320730120) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3424565) (lf 1044925280483049504) (lf 3424565) (lf 3424565)))) (node (node (node (lf 873787397950718084) (lf 3539325) (lf 8560136017098110894116) (lf 873787397950718084)) (node (lf 12684992683) (lf 9298023790048298139676) (lf 12684992683) (lf 12684992683)) (node (lf 9003002018649834406036) (lf 1112516662316040228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 991351) (lf 1062952873400696846) (lf 991351) (lf 991351))) (node (node (lf 7822122132367603810436) (lf 878300894926897196) (lf 9445804915917683802154) (lf 7822122132367603810436)) (node (lf 1564839) (lf 6862999535715749363752) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 127550328258568) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 81368424251412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186389) (lf 1135023667417153620) (lf 8560280145480326545468) (lf 103914386186389)) (node (lf 95507501207548606221221916) (lf 1135002771931267118) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1099005867797004452) (lf 1044928579017981960) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293455) (lf 972862187813339162) (lf 3293455) (lf 3293455))) (node (node (lf 125906229502117) (lf 7896044216647034552344) (lf 8781713147352444665944) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 1144052852273938504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 201218077802542) (lf 972858889278226446) (lf 201218077802542) (lf 201218077802542)) (node (lf 3408193) (lf 120952453464096) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 963877532842246168) (lf 8560262117887677497380) (lf 13356032135)) (node (lf 130854635823274) (lf 9298185919634883772444) (lf 130854635823274) (lf 130854635823274)) (node (lf 9076770979996205891734) (lf 129754385449008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238745) (lf 1044953867785797646) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671546503) (lf 963877534318641198) (lf 130849266237488) (lf 10671546503)) (node (lf 8120639529) (lf 963862685005971496) (lf 8120639529) (lf 8120639529)) (node (lf 1576312652513853470) (lf 1071938082556772360) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304358887647) (lf 990873288056537108) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86440483642843358226989070) (lf 1144039662764933220) (lf 1044943972181000260) (lf 86440483642843358226989070)) (node (lf 139101174472877) (lf 9371810779537410097204) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870067985174806694) (lf 972880879511109640) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293467) (lf 990876586591420442) (lf 3293467) (lf 3293467))) (node (node (lf 11745419399) (lf 954846690329395224) (lf 8781713156148537688168) (lf 11745419399)) (node (lf 127008023044231) (lf 135802302988296) (lf 127008023044231) (lf 127008023044231)) (node (lf 17248919785) (lf 3221487630) (lf 17248919785) (lf 17248919785)) (node (lf 3490133) (lf 120952453627936) (lf 3490133) (lf 3490133)))) (node (node (node (lf 148437156880390) (lf 107212853477404) (lf 972870983906361386) (lf 148437156880390)) (node (lf 1466515) (lf 7822203200455068467230) (lf 1466515) (lf 1466515)) (node (lf 53332287332377) (lf 122057803939908) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114816747) (lf 1153052355081388046) (lf 17114816747) (lf 17114816747))) (node (node (lf 101165338640532) (lf 1144021519816441908) (lf 1062970465587003440) (lf 101165338640532)) (node (lf 105016045559979) (lf 6862972516317008347180) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555800609) (lf 90162369658888) (lf 53332555800609) (lf 53332555800609)) (node (lf 70926620958785) (lf 8560280123490093989908) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 53328528777241) (lf 702645111196188696) (lf 1062971565098647620) (lf 53328528777241)) (node (lf 8523358271) (lf 105559559307328) (lf 8523358271) (lf 8523358271)) (node (lf 15638257833) (lf 990900775847247880) (lf 15638257833) (lf 15638257833)) (node (lf 3408169) (lf 8781641055673546145818) (lf 3408169) (lf 3408169))) (node (node (lf 127555698237606) (lf 9150296715071022415900) (lf 127555698237606) (lf 127555698237606)) (node (lf 1925315) (lf 98417296834574) (lf 1925315) (lf 1925315)) (node (lf 2007251) (lf 990882084149297166) (lf 2007251) (lf 2007251)) (node (lf 3490145) (lf 1153040260453302304) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 90164517273636) (lf 286739)) (node (lf 33538393350187) (lf 7084360458003596869660) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632852) (lf 127555362160672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 120952453464078) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 878300894658461736) (lf 8781623050071129653290) (lf 83418980840614172431630340)) (node (lf 516135) (lf 774711499716657192) (lf 516135) (lf 516135)) (node (lf 16846135515) (lf 1153052358504087662) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180253) (lf 8117306064141126238228) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 117660831105096) (lf 8117459208518689669180) (lf 1286173)) (node (lf 68723570860077) (lf 7084387489496965791790) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 999889283538255880) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 7969732114849716273178) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 6862972505321892069400) (lf 8781713137456840015942) (lf 55528894341157)) (node (lf 35738222010417) (lf 1117009263874179144) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693613) (lf 1062977062656868360) (lf 7315693613) (lf 7315693613)) (node (lf 3359031) (lf 93461709930528) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 990882084149559332) (lf 4630585349)) (node (lf 130304812884133) (lf 1116978477548503068) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 1153019921904435236) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 118753161936910) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957885309060) (lf 954870334929666092) (lf 990895278289027120) (lf 7822230220957885309060)) (node (lf 2023591) (lf 7084387486198430908456) (lf 2023591) (lf 2023591)) (node (lf 139103053717661) (lf 693635708220506120) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 1062930883168043028) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730843) (lf 1035945575126450262) (lf 8560289152679581302844) (lf 121508719730843)) (node (lf 106115557187757) (lf 9150620984139798331438) (lf 106115557187757) (lf 106115557187757)) (node (lf 61029942616135) (lf 103358119936008) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227925) (lf 1062934181702926362) (lf 3227925) (lf 3227925))) (node (node (lf 8412490009117514285188) (lf 9150422813661565763608) (lf 8781650099156684619868) (lf 8412490009117514285188)) (node (lf 1630403) (lf 1117010363385905238) (lf 1630403) (lf 1630403)) (node (lf 17114718443) (lf 1153002877057400846) (lf 17114718443) (lf 17114718443)) (node (lf 3178821) (lf 130849266073632) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143286557491204) (lf 1116999920173121560) (lf 8560280132286187012132) (lf 9740205143286557491204)) (node (lf 35737416622121) (lf 9372080982320913285148) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 135802303053884) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 1062970465587003406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143619751945) (lf 1116999921649516590) (lf 999907975236206640) (lf 18143619751945)) (node (lf 12416622745) (lf 1116985074618269736) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612319) (lf 765696601867108360) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881518900173848766) (lf 1071938082557165588) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 104464276209814) (lf 1135043458626453624) (lf 990910671452045380) (lf 104464276209814)) (node (lf 139100905971869) (lf 8486367067296275890234) (lf 139100905971869) (lf 139100905971869)) (node (lf 57731273498665) (lf 1062952873400696840) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440927) (lf 1071941381092048922) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 9150548914451132366872) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 108863664209928) (lf 48933166964805) (lf 48933166964805)) (node (lf 140753462198504) (lf 118753161641998) (lf 140753462198504) (lf 140753462198504)) (node (lf 3473751) (lf 130849266237472) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1812111379) (lf 1135014318951071772) (lf 846770192997908522) (lf 1812111379)) (node (lf 93089501971846011145191444) (lf 7084387480700872769566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526963769417) (lf 130853897093188) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846119099) (lf 7969687075554907602964) (lf 16846119099) (lf 16846119099))) (node (node (lf 118759605084310) (lf 107214866743354) (lf 1062971565098647600) (lf 118759605084310)) (node (lf 105015911211163) (lf 8486285994806401679404) (lf 105015911211163) (lf 105015911211163)) (node (lf 106390194929471084095537184) (lf 4563664904) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249067261) (lf 8560289130689348747284) (lf 17249067261) (lf 17249067261))) (node (node (lf 10625756950164884652056) (lf 6862900447727854010392) (lf 1071984262045827140) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 1144019866924679232) (lf 4228243487) (lf 4228243487)) (node (lf 136904835899561) (lf 1071965570347876360) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 8781650062872800903194) (lf 3162411) (lf 3162411))) (node (node (lf 10994520702001000833058) (lf 6862945485923151052828) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 892997) (lf 12013043726) (lf 892997) (lf 892997)) (node (lf 2056419) (lf 1071946878649925646) (lf 2056419) (lf 2056419)) (node (lf 3457381) (lf 1071977664975962144) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1044925280483147812) (lf 1335429)) (node (lf 59927477723179) (lf 8486340029205837201436) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311307530389) (lf 135805658841120) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712114357) (lf 130849266073614) (lf 16712114357) (lf 16712114357))) (node (node (lf 99516339626131) (lf 954870334661230632) (lf 8560289142783976652842) (lf 99516339626131)) (node (lf 1515699) (lf 9371720700947792756776) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 90162369511432) (lf 14967070875) (lf 14967070875)) (node (lf 141304224719069) (lf 9445471637450629873684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025429) (lf 136352529055816) (lf 8781541995173441486908) (lf 33537051025429)) (node (lf 68723839311925) (lf 864786790799114286) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497681061) (lf 1153011673150554120) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227913) (lf 765696602269892634) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414894044227608580) (lf 783709904489005080) (lf 8560280160873489334360) (lf 88255274414894044227608580)) (node (lf 70922862469153) (lf 1144031961552699464) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104127639725) (lf 1153051255569743880) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359035) (lf 1044928579017981984) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 878287699444989976) (lf 1071946878650187812) (lf 1220741)) (node (lf 1433647) (lf 9371900838335818137628) (lf 1433647) (lf 1433647)) (node (lf 122610110882003) (lf 1062947929759514666) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 129749620391950) (lf 2039929) (lf 2039929))) (node (node (lf 2080563207) (lf 1116999921515298860) (lf 1071960072789655600) (lf 2080563207)) (node (lf 4362543157) (lf 8486340035802906968104) (lf 4362543157) (lf 4362543157)) (node (lf 1135028616763703452) (lf 81367081844744) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70927023726687) (lf 7969840197942238478356) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14832607389) (lf 125357412614240) (lf 8707908141265799938108) (lf 14832607389)) (node (lf 103916399665309) (lf 8486340042399976734772) (lf 103916399665309) (lf 103916399665309)) (node (lf 131407277777095) (lf 120952453464072) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408153) (lf 7969840201240773361690) (lf 3408153) (lf 3408153))) (node (node (lf 3154452519) (lf 864774697781821464) (lf 8781713149551467921500) (lf 3154452519)) (node (lf 6778593349) (lf 9150621013826612281444) (lf 6778593349) (lf 6778593349)) (node (lf 17114718383) (lf 84665616777230) (lf 17114718383) (lf 17114718383)) (node (lf 3162439) (lf 990895278289027104) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152083657170948) (lf 878296495806578716) (lf 8560289139485441769508) (lf 9740205152083657170948)) (node (lf 1369129474381430828) (lf 756691603649003550) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53332287348809) (lf 1112516663926652988) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 1062971565098647566) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 878307492533633076) (lf 1153030364848504880) (lf 84626873552489231146975240)) (node (lf 16711688377) (lf 1134999473396383784) (lf 16711688377) (lf 16711688377)) (node (lf 139652943790238) (lf 891797393312530440) (lf 139652943790238) (lf 139652943790238)) (node (lf 70927023841377) (lf 8781541973183208931348) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122058542669974) (lf 6346382606463792283672) (lf 1071975465952673860) (lf 122058542669974)) (node (lf 9298023808194401697948) (lf 963872581281824826) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500738633) (lf 118753161936904) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277089) (lf 8781541976481743814682) (lf 3277089) (lf 3277089))) (node (node (lf 57727649128457) (lf 6420178592157042720796) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 120958292295688) (lf 48933166964745) (lf 48933166964745)) (node (lf 1007715) (lf 129749620097038) (lf 1007715) (lf 1007715)) (node (lf 3195229) (lf 1044943972181000224) (lf 3195229) (lf 3195229)))) (node (node (node (lf 14161207443) (lf 878304192522305566) (lf 972870983906525226) (lf 14161207443)) (node (lf 103916265447589) (lf 9297996769550045495326) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048137830297449857048) (lf 1062968271328608344) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70926889492573) (lf 738671705165398036) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404224882845128286226) (lf 1135014320964337722) (lf 1071984262045827120) (lf 10404224882845128286226)) (node (lf 9224227824150620029082) (lf 810742497369554988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 122052099178504) (lf 15504023779) (lf 15504023779)) (node (lf 17249067201) (lf 8781695095570539806740) (lf 17249067201) (lf 17249067201))) (node (node (lf 1335331) (lf 6346436649659320827928) (lf 1153052355081388100) (lf 1335331)) (node (lf 12953575599) (lf 9371900858127027437632) (lf 12953575599) (lf 12953575599)) (node (lf 15906726115) (lf 1044953867785797640) (lf 15906726115) (lf 15906726115)) (node (lf 3326251) (lf 9445795899922336022554) (lf 3326251) (lf 3326251))) (node (node (lf 1342104577880973346) (lf 8412471988117571960860) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 14698586323) (lf 135805256138766) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 93463052107790) (lf 1859763) (lf 1859763)) (node (lf 3539303) (lf 1071978764487606304) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 846766894463025188) (lf 1597575)) (node (lf 59927477723173) (lf 7822284264148849655836) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704738771093) (lf 98417297096740) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 972880879511109646) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516071190661) (lf 1116999921246863400) (lf 8781695107665167712298) (lf 99516071190661)) (node (lf 2023609) (lf 783718700582027304) (lf 2023609) (lf 2023609)) (node (lf 1810525) (lf 4563517448) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 8117333085738890510356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129505521685) (lf 116561319559252) (lf 8707836083671761879100) (lf 51129505521685)) (node (lf 33538661785629) (lf 1035923578652524590) (lf 33538661785629) (lf 33538661785629)) (node (lf 134706081079461) (lf 891806189405683720) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162383) (lf 8707628899397204787226) (lf 3162383) (lf 3162383))) (node (node (lf 99517413531813) (lf 7822230218754297856024) (lf 8707863120662688940120) (lf 99517413531813)) (node (lf 96718788228421268019740704) (lf 1117018059967332424) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135037413930598572) (lf 765693303332175886) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3195197) (lf 103358119936032) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1006706695) (lf 878304192119652376) (lf 8707755005684329529380) (lf 1006706695)) (node (lf 61026049810447) (lf 1116978477548699676) (lf 61026049810447) (lf 61026049810447)) (node (lf 122610110881943) (lf 12013043760) (lf 122610110881943) (lf 122610110881943)) (node (lf 113643749955258445950812216) (lf 1044943972181000206) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893319) (lf 878304193596047406) (lf 120952453627952) (lf 10268893319)) (node (lf 4362543145) (lf 864783493874843688) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 990873288056143880) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634616894) (lf 8707709960891962720276) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52229017165851) (lf 139651063988320) (lf 9445804925813288452156) (lf 52229017165851)) (node (lf 106115557138605) (lf 864790090944610356) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870068535266394310) (lf 130849266073608) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162395) (lf 8781496940485470027802) (lf 3162395) (lf 3162395))) (node (node (lf 11745435815) (lf 83569326751768) (lf 9445777922907221852254) (lf 11745435815)) (node (lf 56630687899719) (lf 98417296834568) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248936173) (lf 1062934181702746126) (lf 17248936173) (lf 17248936173)) (node (lf 3342663) (lf 1071960072789655584) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11544002692) (lf 878307490923020316) (lf 8781713118765142343716) (lf 11544002692)) (node (lf 483379) (lf 7084324430306089467934) (lf 483379) (lf 483379)) (node (lf 48934106505241) (lf 1112519962461585468) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114833147) (lf 1071984262045827086) (lf 17114833147) (lf 17114833147))) (node (node (lf 84628054252200188107210760) (lf 1026927929504596020) (lf 1062968266563715120) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 9298185926231953539112) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 1044919782924828680) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023611969) (lf 8707836061681529323540) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 35736342749209) (lf 7084252369413516525592) (lf 1062970465587003460) (lf 35736342749209)) (node (lf 1564735) (lf 1116994970223116346) (lf 1564735) (lf 1564735)) (node (lf 13282128667113555558440) (lf 129749620391944) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227941) (lf 8707836064980064206874) (lf 3227941) (lf 3227941))) (node (node (lf 128105521160357) (lf 7822131141761518780444) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 135805524606984) (lf 57729259970569) (lf 57729259970569)) (node (lf 111830139851395718072385586) (lf 90163174998030) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3318163) (lf 999917870841004064) (lf 3318163) (lf 3318163)))) (node (node (node (lf 29138736029715) (lf 963877533244899358) (lf 1062942977796112426) (lf 29138736029715)) (node (lf 134702322458773) (lf 9298023791147809767454) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762026649) (lf 1112518865231642718) (lf 136903762026649) (lf 136903762026649)) (node (lf 114852675792889672658419804) (lf 990873288056242196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1270046982769172498) (lf 963877535526600768) (lf 891816085010546748) (lf 1270046982769172498)) (node (lf 35738222026805) (lf 864785691287486508) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 140746078552072) (lf 15504007331) (lf 15504007331)) (node (lf 17249018049) (lf 84665616826394) (lf 17249018049) (lf 17249018049))) (node (node (lf 11476983971) (lf 756688305114120216) (lf 8560280150977884684358) (lf 11476983971)) (node (lf 12819325087) (lf 1035933474257371200) (lf 12819325087) (lf 12819325087)) (node (lf 16846282987) (lf 1044956066809085960) (lf 16846282987) (lf 16846282987)) (node (lf 3260721) (lf 891802890870751264) (lf 3260721) (lf 3260721))) (node (node (lf 129205167038635) (lf 6641602571436743295004) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 135805658841102) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 1044928579017981966) (lf 8121131109) (lf 8121131109)) (node (lf 3162479) (lf 1071986461069115424) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 8560054952304818077732) (lf 286725)) (node (lf 1053944579064422562) (lf 7084333436405832597532) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995510293) (lf 98417296834592) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 4563795982) (lf 8389566517) (lf 8389566517))) (node (node (lf 83417800140907063963435012) (lf 1144021518340046878) (lf 8781541985277836836906) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 6641602578033813061672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354006204568) (lf 1071986465699643500) (lf 136354006204568) (lf 136354006204568)) (node (lf 141304224768237) (lf 738671705970737172) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 981886983952629915) (lf 1135014321366990912) (lf 1062952873400762428) (lf 981886983952629915)) (node (lf 33539064504349) (lf 9298023798844391161900) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731139018789) (lf 891802890870751240) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227907) (lf 1071941381091754010) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 7084324427007554584600) (lf 8707908146763358076998) (lf 29140078370853)) (node (lf 1581121) (lf 9372062987713613070400) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 1062971565098647560) (lf 1941613) (lf 1941613)) (node (lf 3473717) (lf 1062939679260966944) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3359103) (lf 8781496945983028166692) (lf 1089541)) (node (lf 130304812884139) (lf 85768350007324) (lf 130304812884139) (lf 130304812884139)) (node (lf 1098997070630109332) (lf 1062947929356861476) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1040503) (lf 1071960072789655566) (lf 1040503) (lf 1040503))) (node (node (lf 7822230220957885309074) (lf 878304193461829676) (lf 103358656905264) (lf 7822230220957885309074)) (node (lf 1564823) (lf 7084360464600666636328) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 129749619949576) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 972858889278455828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572230805) (lf 1144030866671910996) (lf 8707854098070271393852) (lf 121506572230805)) (node (lf 95509714830349899919622172) (lf 1144009971320225838) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099008066820260004) (lf 1062942977795899400) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326223) (lf 990876586591256602) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436549) (lf 837753100017549336) (lf 9445795934007196483672) (lf 125906229436549)) (node (lf 140750441922748) (lf 963886874932985940) (lf 140750441922748) (lf 140750441922748)) (node (lf 201219084509230) (lf 990873288056143886) (lf 201219084509230) (lf 201219084509230)) (node (lf 3440961) (lf 122052099309600) (lf 3440961) (lf 3440961)))) (node (node (node (lf 108862792450183) (lf 107212585041944) (lf 8707836070477622345764) (lf 108862792450183)) (node (lf 130854635823270) (lf 9371972895929856196636) (lf 130854635823270) (lf 130854635823270)) (node (lf 9076798002144061472918) (lf 130853897093168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641107641) (lf 1062968266563715086) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429708439) (lf 107214061436974) (lf 140746078847024) (lf 14429708439)) (node (lf 8120639513) (lf 92365419773992) (lf 8120639513) (lf 8120639513)) (node (lf 1576329145255452702) (lf 1153002877057400840) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9445881521099734106334) (lf 999880487445495828) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86441664369572614550798358) (lf 1117019164512288870) (lf 1062958370958917700) (lf 86441664369572614550798358)) (node (lf 139101174472861) (lf 1144013269854912564) (lf 139101174472861) (lf 139101174472861)) (node (lf 1908841) (lf 990895278289027080) (lf 1908841) (lf 1908841)) (node (lf 3326235) (lf 999883785980379162) (lf 3326235) (lf 3326235))) (node (node (lf 15503581351) (lf 9150539907251877609496) (lf 9445795942803289505896) (lf 15503581351)) (node (lf 126458200121538) (lf 12013043720) (lf 126458200121538) (lf 126458200121538)) (node (lf 1941737) (lf 103358119804942) (lf 1941737) (lf 1941737)) (node (lf 3359063) (lf 122052099473440) (lf 3359063) (lf 3359063)))) (node (node (node (lf 148437157003279) (lf 1026927927893983260) (lf 990885382684278826) (lf 148437157003279)) (node (lf 1482805) (lf 783713203023888414) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 135804584968260) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114816731) (lf 6051225691885624573972) (lf 17114816731) (lf 17114816731))) (node (node (lf 118757524684948) (lf 878307492936286266) (lf 1071977664975962160) (lf 118757524684948)) (node (lf 103916399583387) (lf 7084333445201925619756) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313249) (lf 93461307195400) (lf 70925010313249) (lf 70925010313249)) (node (lf 14167680482238421270592) (lf 8707854076080038838292) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 53330676293661) (lf 9150287705672744402968) (lf 1071978764487606340) (lf 53330676293661)) (node (lf 4228341807) (lf 1035933474257174592) (lf 4228341807) (lf 4228341807)) (node (lf 136904835915945) (lf 999907975236206600) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424553) (lf 9445723842328297963546) (lf 3424553) (lf 3424553))) (node (node (lf 127555698237604) (lf 9297870667660967264284) (lf 127555698237604) (lf 127555698237604)) (node (lf 1925339) (lf 98417699536910) (lf 1925339) (lf 1925339)) (node (lf 2007219) (lf 999889283538255886) (lf 2007219) (lf 2007219)) (node (lf 3514795) (lf 999920069864292384) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1161947396767268868) (lf 3424633) (lf 972867685371478052) (lf 1161947396767268868)) (node (lf 59926672416811) (lf 810733701276532764) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726246480931749908) (lf 129754385448992) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980582645) (lf 122052099309582) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980840616371454885892) (lf 878304193193394216) (lf 8560280135584721895466) (lf 83418980840616371454885892)) (node (lf 516119) (lf 774711501327269928) (lf 516119) (lf 516119)) (node (lf 14832853147) (lf 81365202747400) (lf 14832853147) (lf 14832853147)) (node (lf 139105067180221) (lf 8560027921910960783380) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18143888236565) (lf 13087014984) (lf 8191246184813662093372) (lf 18143888236565)) (node (lf 68723570860061) (lf 837765194645454894) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598382910851810972958756) (lf 1044925280483049480) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3383707) (lf 8560027925209495666714) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 7084333434206809341976) (lf 9445795924111591833670) (lf 88253503491431971867082756)) (node (lf 35738221944865) (lf 1144030862041055304) (lf 35738221944865) (lf 35738221944865)) (node (lf 1639378441399468076) (lf 1071984262045827080) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3424567) (lf 93463052107808) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 999889283538518052) (lf 2483200005)) (node (lf 15906218149) (lf 1144000075715379228) (lf 15906218149) (lf 15906218149)) (node (lf 52232775721031) (lf 98417699586090) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089207) (lf 120952453627918) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 107213927219244) (lf 999902477677985840) (lf 1237015)) (node (lf 2023575) (lf 7896044225443127574568) (lf 2023575) (lf 2023575)) (node (lf 138553297944788) (lf 81366008102920) (lf 138553297944788) (lf 138553297944788)) (node (lf 9445872510601273245884) (lf 1071938082557001748) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12684861589) (lf 1117010368419266646) (lf 8707863105269526151228) (lf 12684861589)) (node (lf 106115557187741) (lf 7084387492795500675124) (lf 106115557187741) (lf 106115557187741)) (node (lf 108203214782563847118798886) (lf 4563795976) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 1071941381091885082) (lf 3277077) (lf 3277077))) (node (node (lf 8412526037914533249156) (lf 9297996766251510611992) (lf 8707908158857985982556) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1135043453861691488) (lf 1728707) (lf 1728707)) (node (lf 16040943791) (lf 84664543035406) (lf 16040943791) (lf 16040943791)) (node (lf 3195205) (lf 140746078683168) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205152082650513412) (lf 1135014318682636312) (lf 8707854084876131860516) (lf 9740205152082650513412)) (node (lf 35737416605737) (lf 6641584558137745408030) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 999902483382517820) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445854497302812229816) (lf 1071977664975962126) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48930482233365) (lf 1135014320159031342) (lf 1044943972181000240) (lf 48930482233365)) (node (lf 16711622837) (lf 1144006672785145896) (lf 16711622837) (lf 16711622837)) (node (lf 140202699579551) (lf 84665616777224) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 1153002877057794068) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122056462254230) (lf 1144050657881211000) (lf 999917870841004100) (lf 122056462254230)) (node (lf 139100905906333) (lf 9150449853951027707962) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500755017) (lf 1071960072789655560) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178785) (lf 1153006175592677402) (lf 3178785) (lf 3178785))) (node (node (lf 26940786647049) (lf 1116976278525444120) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259987013) (lf 135802974158856) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007733) (lf 120952453333006) (lf 1007733) (lf 1007733)) (node (lf 3490135) (lf 140746078847008) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10403094675) (lf 1144021518205829148) (lf 7969840210036866383914) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 837756398552432670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287234073) (lf 140749501890628) (lf 53332287234073) (lf 53332287234073)) (node (lf 9372081034554964132026) (lf 8191048004439824875540) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 118759605084308) (lf 1026927929907249210) (lf 1071978764487606320) (lf 118759605084308)) (node (lf 138001260044443) (lf 9150368781461153497132) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450662432) (lf 108856349032456) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 141304359002305) (lf 8707863083279293595668) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 10625756967207516225564) (lf 7822131139562495524888) (lf 1153049056546455620) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 954868680561950784) (lf 8523341871) (lf 8523341871)) (node (lf 16712016041) (lf 1153030364848504840) (lf 16712016041) (lf 16712016041)) (node (lf 3195179) (lf 8707908122574102265882) (lf 3195179) (lf 3195179))) (node (node (lf 1342097980676988962) (lf 7084306414808068325404) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 893021) (lf 16576446478) (lf 893021) (lf 893021)) (node (lf 2056403) (lf 1153011673150554126) (lf 2056403) (lf 2056403)) (node (lf 3539301) (lf 1153042459476590624) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1062939679261065252) (lf 1597573)) (node (lf 33538393350181) (lf 9150422815860589019164) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330785941) (lf 806237802793877540) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549861) (lf 140746078683150) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136283283) (lf 107213658783784) (lf 8707863095373921501226) (lf 117110136283283)) (node (lf 1564857) (lf 6862972514117985091624) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 93461307047944) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719037) (lf 765693303735009300) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237069845) (lf 138551552344136) (lf 8117540273311982485564) (lf 51129237069845)) (node (lf 35738221912093) (lf 864786792409727022) (lf 35738221912093) (lf 35738221912093)) (node (lf 134706081112293) (lf 93461709930504) (lf 134706081112293) (lf 134706081112293)) (node (lf 3260681) (lf 765696603612069914) (lf 3260681) (lf 3260681))) (node (node (lf 95119098552483) (lf 9150368770466037219352) (lf 8707854113463434182744) (lf 95119098552483)) (node (lf 96718788228421268288241712) (lf 136347495694408) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16980484325) (lf 1153052355081388040) (lf 16980484325) (lf 16980484325)) (node (lf 3391803) (lf 1062942977795899424) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1351813) (lf 878294296514854936) (lf 1153011673150816292) (lf 1351813)) (node (lf 26941189349391) (lf 963856088607408156) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441748167) (lf 1071955129014272042) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621024345) (lf 130849266237454) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5838725143) (lf 1135014320024813612) (lf 1153024867290284080) (lf 5838725143)) (node (lf 3825639465) (lf 9297996775047603634216) (lf 3825639465) (lf 3825639465)) (node (lf 138553297895580) (lf 846758097832804360) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023595583) (lf 8117414150532183326740) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 990895282651873428) (lf 126456924258400) (lf 9445777904215524180028) (lf 990895282651873428)) (node (lf 103916399599773) (lf 9150422829054728552500) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407143526599) (lf 122052099309576) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473689) (lf 8191201130125690634266) (lf 3473689) (lf 3473689))) (node (node (lf 6912548903) (lf 9150449835259330035736) (lf 9445795936206219739228) (lf 6912548903)) (node (lf 55531042054213) (lf 12012601352) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203773452463) (lf 84666958954510) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211591) (lf 999902477677985824) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1286277) (lf 878297595318222876) (lf 8707863092075386617892) (lf 1286277)) (node (lf 1369129474381430824) (lf 756691605259616286) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 66526963769431) (lf 1062952878165819452) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523849851) (lf 1071978764487606286) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054144109948558278664) (lf 107214463893556) (lf 990910671452045360) (lf 84628054144109948558278664)) (node (lf 12416524441) (lf 1144006672785342504) (lf 12416524441) (lf 12416524441)) (node (lf 139652943757470) (lf 972862187813158920) (lf 139652943757470) (lf 139652943757470)) (node (lf 70927023841345) (lf 9445624759837960749076) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 18144022470681) (lf 6420169582758764707864) (lf 1153040260453302340) (lf 18144022470681)) (node (lf 9298023808194401632412) (lf 8486466146488078221370) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500738601) (lf 120952453627912) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326241) (lf 8117540254620284813338) (lf 3326241) (lf 3326241))) (node (node (lf 89464347826477860678582308) (lf 6862900449926877265948) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259986953) (lf 127555362160648) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007699) (lf 130849265942542) (lf 1007699) (lf 1007699)) (node (lf 3162463) (lf 1062958370958917664) (lf 3162463) (lf 3162463)))) (node (node (node (lf 14161240211) (lf 878307491057238046) (lf 990885382684442666) (lf 14161240211)) (node (lf 103915996881045) (lf 864777994706092062) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043093) (lf 1112518864828989528) (lf 136903762043093) (lf 136903762043093)) (node (lf 70926889492541) (lf 81367081943060) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1270031589472165906) (lf 1144021520219095098) (lf 1153049056546455600) (lf 1270031589472165906)) (node (lf 9224218816401005428890) (lf 9297969755648862617644) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772459235) (lf 127550328406024) (lf 15772459235) (lf 15772459235)) (node (lf 17249050873) (lf 8781713109969049321492) (lf 17249050873) (lf 17249050873))) (node (node (lf 2885984291) (lf 6420223625954293252120) (lf 8117540278809540624454) (lf 2885984291)) (node (lf 12953575583) (lf 963875879816708160) (lf 12953575583) (lf 12953575583)) (node (lf 16846266603) (lf 1062968266563715080) (lf 16846266603) (lf 16846266603)) (node (lf 3178801) (lf 9445804907121590779930) (lf 3178801) (lf 3178801))) (node (node (lf 96218878664867) (lf 8486258964412544385052) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698602707) (lf 129754385448974) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 972870983906312206) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3309929) (lf 1153043558988234784) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 7305757420083579682852) (lf 1335443)) (node (lf 103915460059301) (lf 864776896805077020) (lf 103915460059301) (lf 103915460059301)) (node (lf 134705007206549) (lf 135800692441124) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547829) (lf 990895278289027086) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 1135014319756378152) (lf 9445777894319919530026) (lf 117110136316053)) (node (lf 1564851) (lf 8412499016312405999656) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 118753161494536) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527037) (lf 8707628896098669903892) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384602653) (lf 1026937276360065108) (lf 8781623059966734303292) (lf 51131384602653)) (node (lf 68723570810925) (lf 1116988373153153070) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008067021611234) (lf 972870983906312200) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211535) (lf 8781415875692177211418) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552453) (lf 8412526029114077249560) (lf 8781650096957661364312) (lf 95119098552453)) (node (lf 96718788228420168508112928) (lf 1144039658134208584) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1957999) (lf 81367081844750) (lf 1957999) (lf 1957999)) (node (lf 3326269) (lf 4563796000) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 8781541981979301953572) (lf 4764803079)) (node (lf 104465350082726) (lf 1134992876326617116) (lf 104465350082726) (lf 104465350082726)) (node (lf 122609976631495) (lf 108863664209968) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643491687329514818043960) (lf 1062958370958917646) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429659287) (lf 878307492130979886) (lf 122052099473456) (lf 14429659287)) (node (lf 4362543129) (lf 8412580081105698816040) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 999880487445102600) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985967) (lf 8781496937186935144468) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52229017165839) (lf 1035953271707844708) (lf 972886377069330500) (lf 52229017165839)) (node (lf 106115557138589) (lf 8412580087702768582708) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076870068535266394278) (lf 140746078683144) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195163) (lf 9445579727140221845530) (lf 3195163) (lf 3195163))) (node (node (lf 11342766215) (lf 1116976278525247512) (lf 8781713150650979549278) (lf 11342766215)) (node (lf 1468220762355195910) (lf 135800692178952) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1958125) (lf 1071941381091704846) (lf 1958125) (lf 1958125)) (node (lf 3457353) (lf 1153024867290284064) (lf 3457353) (lf 3457353)))) (node (node (node (lf 25840603750407) (lf 107212853280796) (lf 9445795905419894161444) (lf 25840603750407)) (node (lf 1482931) (lf 774706003769131038) (lf 1482931) (lf 1482931)) (node (lf 66526426882073) (lf 108863664209988) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 1153049056546455566) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107194376) (lf 1035935128759353396) (lf 1071975465952673840) (lf 84628054252200188107194376)) (node (lf 33539064422427) (lf 9371972902526925963304) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010329689) (lf 1062934181702746120) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889590881) (lf 8781623037976501747732) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 53328528793625) (lf 702645109585575960) (lf 1071977664975962180) (lf 53328528793625)) (node (lf 4362592315) (lf 9150620990736868098106) (lf 4362592315) (lf 4362592315)) (node (lf 13282196222757233557544) (lf 130849266237448) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3260709) (lf 8781623041275036631066) (lf 3260709) (lf 3260709))) (node (node (lf 101166412513444) (lf 7895918118056491204636) (lf 101166412513444) (lf 101166412513444)) (node (lf 57730333745161) (lf 130853897093128) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023669) (lf 846766893925957646) (lf 2023669) (lf 2023669)) (node (lf 3342687) (lf 1044953867785797664) (lf 3342687) (lf 3342687)))) (node (node (node (lf 29139004497941) (lf 107212987695134) (lf 1071950177185071146) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 86867861635102) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136354006221012) (lf 1112519964743286878) (lf 136354006221012) (lf 136354006221012)) (node (lf 114852675792889672658419772) (lf 999880487445200916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421711769747) (lf 107215269396544) (lf 972880879511175228) (lf 87421711769747)) (node (lf 35738222026797) (lf 7822284272944942678060) (lf 35738222026797) (lf 35738222026797)) (node (lf 8634112179769926238370) (lf 765702099425329160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564759124410560) (lf 84666959003674) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15235113123) (lf 7822176175558769311768) (lf 8707854103567829532742) (lf 15235113123)) (node (lf 17114325179) (lf 1116998268757999680) (lf 17114325179) (lf 17114325179)) (node (lf 16040943787) (lf 1062970465587003400) (lf 16040943787) (lf 16040943787)) (node (lf 3309873) (lf 972867685371379744) (lf 3309873) (lf 3309873))) (node (node (lf 837765199746654370) (lf 6862963500321660567580) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 51132995624981) (lf 135799618535444) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121131093) (lf 1062942977795899406) (lf 8121131093) (lf 8121131093)) (node (lf 3285391) (lf 1153051255569743904) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 8781415881189735350308) (lf 155655)) (node (lf 1417261) (lf 783712103512260636) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 16576446496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 108856349163534) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980732527781374738436) (lf 878296496611885096) (lf 8560262121186212380714) (lf 83418980732527781374738436)) (node (lf 516153) (lf 6862963506918730334248) (lf 516153) (lf 516153)) (node (lf 14967087323) (lf 1112519965682810988) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768221) (lf 738671707312914452) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 981886983818403986) (lf 1144021520621748288) (lf 1071960072789721148) (lf 981886983818403986)) (node (lf 68723570860085) (lf 1144008871808401452) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162274341) (lf 972867685371379720) (lf 59930162274341) (lf 59930162274341)) (node (lf 3318163) (lf 738675004505620506) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 774702703623634968) (lf 8781695123058330501190) (lf 55528357437477)) (node (lf 35738356260913) (lf 963886874261880904) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389501029) (lf 1071978764487606280) (lf 8389501029) (lf 8389501029)) (node (lf 3506485) (lf 1071946878649925664) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 891802890871013412) (lf 1409359877)) (node (lf 15906218155) (lf 1026906483658915868) (lf 15906218155) (lf 15906218155)) (node (lf 1098999269653364884) (lf 1112518861339328548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 974951) (lf 1153024867290284046) (lf 974951) (lf 974951))) (node (node (lf 7822230218758660702340) (lf 878307491996762156) (lf 891816085010481200) (lf 7822230218758660702340)) (node (lf 2023615) (lf 810740296735686696) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441811996) (lf 130849265795080) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345000124) (lf 990873288056373268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684861595) (lf 117660831187030) (lf 8781641074365243818044) (lf 12684861595)) (node (lf 95509714830349899516968988) (lf 8486529190285791756334) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1099008067021611172) (lf 1071950177184858120) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178773) (lf 999883785980215322) (lf 3178773) (lf 3178773))) (node (node (lf 6641602578041397330052) (lf 8412553050711841521688) (lf 8560289170271767347292) (lf 6641602578041397330052)) (node (lf 140750441922744) (lf 9150548947436481200212) (lf 140750441922744) (lf 140750441922744)) (node (lf 1648386740300070958) (lf 1062930883167813646) (lf 1648386740300070958) (lf 1648386740300070958)) (node (lf 3522881) (lf 127550328537120) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926082057) (lf 1026927927625547800) (lf 8781623046772594769956) (lf 40134926082057)) (node (lf 26941189365801) (lf 9150620974244193681436) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 140749501890608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185305) (lf 999920069864292366) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642887) (lf 1026927929101942830) (lf 972886377069330480) (lf 14429642887)) (node (lf 12953526453) (lf 1026913080728682536) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932668993566) (lf 84664543035400) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 9445881521099734106302) (lf 1044916484390289428) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86441664369572614550798350) (lf 1135033563021803622) (lf 1071965570347876420) (lf 86441664369572614550798350)) (node (lf 103915996946589) (lf 864793387868880954) (lf 103915996946589) (lf 103915996946589)) (node (lf 66527500755045) (lf 999902477677985800) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440925) (lf 1044919782925172762) (lf 3440925) (lf 3440925))) (node (node (lf 15503515783) (lf 9371900836136794882072) (lf 9445804952201567518828) (lf 15503515783)) (node (lf 117661100425350) (lf 16576446472) (lf 117661100425350) (lf 117661100425350)) (node (lf 2105581) (lf 4563664910) (lf 2105581) (lf 2105581)) (node (lf 3408215) (lf 127550328700960) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1215997190170861574) (lf 1035935127148740636) (lf 1044928579018031146) (lf 1215997190170861574)) (node (lf 33538930286613) (lf 6862999530218191224862) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972287513) (lf 127555362160708) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114816699) (lf 693635709696950292) (lf 17114816699) (lf 17114816699))) (node (node (lf 972878684850667668) (lf 107214866546746) (lf 1153042459476590640) (lf 972878684850667668)) (node (lf 138001394393259) (lf 783720897994670124) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010280481) (lf 3221487624) (lf 70925010280481) (lf 70925010280481)) (node (lf 14167680482238152835136) (lf 8781641052375011262484) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 53330676293657) (lf 6198817661073102192664) (lf 1153043558988234820) (lf 53330676293657)) (node (lf 4228341791) (lf 1116998268757803072) (lf 4228341791) (lf 4228341791)) (node (lf 16712016101) (lf 1044943972181000200) (lf 16712016101) (lf 16712016101)) (node (lf 3457321) (lf 8560289133987883630618) (lf 3457321) (lf 3457321))) (node (node (lf 1400875) (lf 9371657643955939688476) (lf 1400875) (lf 1400875)) (node (lf 15705260226) (lf 12012879886) (lf 15705260226) (lf 15705260226)) (node (lf 2056439) (lf 1044925280483049486) (lf 2056439) (lf 2056439)) (node (lf 3375461) (lf 1044956066809085984) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 990882084149395492) (lf 1106053)) (node (lf 33538124898341) (lf 7084387479601361141788) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974726248130400518164) (lf 135805524607008) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712114405) (lf 127550328537102) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980840616371656237060) (lf 878307491728326696) (lf 8707854088174666743850) (lf 83418980840616371656237060)) (node (lf 319511) (lf 8412490009113151242280) (lf 319511) (lf 319511)) (node (lf 14967070931) (lf 84664140283912) (lf 14967070931) (lf 14967070931)) (node (lf 139105067049149) (lf 8707601874500905631764) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 33537319477275) (lf 125357412614216) (lf 8560181066288524214332) (lf 33537319477275)) (node (lf 35738221977645) (lf 8486340039101441851438) (lf 35738221977645) (lf 35738221977645)) (node (lf 107598678058756990325784612) (lf 1062939679260966920) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178761) (lf 8707601877799440515098) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044227608610) (lf 783709902878392344) (lf 9445804931310846591046) (lf 88255274414894044227608610)) (node (lf 70922862567473) (lf 117654187327560) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726117) (lf 1153049056546455560) (lf 15906726117) (lf 15906726117)) (node (lf 3473719) (lf 891806189405683744) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 1044925280483311652) (lf 4630683653)) (node (lf 15906349229) (lf 954848889352650780) (lf 15906349229) (lf 15906349229)) (node (lf 103367511432038939215151126) (lf 846775147645337642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023655) (lf 122052099473422) (lf 2023655) (lf 2023655))) (node (node (lf 2080579607) (lf 1026927928967725100) (lf 1044938474622779440) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 837761896110571560) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 121510666338460) (lf 738671705165299720) (lf 121510666338460) (lf 121510666338460)) (node (lf 2089087) (lf 1153002877057630228) (lf 2089087) (lf 2089087))) (node (node (lf 14832345237) (lf 1135024766928781398) (lf 8781650081564498575420) (lf 14832345237)) (node (lf 139101174472891) (lf 7896044232040197341236) (lf 139101174472891) (lf 139101174472891)) (node (lf 108203214755541699262988326) (lf 108856349163528) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293461) (lf 1153006175592513562) (lf 3293461) (lf 3293461))) (node (node (lf 8412526040113556504708) (lf 864774696171208728) (lf 8781695135152958406748) (lf 8412526040113556504708)) (node (lf 1859779) (lf 1144050653250650208) (lf 1859779) (lf 1859779)) (node (lf 17114718439) (lf 738675003700232206) (lf 17114718439) (lf 17114718439)) (node (lf 3260741) (lf 103358656905248) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605869319544422404) (lf 1144021517937393688) (lf 8781641061171104284708) (lf 79791760605869319544422404)) (node (lf 11215908654132681343016) (lf 6862945487022662680606) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526426882133) (lf 1112511166368432188) (lf 66526426882133) (lf 66526426882133)) (node (lf 9187586568371679461560) (lf 1153042459476590606) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 48929945329673) (lf 1144021519413788718) (lf 1062958370958917680) (lf 48929945329673)) (node (lf 12953526441) (lf 8412670153098246389800) (lf 12953526441) (lf 12953526441)) (node (lf 139652943790294) (lf 846761396367736840) (lf 139652943790294) (lf 139652943790294)) (node (lf 2105473) (lf 8117459186528457113620) (lf 2105473) (lf 2105473))) (node (node (lf 999903581552459926) (lf 1144052856904466556) (lf 1044953867785797700) (lf 999903581552459926)) (node (lf 7084401006900703232156) (lf 9298023806540972556346) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66527500754985) (lf 1153024867290284040) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211553) (lf 8560181047596826542106) (lf 3211553) (lf 3211553))) (node (node (lf 57727649128485) (lf 6198817663272125448220) (lf 57727649128485) (lf 57727649128485)) (node (lf 40136939708425) (lf 118759269007368) (lf 40136939708425) (lf 40136939708425)) (node (lf 958563) (lf 122052099178510) (lf 958563) (lf 958563)) (node (lf 3539287) (lf 990900775847247904) (lf 3539287) (lf 3539287)))) (node (node (node (lf 14161191059) (lf 878297595452440606) (lf 8707709972986590625834) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 8486340030305348829214) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769369) (lf 1112516664597741638) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 8707556838504631844884) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1035935129162006586) (lf 1153043558988234800) (lf 1269787)) (node (lf 7010609527555859234970) (lf 6862999537914772619308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976316444704) (lf 118753161641992) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 17249067257) (lf 8781650059574266019860) (lf 17249067257) (lf 17249067257))) (node (node (lf 10625756967207516225560) (lf 711652310450946072) (lf 1071986461069115460) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 9150539929242110165056) (lf 8523341855) (lf 8523341855)) (node (lf 1117020816129425576) (lf 990910671452045320) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244331) (lf 8781695098869074690074) (lf 3244331) (lf 3244331))) (node (node (lf 1342104577880981547) (lf 756690504137375772) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5839167571) (lf 135804450734094) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 93461709930510) (lf 2056371) (lf 2056371)) (node (lf 3359079) (lf 1044957166320730144) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1071946878650023972) (lf 1204359)) (node (lf 59926672416805) (lf 9297996768450533867548) (lf 59926672416805) (lf 59926672416805)) (node (lf 134705007239381) (lf 98417296932900) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980549845) (lf 103358656905230) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339658901) (lf 1026927928699289640) (lf 8781650071668893925418) (lf 99516339658901)) (node (lf 1515687) (lf 7084333443002902364200) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 3221340168) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653533) (lf 765693305077186580) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569883) (lf 139651063988296) (lf 8191327249606954909756) (lf 51131384569883)) (node (lf 68723839311917) (lf 95663954657326) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307766132901) (lf 846770192460890120) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 8191120065332397817882) (lf 3293449) (lf 3293449))) (node (node (lf 99517413499043) (lf 6862999526919656341528) (lf 8781641089758406606936) (lf 99517413499043)) (node (lf 96718788228421268288241696) (lf 139646433230920) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676909) (lf 81366008102926) (lf 15906676909) (lf 15906676909)) (node (lf 3522875) (lf 1071950177184858144) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 878297595049787416) (lf 7969885242734605287460) (lf 11074183301)) (node (lf 61026184060971) (lf 9371909845535072895004) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441748119) (lf 103366105989168) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950943320) (lf 140746078846990) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10268893331) (lf 1144021519279570988) (lf 108856349327408) (lf 10268893331)) (node (lf 3825639449) (lf 9371783751342576058408) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 81368424022024) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 8191201126827155750932) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1302559) (lf 136352529055840) (lf 8781713131959281877052) (lf 1302559)) (node (lf 139100906021037) (lf 9297996781644673400884) (lf 139100906021037) (lf 139100906021037)) (node (lf 127008828350631) (lf 127550328537096) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490073) (lf 8560136011600552755226) (lf 3490073) (lf 3490073))) (node (node (lf 6912598055) (lf 954846689523990552) (lf 8707908159957497610334) (lf 6912598055)) (node (lf 11953940565910847266820) (lf 16576004104) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1144045712696983726) (lf 972862187813158926) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3227975) (lf 1044938474622779424) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1417349) (lf 878300893853155356) (lf 8781650068370359042084) (lf 1417349)) (node (lf 1369129474381414440) (lf 8412471989217083588638) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53332287348761) (lf 1112518862949941308) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 1153043558988234766) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210772) (lf 954870335466537012) (lf 999917870841004080) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 8486529186987256873000) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530088606) (lf 990876586591076360) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023808609) (lf 8117540251321749930004) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 35736342749213) (lf 6641530511643681980440) (lf 999920069864292420) (lf 35736342749213)) (node (lf 9298010295745849426076) (lf 9150548933142830039098) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731139051561) (lf 122052099473416) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178789) (lf 8191327230915257237530) (lf 3178789) (lf 3178789))) (node (node (lf 89464347826474012186542088) (lf 7084261378811794538524) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57730333745221) (lf 135805256138760) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007667) (lf 140746078552078) (lf 1007667) (lf 1007667)) (node (lf 3211615) (lf 1153030364848504864) (lf 3211615) (lf 3211615)))) (node (node (node (lf 7748434236364146507923) (lf 107212987498526) (lf 999892582073401386) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 864777996316704798) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441764505) (lf 1112518865097424988) (lf 119311441764505) (lf 119311441764505)) (node (lf 70926889361469) (lf 81368424120340) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1270046982769180699) (lf 107215269199936) (lf 1071986461069115440) (lf 1270046982769180699)) (node (lf 9224227823600260169882) (lf 7084387488397454164012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 129749620097032) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751809) (lf 9445795896623801139220) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11476967587) (lf 6862945483724127797272) (lf 8560262136579375169606) (lf 11476967587)) (node (lf 17114341567) (lf 9150548936441364922432) (lf 17114341567) (lf 17114341567)) (node (lf 15906726059) (lf 1071975465952673800) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 90163174998048) (lf 3211569) (lf 3211569))) (node (node (lf 102816082665643) (lf 9150341751067296202780) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134419) (lf 135805524606990) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 990885382684229646) (lf 2007157) (lf 2007157)) (node (lf 3195245) (lf 1062977062656868384) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 7969840206738331500580) (lf 1597587)) (node (lf 11611234469) (lf 8412580074508629049372) (lf 11611234469) (lf 11611234469)) (node (lf 1098999269854716114) (lf 1112507866222886948) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16443416757) (lf 999902477677985806) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136348821) (lf 1144021519011135528) (lf 8781713122063677227050) (lf 117110136348821)) (node (lf 1466535) (lf 9150368779262130241576) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 120952453185544) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664395965) (lf 8781415872393642328084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478164998020038606868) (lf 1035944475614822484) (lf 9445705846621486121020) (lf 10478164998020038606868)) (node (lf 68723570810909) (lf 1144009971320029230) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 990885382684229640) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 846761396367917082) (lf 3244303) (lf 3244303))) (node (node (lf 125905692598437) (lf 837753098406936600) (lf 8707908156658962727000) (lf 125905692598437)) (node (lf 106115624304824) (lf 1117019159478976584) (lf 106115624304824) (lf 106115624304824)) (node (lf 69826438291503) (lf 846758097832804366) (lf 69826438291503) (lf 69826438291503)) (node (lf 3350935) (lf 108856349163552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 107212584845336) (lf 8117540260117842952228) (lf 4764852231)) (node (lf 1071961176664260774) (lf 1144000075715575836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 135804584968240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445145505848) (lf 990910671452045326) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10671546515) (lf 107214061240366) (lf 127550328700976) (lf 10671546515)) (node (lf 8120705081) (lf 9298023796645367906344) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 1044916484389896200) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985951) (lf 9445579723841686962196) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 52228882915351) (lf 1117018065000661092) (lf 990900775847247940) (lf 52228882915351)) (node (lf 139101174472885) (lf 9150449850652492824628) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076843046387410583718) (lf 103358656905224) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 891797393312874522) (lf 3244315) (lf 3244315))) (node (node (lf 15503532199) (lf 1143997876692123672) (lf 9445795937305731367006) (lf 15503532199)) (node (lf 1468229558448218118) (lf 135801094881288) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1958121) (lf 90162369658894) (lf 1958121) (lf 1958121)) (node (lf 3391829) (lf 108856349327392) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1215997190170861574) (lf 954870333855924252) (lf 9445804912619148918820) (lf 1215997190170861574)) (node (lf 1532083) (lf 8412490003615593103390) (lf 1532083) (lf 1532083)) (node (lf 53332287332425) (lf 118759269007428) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980599003) (lf 1071986461069115406) (lf 16980599003) (lf 16980599003))) (node (node (lf 119307280507029) (lf 1116999922052169780) (lf 999920069864292400) (lf 119307280507029)) (node (lf 94905178124558541550665770) (lf 9150620980841263448104) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690018337) (lf 1071941381091704840) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889590849) (lf 9445705824631253565460) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53330676293663) (lf 7822122132363240767512) (lf 1153042459476590660) (lf 53330676293663)) (node (lf 4362592303) (lf 9298276008120105762874) (lf 4362592303) (lf 4362592303)) (node (lf 15638257893) (lf 140746078846984) (lf 15638257893) (lf 15638257893)) (node (lf 3309861) (lf 8560280126788628873242) (lf 3309861) (lf 3309861))) (node (node (lf 1044936279962468516) (lf 711654509474201628) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532535098123534344) (lf 12012748814) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2056437) (lf 90164517175310) (lf 2056437) (lf 2056437)) (node (lf 3375457) (lf 1062968266563715104) (lf 3375457) (lf 3375457)))) (node (node (node (lf 46731190542357) (lf 1026927928028200990) (lf 1153014971685699626) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 1144001175227007006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374647448) (lf 1062977067421630568) (lf 119311374647448) (lf 119311374647448)) (node (lf 114852675792889672658288700) (lf 1044916484389994516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102815008792731) (lf 1026927930309902400) (lf 990895278289092668) (lf 102815008792731)) (node (lf 35738222026781) (lf 864785692898099244) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 90163174998024) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 972862187813208090) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 8412471985918548705304) (lf 8781641079862801956934) (lf 8338730055520019054755)) (node (lf 12819226783) (lf 1135012667535917120) (lf 12819226783) (lf 12819226783)) (node (lf 15772442795) (lf 1071977664975962120) (lf 15772442795) (lf 15772442795)) (node (lf 3375413) (lf 990882084149297184) (lf 3375413) (lf 3375413))) (node (node (lf 1053937981860438178) (lf 7084324429206577840156) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 51133264076869) (lf 98416223354900) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121131061) (lf 1071950177184858126) (lf 8121131061) (lf 8121131061)) (node (lf 3309935) (lf 765702099828031524) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p35670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x344025533184be0bca997c4e516fd4cb614c839e888718c4221532b8bea4bdc1d783e6a6534b4c0b4473b8e76021c40b8726a64f074c12b5325871a094a991c38f06494c8610f931f82ee080a98ec3f10be94c6e20c84aea633074c8fd4a23a58e288a98bc033024201b40545315803206aa968d1e10f311fde3fb881925a14c4e20a82f126234c0c2fa530f8ffa1c52986c0d100a14c2e04387298e221c4e40c872880a7201c389805180a6000402851d1a3a20b44984c2a5073d4c1e38988070ef14c1601d92f0901f133c31880c508851cae403872a8fc320343f047c9901e1f22981c3af0afe0f9a980c5810afe17d297fc16925fb1cec40b874ca5f70b744ea52f9890e12c23aac79f0ea94bde2bd85790be94bd61c6816ca5e701ac04251efa3de1fda978c1d300994bbe00f83e6a5db032405152eb806a087c02d52e98cc20bc2973c3e725cb0ebc2fa52e38afa4b7a970c57d07cd4b7e10f9226a5bb05dc0d352db85ba0c923cdc8190f354b66168839ea5af00d496ac177043e069a969c7fd0ea54b463bb82528ed71dac40b87748fa720643e952cf890e134a966c6170d494b2e03686aca59315f410252c780b22c1226bc6310c5a135a962c6310c5a133a961c29f0be614f23d8c7070f611d0603480a28d2b1ff43a046898d121a542fa52c182ee06aa95fc26304c2008a95ec5b30df91df63ed877ca577004402d52b98aee0f9a95bc2d501d54ad61f284d0a56716ac1f352b18182110291cc62d06fa48e2364c62d0d910bbe19b86610d4909fe12f8331050209fc1778037032e01b401152af85ae078a956c25d012e0b2c14052a984be4aa2955c06100961c6e38d88170e1d4aa61bd82eea54f0134931c8070e2519463158650904b498c41252a590321fda8fbc62b23ed4a8e16c91f6a54306147ff529f8c221e3294ec3770de60e9a94dc09901cd0b8612d82e0a5330a6414a814aa52f209c41252958c560b5c3255293828203d2948c2a5074d1eb640c87aca51f0aa40a5528d807e0efc030928b8f6e201c38f528980c2001c07a47a78f4e1ea44114783901e1e0a943c08104dd1e4e4138792a48b15a492252858ac64a0e0df853ea503185c213527f854a038a93ed24904dd48de31582d7246d1c3603e870d04dd49ee315856b0c9549e63159236828b096c1b380f10c460b140578144a4ef10e4268527585aa038a939c4110be949c61ba83a6a4df06ec11e524b8c460ae4925526d8ada20123c4c62b05ae18343c452518c2a49423c6c62b05ae1e262b6864a8e970b3c1bb83a0828b0514148878d0e951c2e385878884df0964137526b8c5a196c36247bf903e1efa934c1151df9499e12e833f058e18641405265808e48ea931c82710111d9e4018766a4c31664354525f8f4a2036407880ca4bb1854353525b8e12204a142c25d050949662d98240a4af196c352525584ba0b1c14052538b2e06b2928c5950d49493e73b83eb1d014936161862304b217fc0c2924b8c7a09b4924c7811015491e1c1814a82a31064054414d829a0a940a852458c2a165428e92438bd61a8a920c6190d4d48fe38587a6a47b13cc28e47cb8f961fc640187f0900b18ac30982cd0c951c3691e80d68bb71c3440285daa47b1e04399523b8aa20eec6b34781903e1e0291cc6670d911e2e386878b05211d9640787648fdf209c3f751eb852247ac39852378c1a192a91ac2c103b2036c39ac76710061cd239bc61d05051c263848736a467097c31686670be9090e31384f1048548c612e827e85070974141522fa18219cc85d436586ca07a432b82df84b60b7a916c18703a91f1641387c4a457196c3634243877614ba120c2410546090a914c577244f05dc0ff40e985aa02f407447af8f5e1cb63fe872c95570fc421246ad891a040a13ec25d04f91aa635685df0d5127b64f68aa5060a2aaa912c25f0cc20bd290bc62b0c1e485a911c62b2445486630b86aa8a4f18ac90c45218c5e070427d853c8753177c2f6842281db14842f0852681cb03b414c80e4874b0ea414a83a4a4470b5c308864ea443186c28e521f85aa078a3fac439078d1c1e38387f4a43b0a8c1d044318c5210c23c6c80f0f190f261d583c8885318ac16b8650884310842f1842883cb06fc2a041e183c20a5c0f2521785ae193a4e2d217138a272c22589cca4370b64328521985b2193a90bc9c11392113c4e149c188aa11844e05215838a13cc29e51fb87aa47ea3b6c8170ed51c0e381876d03d9484e09c9211807e0182907c02903a201323b8c7070ee148362b883e68ebf1f6c3af520ba3ba07b2904c8190ed9481e01d8062a40b00fc901c23900c5480603191dda3ba1db28ffc49307cd47f601881cd079e47ee01e804ca3f308dc0f651f78c1a19328fac031039e14140c851f385a20e9a3d9c8170f6547c63ac91ef90321c428f6c2910efe47ae413878aa3d3032c0b551e7807e018a8f2c8170e35478e38791e1902e1cea8efc73d23bb206438e475b900e1d6a146c289051a0e5a8edc49d0c0619fa3f1c7e50fc547661f7842ea3af18bc0df82aea3ab0df433382f2a3a70d840af839aa3a30b4407545b58c5a16d48e7c1c50a85473621f8447017a12125b7c2b304b2062c187826c936b26d45b7846316f9472e15982fb07294726278852c833b0f8c0cac195033a008a31bc6230c6d) (ReplayFast.packedGroup 6 0x12baa28c0690d59513e019812f00b5513601393a6a897124ca24c1212395511e2468106a6cf4d9c387400d82e60032a22c1750019510e34b84aca88305d40c8543f84a20194a1ed1e50ee950ee3be8256a87304f40325437846a47943b69203001207b2a1ac49302a550ce2be91fe9383083401d89c1046a1dc4391805ea6af08349ab53dda7ba0f9aa0fc61d283d4eb60e893aca86304ec4e9542f85e219a41f3542d8cc24cc29d6c0290a064eb48f8d1f103214d661e99358a85712442c083e6a82f1cf4904941701e950a63c88814a84f121ca12c12f2635508e1548152a8431c949dc541f834648c29f5c0d127d55076261842b078d506e11c806483db08340f65419846a07b2a0bc00b03d9505615c8638a82708ec8f354118e3a1cf407a540f80d600bc9db872723c203d2a06c4b1095e185c32e85f48feb0eac3fa540b80d64f62a04c66706fa1b1aa03c37b020d501611d9201a4024b0aa01c7e90cf9500611d8066a7ff010c29e83c4a7fb04f426d93c6a7f700f401383d524964db49d353f980d64d929fbc13700c94fd62d193f38ffe1c8a9f8c02700764e9c38791e527794fbe09c8182a7db4f0c03253eb80764f22973c487095e12c420b84110d164e5497353e985960a029f3c3b511fd4f9620a9394a7c705dc11081aa951b092c54653e1824a4f7e0368106a6b306c401e842d26b14f76083866905e14f6e24384ac8333066401153d9827603d29ebc7eb0f814f561f7842f08161efc3e353d386fa199c17852fd827203d497e816aa6cb04e49b280f4a7a300640d647618f161d840ec53cfa3ba01929e6c3d9266548361d5920ca79704dc03053c9827a137c9e3d3b9278b05ac9e1d2d30e414f0638791e527714ede20193b6a77f010c15753bd827201829ddc06b010d4ee609e8060a76f033404353b588660fe29d9c23b00c94ec634d841d09654ebe0be84fca75b07448fd53ab81a24ea601d804aa74f032c02553a5837608fa9d1c1ff040606ec9d0c37904894e7e11a80628e0b07fc009805a80f705d4104818d00f61c129cec22d006a016a9cdc613059a19329ccc14100c94e5e050861f01454e562ba85730be94e4e30e8284a723069c0d5851b05014e3e3be8250a71b10b41de52c382ea4b0a9c5d30f0bea15d41f353898aa627da9c3d2e9270b1c6c024538380de0fe29a8d351050102ae94591e6814b02ac00880a4a703122c2469330a6ff12542fa53458d361a2c98793450be94df60a080608e5f1dc4397537b85920a029bcc2c90c3e0a029bbc37d0cce1b329bac4f30a794dce11a91e685231fc4148537186f24cc29b7c6170d4d4db63d9870e8d871b0c267536b80d6045407a53698cd60bca05fc0bf0186008a9b3d1e500c14d9634a872100c1482e03580f480cf482c03353638c36109a9b0c61b0a494d7e0ba81eca6bb14cc1e2535b88720f12913d321244e08cc16d806323be03e29acc70f0f660ef29abc235240227029aac70901b54c4e28c8280a5d300ec90152c3847607b23cbc797105d492e29583bea3b3168c8e6c7ff0f71168629486af0b41472e0368102830700ec030408b8116060c37f51c98f4e19fa4e0c23503dd20c60a09293104f001c030481f8472169240ec00900cd20668f28062902f097c98948078c6247320a2c1550289200e2ff924a8ffb11bc4e047fb8c4e4722297c6270a5d14b6313852c885f18a421747e58c52476231dc6230c7518fe311863e8c73188c31c463d8c4618f235dc6250d751ade31286b68d73189435c426b84b209aa136c25904d909c612c82708f530d748e5479f84be4ba23cbc7a90f2d1da63d487688e731ea439c479d8f3e1e723b9c79f0ee51d163cf87448e4b1e7c392400d903200323acc8190eb11f363f287cc8f871f943e147eb90061faa3dec8030f791fa640f881c8fb7207c3f44795903e1e523a4c8270e911f563ed88308fa31ff43e84705900e1c123dbc8070f6d1bfe40b86fe8f1f205c3fd4701902e1f52148c78f05210036380800c8e0b1c1400646ff8dfe0032951c62b25454a0e3179282a50b18bc94252b187ee4ac2915c62d245549ee16b927a8e971bcc3a5521b8c56486a90ac62f2429079631781e4878b0eac1e246c58c5a1b1217bc25f05ed0bd612f82f48d9b18b436646c78c5a1b1a178c25f05e10fe61d683f88c9f18ac327464b8c56192a324c62b0c911b2e31686ca80ef098c03b464d8c561932140c25d050114fe317853ea39f18bc8e745438c5e150a29dc62f0a752dbe3048b6e8a7b18bc29e45418c5e15021e3c3ab078d13f61d784fc82ff09840bf443f8c6210fa223c631088d11063188440888b18c422245e98bd24b0a3c4c6f50f1148a61109228a42f15ac90b47d98ffa1f620fcc01d03f2041a987c48b261d1ffe3ed87fea6a71acc2d25351806e06aa9a7c027019e012a38cc79f0e314d3630a86a4a68303442718170836300f49a041a98362004c0d4530f891217d23a1c7710e851e4614887a90f211cf640c873c8ea74c3c3a9534b859e0e7a9a4c60d0d494d1e0e98050a68b0eb41f3534387f612129a0c0d107a6012a99fd0ff0ce644228eac25f23a94cf647e89070dae240a99dd2b3099d4ce624384aea66f19943645313896212bc330861726254cb61ba932d02a52bee02c8afaa66b0b4498480e285e7097c1bd82f2a667)) (q (ReplayFast.packedGroup 6 0x26d250fc487099d0a460b986190d36185c30a860d0522287c510812f1d02139c270805902523b6c7768e6f14d63b447558cc11b4e0f3c015813915de072c0e681a91d1d2c2e403847c94f300f41e7804a936b0e94a6489b508de11844d84a1f8d3e1a4c30a86170d3605cc1488a1f144129a60bb81ae944304bc7644a1f943e28845344a6b887211f2510c391025e3a0250fc12f1d750a460b986190d36185c30a86930d3e53142578487091a530c50f8a211f7244b427083a5297e0a42510c6190c2e1854510813f14d653241d28b3a94d70c44534c3a505232db45bc83b516c504fe30c860d027e0a441d28b3f02ca5302148c311060a0e945a69369247229e45c28159097a3fc209fc6190c2e185437186d714d2096418282b9074a04fc5b98b83076a2daa09fc62328b648e4935835b07020e0c5a48b0b14d616742d7815916963fc478181b728f204fc1484a69874a2d0ca2d923907062cb453480f102b23c0a510ca21271953461d28a0a9443185c30a860d1441533e27384dd1fe1533623585530c79288651086e3074a286aa65c3a5143128861d28a2129930e44a6043ef87de102a9c6c6170c2a28e451783b51449287e8828fc922c63d2450f839109c204ec50e89df06ea4e32a63d40704e1531605284af29873a0475d8391090e12347768e6f09c2043c09d8a1d13be0dd40a78299074553061c78fa8a97f3ee41c990b0a9770eac1f3495784d2255aa5cc0cb02e152d600886aca7a344147e493b782323b2250fc10f262e3d2250dca1914360ed450f538d85a20e8a977c0bd088549fe152829501d5266e01e938c93334bbc0834173933205cc34f869b0d26186430b861513353dce00793d093373ff46c980c92272266c7b98ef6a37f0b4493f83a29ee7009c89c94bb1cc243e41d2838d237e016409481a91ee641749f8948d22e209a459ec3b5167946fe2578487091a46fc0a68f730276275a4cdd4bb006604bc98b84af01523dcc2438069237e4f6409d91e10e9a266c0b4499da49209c24ccc69f0d361a4c89c8ffd0c2e18644cc80a51dee04646c980cb074a256c4cdc38d21f1266634d86930d3e186430b86150c1a4edc82e8999025e3bda4cccffd133626648b8499b819a530a4ccd13904d2266c4ce83b513314ede0b986190c2a01640d441738d3e1a6c34986190c2e185430694b902e51bfe21583bc82e7364c89c9171005652d4388870f0e261cf4a5f8ef729825314a63805900aa04a47fe8f7300d6502c04293b7237e09a48d2905d090206bc21c8173231a00f437f54c7a27243e47fe83a5071a256aa62c1191ff953060658ffca52701ac94954b5a98252d2a61c485234953062428ffd01a24692a5fc12f014952e634f869b0d26186430b9171227252e4a5d8ffca97b05040c154bb8232043c77b93171ee552e66c980c9296a1c54969870f23ca52e489c8ffd074a398487c838d02d2286409c81291ee552e61ed91c51cc243e497494b78b7e471aa5ac02b0396014402483db079e00e48e2918d0ac60f22a59c13101494d9e23485fd0c7527fe4ff8ddf1bce14046f449ff93fe14142838e5893ff38cc2818e308ffb04cc02d431b889211043fe4309862a0c6c1848b2c93fb27f458289fb05f627fa582c9fd05fe0c145784aef80764d9c026415184ba098c0a849fd93fa2bbc1888af695eb52cc5828af505f62be2a59d4b315ee0c1c57854b386020c4c57753d589764f524e6c09d139902ee1ec83d3228502de05d80b700452f8e5f1803b177552c634c84b4906347848f28830972b09a46d04b918182008a5c7c1d1158d273630f8282939700ec02f49c99b1626f61f58d5893730dfc1bd92c888db11b44dc89c9137611544de49c988ba115c5ca49b988da2e3c4dc846f172111b64e6846d139211ac4e5446d88e211b45d549cd88a6116422d89cca95f12e43f247dfa52e1f7aa56c1d3039e343aa0ac5ff282952ae01f803b1a5d52a601d804ca94f0f9402d94a58026080aa51c0410791528628085031835527e129943d23cd52769cc89c5a3be4a4a3fec9c50ffa527422b8451175152765d3846317551ff623487fd08ba2e92a4dd19f07d6453aa4cc13709a120761fd84b485db083411a82530eee1dd490491e5103a07b2175c2eb05da1b1aa2bc10728ae040aa4bc6b3098910b621683bd807e0ef2a4ac64b0905524e2bb8202a9230fa4817548f807a0ef2a46c0cb021a01ac043948b8e4e47949f75489801e005c246812907ce041c356805b09620dec0fd83370f3d521e036948585ca041aa41c1a70356159c40254818bf618da399c0b1056e035c39887330f8a1e0421785d104dd51fe24981048cbf0fc423b84428cbb197432f83e6a8fb0b6423c80eaa8f70db435c54798a8e1feaa3bc00f003206baa3ac23703dd51ce2ff863ca8e3195435c546f8c060af41899286a8db1bac1c085b3245551ae36a946986c60e5aa33c5af0d9551961b08396a8c74acc3634b9f889e1f925cdc34b25592e66230863a9597020406b42f381fe0bca564cb9915962b242a38ac697332e6c2aa854f17312e6e5cf854b173551861b0945f8dbe0afc31d945da4be0e5aa2dc65b0d911ee600783c88e0f121c1f3455b8ab61c1c3dc54598cc2080a95ad2b5099e0e0c36354078ece1e128e5d4072395515e1bd879ea8ab1234257545387ca) (ReplayFast.packedGroup 6 0x106423f54fb838a0912a7cd205007e4a2c92547298e52130aa7bc7250fb929ee0a08a7aa9eb0d041d254f380ca53c6a1e8252a9df085499254ed82664fe2a75c12900b553a60ba91f8a90b1234a4254dd8b8245c2a61c69f0be9530623a8aaaa97f033ca6e54b989ca0e4ca5c54878246521a99dc27303b6069a993c1cd009120767e4881d1e9238cc01d90c1264e40c401a933b22de4ba411c87230e3e1c843be926325a652fc02d810b02520484093915b1d92441401380cb071a01240b881d309ca45a42e49170a6774c9c8188fc9103a3d248608e330b8216fc8b891690726074ca609163298609543ba877923ca498c8f391452676454406894dd87ba0142a61c233046a4b8c83d54c1a18216fc8b481d31f9217048b88393264e40c401a8e3300764ee409e84e10e461c843be92d304ae5304103805aa64f3f2440e8f491c6600ec86081cd005253748b785c10b7e45c48b48393298653a499387750ef2498c02491fb01a245148a8933b23ca4ee48b1533b8756124c21c933aa9d3081c10a805b024e4412a61c029218207347e4881d1e9238cc01d801500663b2406580490e2e1c3c3be91e504ae4ee410494c322c5537601490c1039a3f24719803b25d208e4391871f0e421df493192d304aa01241c981670196056c8b894c129b9539e974823929b1530ea19907a903b4304719881d220a530c7648fc929c3044c09c838d01965382a61c81d220a430471994c322b6539c974916f0b8245c43548677071e3f241d2932ea9cf530c8ad881d220a38cc7e4872125a61c8c3be90c102720e345a684e522e217042e4916f22d208e4a72c1d304a9530e019881d220a4304719812f00b6081c7e48139071a043c9f787230e421df496994c304ae05a402394caa9c708d49cf94d9a87a0942a6ac6b30b494fe601a94d8903b20748b893f922b643047198fc902720e4ca6a8ec901960434a70c16929bf4f0c0c154d582664304719803300b6081c111907b046a5354a1e89ca903b4fe48ad81331c661a647e4813903061c8c3be94dd004e2074a4653f99f92430471993f902720444a6f917109ca0e4c5c1816d046608d411c874f20f645bc39e82230afa4b4416d8200a9bf044471981390076060c9b2872300d61df4a6ecec90066530e8608e330b82016c8b7823929854fe601d810b025a3f249fc8ec8a9b70f8c2db54d98452016aa6bc11b23d10c961c78324a9ab430412b825303a608dc8b485bf22dd4766295823723b1534e16a81dca9a30aa40ee520b821a482aa64c2cb04f95316096805aa987430410394bf04a2073481854c1821605ac97a80cb220a04b476454bfa182081c114932522091c0e0ba82510e061dda2d2c5a500c5526621c8a1ea8b70044083542185ba07c2a0ec03f24954fb695d86aca7a30f8c01153bf8c264ab298ac00f2629169639187ff0b494e3600c8521079147668ec83be9003138409e86b315011dce2d1877310014da6279853a8e531f743928060809f013c3948084a5a304e407b5239a7721384359813d244f1c843ec84c4970b00f41ea91fb26da492a192c67706492e0e09c93ed02d92dce164827c96db087c9134b4d823a4bd25a5c275034d2b2e115857715952d2628d85130be90d9e12d83670f212d0e0da852f89e214ba59fc3430d512cf609e8aee96730b941004999892e0ba44cc4b0184424c7a57ec42d007e50843dd4af3822203d2380c70123ca136c9dc813d00725072578c7b323ca00fc1de806108565262565c17705ca080a1dfc03d077d29a62439442881f121c95c4409881e17442044a21856e2b2a3f2c0b50fc9037624e8603081d035606e828901a91ade32a86b6941b0ae431d49b580824efa148c12928a904fe306869f0d26185430b869b0c3205cc14889b5144201e450d813f040e29a4242847d017a283485883a524ea06a480a8269167a2ce2506c6170c1a1a7c30a869b0c3226d434981731442286c09f8a6915e20e947dc8a0d09c244b45359111079e352a578c69f0d3605cc50d813f042a185c306869f0c2a1a6c30c89b50d2605cc1488a21143604fc534820700f2121423e80bd074a283493a81a91f0a138482a8a6b1a1e0f3c81d4a69840e446c86d821504164114844803514d1286e50d838f297d286ea6490b0827f1a7c34986150c2e28841d2813f15e2016450d4af195fa0ed4580413f8d3e1a4c30b869b02e6288408584af090e123430b8615074a283409f8fb909c244b2510c29102e6186434d86170c2a1a4c34f90c1220a0e3c88290c10cde2bc45109031006a2bcc0d7805b02ee0e94094907b1e92489410582dd15ed2bce1038059043e12bc83d848d1e9201ac16e832525a203e2510caf1220a430410a826914420164a684af180f24f42506cb79076a2db24dac69f0d360a444da807915e24f445064af18d3e185434d8291136a44140b986190d260e9457890c1006a01641c78fc9035e139c0bb8aff041641ea578d10500b23f24860903109ce09a410a8af2941b1a7c30b869b052226d488281730c322bc45064b3b84d208544fd4a0d895e121c818916304d213745064af182e61a6c30b869f25d612bc83d8487091a458c7a4922509ba0b745084a21874a2bc24dac29102e61a6c30b86930d3e183420189b51f7252fc27383a516d926d61d2840300f21124a648b6d01ca))) (q (q (ReplayFast.packedGroup 6 0xde40fb823eac1f074c5c2560d872605c2b05c4e1072605bab04c48d0211581e30a8524ac0b1aec3ef84eaac0716040ff5601858e0abaaffc2dd28e957f6a2d8d14abf718c431684d4abf3086433c858cabef1fac28555f58dda48aaaf9c1bb03bd57c61b983a0abdf18ac24155ed8c561202979c10f019609a497955eb827657aa9ecc12d27f14bb609d810f27b205a403492eca5ff04ec97f940a810f046404355eb821e05a2af4c79b0e214eee20193baabcf4b4c3bd46cb86ee1b2a9dac4132769579621985f4abc719a417a55879e5641a408782dd2b0d4ed603793b4a98b00cc11194c486cf0d9c3e755e182f213f2aefc38d2bb1577611b95a4abb7081ca2746e587261acc37252c1806a087c96055d9846e082c12953df82424f7a3f8c7f110211fe600e80690ff1575e33c88b4abab0d1c0d655d38276503aae8c37506820e7aae7c5070a023e0aae6c3132aa1572e12e82610359572612e82610bca17cc28e81acab8f048c08355c5849a092454d532584324c92ae1c177043a2d2aae0c131095d56fe108935eab4b082cad255bd899a1bf2addc01d034d56e608792f4aa0f0e041b986fc8ff303ec16d92c88f3b1e743fc47058266088c382479fa62e0484246944f2a0e1e7aad3d5a70b1956de20c94ed0f3d567eacf86870d2649cc14855b588321e7aad9c39309c205b2ad8c269064d56be2438133095d56b61148b4aab5704a424684b28e77032ca05810d00d61ceaad4c20b021e0b74a3a87432b0d569ead38256a8b7088c1728127294e516c02d55a7a54a1ddaad2c38d05ba094c0f78774ab4701b409080a2ab4304a42468104ab3f04a4ac8559da81a0f9aacdc2370b4556661ba839eab2f0484aa75595ab2212bc34f930eab275644349930eab2312c425a8417261d4f8624693e0ab1f13940d2c39102d906660d28198ab1b11d41f8841eab170f942565589807a492aac3c13b01ed5616131825f020d560e0bb957eab03125c9bf557f84064dc40ff557d87ca166a239c63508e555ee00a8021034d09ce13981a8aaf3187491855778bbe17ac29155758c62031415755738596551e05c80e68f4f1b543d3551d8da654729b2c11126c94bf608892fca79f182caa34b0584764f3a184c309160951862fc9460aae300fc9ab53cd80564f32a07c10d281d554615c9550aa831804aa052d182224b42a66c5fb299902ee1ee80baa95f112ca57548d804e52325ccc5fd173155be1bf81529007096440142e3844a0b8aaa4c44b2a9154c615c9530aa470d8ca91551586d254525a1c54b168551ce15c9472a8fb02f4a3e53b5891e4ed2a81c33d2a052c062bb8b00a75f15fc9d749cd859627325cdc6191735197e05e865ea56318c4958527b8c1e49eaab6d1df01f54d469a881a8aac71234a5d524b879a492aaafc23b027a4f3aaabc0b902a5131e35984c6aaa70e4c129545586e609129e0c4d9292d4e9e13c85f4a5cb187428e4b4b806e2d2a965c72b0ea144ee0658084a26b049496547578eae1db40f842e38aee0b8c1005131800e1d3c3898086a253145c0d54e27819a05aa6a7ce271a9d447e113805a9f7b1d6c3b74e279c4e3ef2048c0910045442601d93b8a16b0dec9ee4f3d87ce3afe1d692e49c4f44240158f3d1d7e55b489490b51c4e00ec9d3913b25d21c7c93193cd223e509c89a9130a74f4e9c884513980764f049e64f3da212555c89c8f3ca74f16f4aa94f3da212558c713805927e20fa479e9455225144e6884802b07f644e479e948d1c4d44e6aaf8e270252123488484b107d644e42cc93a6aabf557c884556d87d244223cfd44f025e00cc036848d28924c5c08380a3096618641bd879f0596087c918540b821a502aab5c22d0b354eee08693baaad318443245567801206422d0c43926b6168426a55658aee07faab1d3a71c4d5586132810b0109557e1f49128aabb073401d802925e355540265135a7721c7c93191092aba44d41ed92f0aabb1714aa9555b879e0ef2394c13d09b61ca29f6c55f26b54e9e015803b07d244a47de955727da060c38f9263274e513c75f55598066016a9f6c13702723cf409493ecaaaf0fac89c83db0b8a44d2aaac70f23ca4e7aaa9c3eb227150061ea924aa78f05d4a004797827a4f1a35cc3690cb20b7c3cb86b8aaa354c49249414aa9f01b408047a78caa1e9ca35554d8cae19faaa5c60904dd54f6300953caa9312ec3f255478106127c1f755458c3e02749f45543858618e2aa0c31d2a7f062c136553d8b12195c185867ca6cf0b149b3553b88320a02a87c3692a1d54e605880d6aa6f011c0ec553583660752a99c60504dd1e9e3d3867c885315b421455318bfe09b2a97c619246154b637b82d323ed54ae6e08dc505ba36b2a94c0b9029528362ff8a0caa4f1834324552587021b2aa91c6d52a43195435d551f82222e0aa8ec65506c61dfc3c0870b252e1e8c41186bb072e136c33f41ef8eda07baa8dc63b2a3319fc3f4880aa79f4f3c961545f8bf2517aa8bc6990961545632c86ba9eaf04f47ab5513859218740d08282aa2317140f05235808e48d2a87c659097a1aea327c6130c9d54363be8252aa170b34140464f859a193aa84c2cd0c2648c2a83c349096554160ba818caa07187c04f9254aa0354046e5813b1c8154060a081391fb553fe1d583ad25dd207640e8d5aa9fb) (ReplayFast.packedGroup 6 0x1ab49ce806901164082626d1010522105c2468c4f189a414c1f3801f002a0ebc094959f00b612c4083966d05dd414e2088417189e31349ca9042a09704a46278c4d091a414c8258106a0a70eac24683e7002e01d4b75504b80e20eac24683e720a6412c1e484f9095e0fc4a06505380e20f1c825c0172c921ab2038c04100e20f1c06286aca0870fac8965039875619742e485c50d49087610e931ea05f50748e685a2975757540d54ba988be11342328baa974f16cc1c086c697171acc40f4b8986b207dc1a94b8797122e2c5c3846b174d2e2e229845517152e9630a92430a492e265d28b8908b22ea2811c24106f2080a809c37f04893e0e1bf95749e1b1b4436b8b7e9d1b42e486a84051d49389e16795f09bcf140c8054d0da9b2018a611c2352d724e7a610c4df1c4d1486290902e8d2b046c9fe45219f061a54746904b00661484829812f202634346f3813d030600ec38e871f0e421cf493192d3279a410c20c879f1e1a308481196d72db530861c692ec8d2b3e0c290905318421a547864c219a1a5ba46118c21079e0f6481c904320960fe61d58129091a0fe41f394892dd7503427c83c8add300bc7c1852120a634340658de72dcf04f49554695a81604ec34a87211a1a060c6f356e587a600f44cd936d269d412e1f4904aad33010cb4c56e388321e7aae3c4972b8d41661c694f28a43148482c56e18472094ab6fc49329755b668ee81f2adaf08bc3fe5005827256e43a7874d0e7a47944134521adae40148098d0d1f06379c6118c21090e524474680cb2dbe3c34b0e8129204612c497381192cda1482a48d44f025e5b62802d0131a1a3e0c6f382072922412ca278e8d200a5b7c7865005840e5874094902300b6082c00a9004adbf5234a7083fb2b5e408ab6ec49315e1416682c83eb205d5b6e1f59058adb359b42585005881e4012b6bd49120950c8e09393f883df0b740f7879906455b5637d85670c95573636f95cc941f09b4a0381d693fb0adc0408270861327f41848a0f14120bf45054a0f861e0c0c50756d3806e09d40d756d1879a53e2b67c65905bd5b3601d813926ca000c955560d89ca5832060c3f7018201dab65c37706e219b2b64c41901495b1e294959aad8b47749af56c1839a4bc2b5fc29f05265afcb60851703c55b06130825d2d815b0e14f829303c65afab60c22d273a01540d752f180764bc2b5fc26104ba00d411681a6ad7b08ec61656bb8ae21c1a61ac233046a08e461a563b8aee58ea642d1f9046e1dae3b58250986b098412f8c33259232125f2cc35046e08e45f256b9a87a093a61acbf9046a30d2b5bc03b273d5ad6112949384c2097ca4956b3807e5a7a617c215041230bab58c21f2d59200e2388802ad5f01644e955bfa3ba56fab56c29f053a098412f81fd040615f412256abad5605740aa8a1cad5726cc0ac895aad532f740e68c28ad4f50f4992560984be098cb04558581d60282a1ac29d0542097c1318101286a5612b4ec1292d395a96095969cad471814aa656a1845e016ab4fc06b26c95a762469584ad37028c16580a8ab8f01b417495c6ad3313e429e49538c3a17d2290c0e512a50fe621a83f883cb07949b4852103555a5e3f5850ead2b0fac67543f980ea0fe2b49c4332569500601e9400898b04ec262940a864f0464134821b0cea0c9aac4d2b10d59508610794208ab70f3c282852b03a2156cac4568f80525a3ab48c06d2b8d5a3e0e88b84ad1b0fb47e1479d801607ca1dfc52b07aa0744281855b077d0c9e193879d0b195a2e1f6914aad130fb4761568787da40aab42c61905095a0e1f68d54ad0310044af567f8e7a482ab3ec3ed22dd59ee8b4967987da45623a2c7450fb91dce3b9935eacef228c0c488aeaceb17b43525673805a04641348084ace302f42225641842251022d1c52b0b45084e10996408e871d0c079566f87d23b92262c73d0fae1312b36c68b0d36164c79e4c87990a321c157566b8e6e0d420a7c0b9029d5876350961ca9871a64b0e468f8d1e530a51eca1d147a1b5451f5669890e4b12b33c5e10b05599620a806f0145598e01d944cacc350d4083565f9ff6121c970565d868e029a579c3e923290fe620883f8904f04e44138af2a9631064a58565b8f1e4d4ab2cc0750849595e09c8caaa7ef08ec9fb4437886e0fe2a2cd4592afd595630686a6a84305d4a105653aa121212b28c3e50965593e1d590b580da4f84092848d216a44d2b26c13915e5592e0ac81632555525e0a09496ac930dec0a9564784ba09840d3548582565212b00c25d2c01591638c93a8ac874a5c35d564185ba07c400580f2864f19d41c88326ac7f02e40715635ac6a363c1e68d6cac6b0f6cb1a563dab7e3ef4a20563b84be0984102563987b6426ab1bd63707b60f3468d56379a460f3c8405635879e4622b19d63307ae0f348ba5633a3260f2c8bd5177a2ee58cc1eb83cd1ac158ce8bb8d730796359a8bbc3db07b20f3c8bb5631900a06b29e5d3cb09a158be30e93e8ac5b14c49d7562b97ae2f54157562988d218f2955c03b2555589e00e8013015158969f99352ac47121c57855818c2211ec2934109ab020422b10c71f0f6e10b2b0fc4ad24e7105c939561d891a04ac258561b8c8609ec20d8620ac330b6c9f0561785ba07bab0ad1b70a0a4152b09c131096952c609894b0ac23)) (q (ReplayFast.packedGroup 6 0xdc451bc2cb073d28d625284a31235279e4f38a37146a12fc51f4a37897a12ec51b49e793be277425c89e6a1670fac87150a787d2438a809c1992af1024604d8090837306f40dc4f9b8376404a711c2d529a249d232cc6590f264a5c711823728f53a86578870e9a5716cc11f4c39a14a52247cd8d2b214a3a841e783d9214e30e485450af827a4f248988c20a1570f2c57e4e03879e588a61cd0ab187230dca6c808b1a56380c01d90a51d420f6c85785c90b7e353c91c90b2a1574d24855472980761ca29e5c22d03554d261f490a49e3f171c0254ea180563c7c0459349214e380c9ac90a9221204f438f92ab0f6e0324065948f1d4210aca7e53499e3e022c01583ab1c0604f495580c901a2032c8548ea1083204bca2784b5090a166432e86f526913c7e85294e9214e30e461b93cb1e3e53661fc8a1ea797121c61c8c372922536278fd0a9214a00ac2438ea12a023c7c09482911c0612c401d93ab0c2e1c3c55591e5279554069f88e02a9d30f3c85294d9007a5404a748ea0aa03121c61c8c37292153a6a26870f2c46380aa6cc3eb009552261f490aaa85f04f4a0d47d388ba54e20dcc1b90045129e0b8874f0fa6129aa0ec30500fa552aa07c6630d8950360dd8244a807187c0d7527787d634fa923c6970969287e24384390fea49dc50f8041248d3d5e7bb939d1f513bfea808eff1eae36da9fec5ff282a500c40542018aee08020c9c0290091063e0c98005031d4fd6335957ea2574f3c807912b1a114f3e9e790e1039a35ea9e7c1cf03a234ca994c5070a06456298fc23b205d4bb6881907905ba3d1a877d0ef1f8d13de27b817e8be317c42f58498a3f7573c8778ff6a1cf177c87350f98be2178420f50f5827a04ec6d850efa1de3e142828fc8a1df14042818f78a1cf17ac29250d3a2ee453c05d8d58888b4ac401183c3018e111227dc1c109f605fa862c5572033062429042eb825a0baa79ec2a3052a0772757c235273e0824b624d3d87d63ff2623c3e91fd90526090849328924f7c0a4832325d650ba345c68b0b221a6c79e4105988e3abc86283e907d6439c87c944f045a34f480c81050b8a43d2623cc4721893eb624992769e5f00fc9e44e158802270a624c2112585311e69e8c4707b647ec87a4c479a7a38546238f2f27e23eb2623cd3d188e032c7d64c47988e34f470a802f2555311e1f490e70252123470a8d3d005e01e46238c49026e3eb4899813d0e1e43bcb11829109621344869861707f22aaa921c447090547ee2e291faa45b105c9ed520d8aee560a175c22f2ab104160e881051e5e00ac1ed8fad1c2a04e4577410580560f6c921922d203207448fd83e921ce12347d68e15167a52a457790ef0e1e04dcb1192cf020a434cb0e93d3241a0baa921d22d273a47ea916c12907d2439a8fdc3eb21f147c62aa81892b993e0e0d9824724591a0e0dd8f828d031a042e68682a39b4e6c166953a873b097416482ae8733066ca844287873a0a1c1cc4b2d863a0c2c59640878196021a8e5c5ff24fa505289bc2fd062e0c3c59b513381964ea2897c3ed00954496892912d839a44ae0e98520a24b35240e78d00a223141c2904f0d8db23c32882c3072d45440628c961a8e77009c39d50b188964f3a81cc01b29113ee610494e89e730b4cb6a4ebb80da472a4fec60b13f9388e1b496ce9a971844ac64c57817255ba40bc487102d013e013804e885b0f94a06413f8cc60f9a025ce23009644446a5813f011600fc216910500560f3c7dc813d27724aac38f80c901961edc75d83bd085653f4880413fa20a352c8588fb900560f3c09f913303a647ec577870f02722bc42498f38827f10b46a590b11f7200fc2e485bf1a9e0e9489b8a1b240a2d8c38f84e524c64494a2694271d75012e711842d1a964414858804b01164d6c294813f226e3156974823927e904fe216935b075616a43839100809710b46a58e232162441401d8fb927721c7c931912b00964494394842b078a11f423f856101923134899404b9c4644ac2168d4b00763ee49dc871f24c61c7439e813d096e44140158c5718aa0fe479c814d28163aec09784b5027e012c4ec816314f904fe1ed813f207244ca895cfb9085a352c882802b18ae31541fd83e9224a0fe420c8f390e763aea890c06b022a5272216c42d2209446e38f81d300a5266e1e9899aa0df08d49af442da23610b41ec8d4a885b44042168d4a8f6704e4955442d9c4600ac7dc90b1223600ec9d5870f23ca10b49dc92032222022c89b83ab273e121c970906e885b1eccb11842d0115445e09c940ea21b032cb73510187d24492856d1df2815410e000939ea04304e44ef4fb5805207340264f35805247c4a544eb7842e064270fc5c91a9d351e1c98d4e8117022c89083e92201108e2f885e10845022e7da8eb7289e351c856910101160734810822d2085022e75b8e1f1a8e022c79a8139215a060c38f9263025e4404896912b005600ec57783d9079e445c88680490832032425a84850c1a40e2896c02b07b6414e0e98aeea09759fc38e4eb79c3e3adc880808b1e6a04e40868d47215a00ec06593f107b644ac2df85c9225e353c9018393189f4ca43904c4d87b64d1a045ce1f1a8e412c886803f189a445c88083cb1f6a00ac068933325561c4438781370e261eb489a8eb708060edc1f58129225a) (q (ReplayFast.packedGroup 6 0xa7412285f30bca2c7428e9348963b15143fb8bbb25922c742818c2917c630d258ec7f7259216142a285e50be6147c5dd8a9d047230ea40cc7f70bd217145e087f70bd217149c487f70bd217242e2819d103217a414e85c505420a7c1498c3c963706743fb829f053a0a4c1508b1b0b92171c6408bf12c5631fc11c92e90076343438e872317764a943be825326925ac401a84ff1862591c2c6935704520c04628481f8dae169240cc03b047230d440c8253039a207a58dcb1b17e217145e04b1b853a17bc3fb819d053e09142f2829305422c9c5f282392d5a58ec6438c8b16365ac458e4b27964e2f542e29388964f067414f829d0fee0a4c1508b270b8a20641298251039a30f440fd2e90e3a1c8c95287ff103e30ac1c98c04903f2ca440f8c6d0daa163427f9348965332241c78035009608a4b234b2780761fdc64085cb186a5b0c5dd4b1d84465aa41d086a518b219d455f4b1b871e088c62c4819807620643ba4b198ed22054aa14aed97ca3114b5e8be6833b0a4c14f819d03c52bae5758aed15ce2c742cb854716312bb62a4854d15da165c5944aeb96362bac59585970aa62c9a0cec7f7053e0a7414982a10b8a067461ecc8718770fac635419d8b8a49a43fb937f0b8a06741e48039039630d45e0d2c917e906760e585c5053e0a743fb82451906067462e8c70833b0a7c1508045033a098c5f38c3b187a2f0461683cf047622fc0ca8ae698bb072c1f58c5c833b098412f82632d5a06741024b218da21b4c5904c83853e0a4c0ee4c5d97d6320c62e4c7197ea320c638537f8ac617a2964c3eb17d548f61c78252990700fc61ac2391a192b76251867e8fef16f42df85f30bca0a7c149826104be1fdc9bf8c7f0b82310c0f1864b03a62b7428f8c35259216c45644c35984a17942f9851f18fe30cc0148c4303a60a7c14e823d17ea30d4b608a9d0aa62a7a56ecc8918860a7c14e829304c2097401a92d5034e30cc114823d17ea08d41d0804b071e2a5a3fbc293053e16fc0f185f30bca170432587f7247a302c5dd851f159216bca508add15a22b6436b8c6d87d631b2605c293053e078c01a95c88fef17042df8c8318820a4c14f81e3053a098412e8bf1074e302c1c9941f006a5ac49a481a7186213fc11482350fee3142a0fc5f30bca2eec28f8521157a141c63353cf8a9a24fa9c4cbd907d62f129bfc5bd17b12eee896829f053a0a4c150962b039e2eea9a4c0352b9549a6621923d87d630ea3fbc675071e1fdc2c65231846a56fc9b95131899a0e0c06286c90bda111a810c36b015e1e2a56fc3e921712ade2e3851c95430eb425884269497290c94e85b70b9529263368ebe948b124cb484a4386e60e9a520c59f0d7128fe30e852494770ddc3644a3986ee1bc41d34a37a3ca1c9a2ecc1112041065e0cb92691ced065e088811b1cd1026e0cb833b067a536404d805a880f204440587eb0f7e143c2ec840694670fac85d4a2f945e05ec0e181fc94635a44ae3937e945f05ec9e8820294570f840114a29956e07a45504a279e7a0e9a512cb01047d27e61f1859a832f0b2c0cb82a3073d27de32a84bd06de58120a3c4b7028d279e25e836f2a41279623086370fc31f8427549d990ca008a42ec85d004520964fc84bd139d065e5d9819687870b0c7c14197832e5514a7483a4832f0b2c0cb8b9b2a5e4e7437c86a8832f065c1d241ef85ba37ba0cbd4d901360b2c5178a39032e54040ee4197946e27dca6c809b145e28e41e1837506b628ac8988385144e07bc36785c91472016c16580eb09aa11e421c84b70892551402284d307c24d240cb92310a4217dc51f89d91492285c4f28a4b14865204412950e93b32764a908a3313f212749e749d9905620b440687e30c6e13a424e8a3083df0b2c0759545147209942e389d92a12191c23c92c11452279c84990e9041607ba4ecc5c92cf6289451d89d907d2469a51dca33145a0ed452241ef81163d9c8498e51046a07ba513c2cb148127dea6c8a2f14720f0c2a2921f0df6151451d827b273a27d491e8a2693eb27d44fb4a41a83e016a51dc2cb2af2289e5138a3b0aae4e2251dca410ab227ca51cc097026928be5d98ade93c70fb44edc3e91039276625e89db13b2278c4f089e5093a154c1da85c922b1289651d8a2f147228941da85532cf554ee09e82ec95bf44c451b83750596553c0714a3f9476284451f8637104a5452513cadf144d53a637c84b49e6f3cdc025811d022e3c0a79bc04b1fd2043c7b045418a8253a47e1810f1e85150687f8f3102223eba1e1c10b2a8a54e425a9131146e0dd4a6c954f01360e9416580eb00b6507c1e185c1074a1bec2e481e31e6e150456443c3874a551416583ab0df617242e0847d03c63cdc9c68ac907860242a9cc6f9074954060cd805aa9d3047408b8efca9b30b2c07154d1846a5692a44c3e109a54d26165809101c52ece1658bb2a67f0f8425747e5897e1f9291cd239267e012a91cc6770cea456a79bd2391f6e3cdc0889122a47348e478081171fcd48e608e810f1ebd291e1ba8100945313544f3808a93eb28a42a6855913e928a64f7854f145128ae31683772c010406080814a93ef28ac4fb8551148d2ece04b80e295bf27bc2aa8a2a95932b2456bcad70a92155c2a98ade95af2b5c2a6855115b12b5e56b855917650406b308100a263) (ReplayFast.packedGroup 6 0x532a0fc08304dd504636e849d22094f96b2e80a2a763088c3fe4c81843e05dc64092c0a75b0b1c16781ac86434e246e383e1002a2f845ef83e91b9a5b5c2e3868b06414e268e58dc6a6ff4dec11589f8a3970fac6e946918572472a342c6850d223afa190cdc51bae4dfc33a86771ba637346e183a5071e0c849c4831f10b608b40978dbf04d2365a9c4c3211b8a375c6e1838f074a4dfc33b8dcd0cea374c9c488e5061a216c11381292a554e266e28dd71b860e3c1d288d306424dfc33a8dd3045a089ca8493d327110c866e28dd71b860e3c1d2937f0cee37344538321063a0c2c42d88d311ca04a4a278bdd23aa4e263fb8902a6ff375c6e28dc3074a0e3c482537b8d1a1a7475f53519e7a4d2a9a4c61905011dce1048772a68707340148c40a62b1c6c97452cd8cba4b3297dc2a3052a078a96ac4e1292d4b262829440a553025ca6449f788c627da934c37502a548560d9824b03a947b61af945ea3930cd417b85770b3540e650f90390fe93c1624981029dfb0fac87e4efb82ea4eb26d6c2171871316610b81cd29cd2dc60908aea8de31bc43634b6d828255b4a5e49c5938a52f253dc1bb18b2078a2b1c2071df6012c10582151f2a3e147e48cf714f63a040138dd3007600d402d810b0ac62dc47fb81d307d252a47f4870f29d6479461e92e900d63fec2be8b6c96e333dc53d8e81004e374c01d8563006a16fc7fd92e90e3a1c7c3d6926327524d3c02680c91fbe072c96092d509fe2f749a183b694f7513c6d64563806a012c02d8cf71f920f6c1ec83cf1fee3f7c7ea85c9074a3ff450d8b71289e04847f486a90cee158c61e8dd31fe2053453d4b7199ee3f241ed8ff707b23f7c1e78fd50b923ff450d83a5006a016c0bb804b1d023bf496081af05920a042ef86190c3e3c140948fe90cee10145b84f05826a562cabf4efd9ba600d402d810b19ee4fb47f88efd187a3c0ea5e814100d6504277ec1291df9158e9f687f526b6158c98a4efb9e063e541048efb1f093c0e103945b187a3bec7c28dd31f9200c467b81cd07d23fa43fe800f002a3c0ca548aef0e1e05048f28ff125d2597a781c3e91fd2374c61e83b307b60f641e78ff71fbe3f5450f83c91fe205342af85630282295a780c42b07893bf61f48fe89df753b46d6cfe907d23f22663c58105ce0872645c71d19131cf407b4c87891e0f9a641d2152ac928c6172820302fa28c2640d37b035d31fe1f293b127c931c62bb8b0124524e7428b8379037a166a636c1d329cd317611c86b30b4d30f66638efd187a3c0477d83db03a600ac6d694a907d61c3c78191e525d216f47824c59852a091229cc0430a720f223b9c2370ee531461139564988b08b4a274c438e36018a3b5c76b1f7130f661e85c51e05310601d94a90e36480a61ec3eb1df930ee12c836123da302a4fbc49d02ba1b4c4fb4c3788de01f406b925b141930ce251831f08c2020c58d4c31858a11bc617c5f92a3530b60ab946498570584a2f4c158dc63052614c2d30c9530961bb9336982f059425191c928d5305615f816528ba2e623e6c4b92a461f342184c0b8c0a0c4c1364c05859a184c9a8950897e3184416c847b0c992f9e0b3839697cb184423a864c97c7059c1b186db01ae1aec94b8730881717342ea840a88b70d2c92040db88b602c406d482d85aa388c93a8181055255442a281e28f9b1f3441640d3808e034a5eec6132a152f5607f814c978303fc9544bbb8c260b341414b918bf611c431e40c7818e2e42595c097067a184c9f449fd8c0e27f428787eb0f092ca623180af02ba2882593c61129812c763048189298e075a0dec339285906560de81949637180c13787870e161f0c411840b0baa19fa576c20b28e92bae019911e953f01ac97e4a2983a22cf22f9d4df02d5131609b85a086a31acc2624261853e0a4c0f195c8847f04e408792fa833b06741038351047e310c1308c1704222baa11fc23f06a217146204351847e06741038351292617cc10485c5186117ce1a88261047e17a62e2852086a309840ce820706a2085c1068a2886a309840ce820716363092130d6bf18160674103826104ba0d442b48035035d0d460ce820704c2097401a81a6847f15141a8823f0bd20674103829f0526078c2f98a29ad5a30522f4ca29033a081c14f8293041a17a460b4a29833a081c14f8293184a17a60f185f2847f0d442f4823f033a081ca4996bf182917a6b5f8c16847f0d442a282930bca171c325829d0bde16f4363819d040e524c14f823f04be078cb5f8c2918562eec11b8a29153e1b5c54d4351833a081c576949306a206746178c37041e30b21a8c29315da171c14e819d040e097c12e83a706a216542a28aed0b7a17a4149829f0302077c2f285c70c962b22576c19d040e2bb46218b1b84125ab46194aed833a081c108821715d75ab461645f38be6179412e851d03512a062a5901890331acc2708a808fef1b44483419d833a49a40ce87f7053e0a7412285e5052617142e3963b0bd22bac620419d90322c6c2a2829f053a1fdc12285e50526067458e8aed17e92c760ce88191636151414f829d0fee09142f2829305422c740e9803b186a321c576c5c72c762bae3258aed15d52c760ce88191636151414f829d0fee09142f2829317ba2f6411c85c70c962baa0cecb1b0a8a1fdc2c2819d053e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c24e8645089217dc3c387c307de01e40714365865a0d9458346038c262d145d1860305a626fc04082b704de1e1c38487e10fe349c453f47e18c262d143e9cb29172d1f2e05780b5137e11e45c9473386e60b4c1d3470d85b249e45cb86e1174503a60748b928de302e4365c0ff0295149e5b582bb1746302c0c48b9d0c1e159c29346c98d9e1b848fb8ba2837b03fc1bd81bc89ef0cd427b436586ca2d42296c0ad017214b43c5463386be0e52311c5c90749174e0da81d88a5b0dac53f44f783ee2f02265c2472a6913263078f3883af06d42a881d6832b00eca714143804e414a09fc04708b9037615b9532816704fca31405d80ba02cc0a14077832a03741bb86f32a360d0c1a0832b1586081c11782290446015c03b415587da35d20a2c0f102b230f203bc3770de60e9c16982cf053247cc265947f00ee1b1c2f685df0cca198caac407786ee1bcc8f983a705320b3c16984cb096e0ac414b82f90b5e16fc0a28487099211b424183c5008a526c56489f509ee28ac03b80790a5a055481f8f7d02223c2a296ccef1ade044466a415583a205541ea917907da45d20aaca53154e05544bd41458b7e16ac2d784b7256603b44338ac90a4214440a28871111620e4aa188de828b051444d88352a1e22520a2c1b5031221fc4238145127d1446428885703122192265c6f306ee309451d94670d9617b42ef85eb0cc652ec2df8511088e2b24236848329350656a8d834106561bcc1bb83a7053206540809269003e132c959445d8c120624507419586ee1bcc1d382992a360d0419586c7032a007c52340dd8a5a03741bb86f3074e0b3c15891f32a360d0c1a0832b05f22b0c22e83770de60e9c14b85eb0cca198ca95852d059e0ac48f9951b06820cac17c8ac3032a223447588ef10762344311885888bb1b2436384cb099a117441d92b288bb12dc22e8a0916622cbc23781630162174a22ec5af0bfe18cc378807d02c609bc5578b5916a61e042a7845d101651ca319c5af0c661bc642c92b28c6717fc03e826f0f0e1c243e98b53155a2d54311c54f2a1d14b61bb86f301ba0e9c16991f32a360d0419582f915862cd44d58a1500fa14b436484b7099a2d6c5ab81630baf115c399452daa360ddc37983a705a60cac478819481bb546c1a1834106560be41bb86f3158614b406e8431166a23c45388a1516be096415b807d2a661dfc0ca8ba70d8e2c442d78b5d091f189c319443185a64a720cac665027d037629683770de647cca8d832b135603744d485af0ac21bc42ef8c2881bb1bcca8d832b06ee47cc29689ab05a62694561899712d60d044ac8343135a267c21882f9032a12dc25d8a3b1346177c5f2878d096a02944d080dd12ed10c6224845f0c9a18444d04195aa360cac1bb86f323e62b0c4b5852d13560d041a182d3133e0be4316819517ca123c2184195933e26b44ac89a5094620ec4cb819d096a02944d080831dae3b8423f947f0876030415780dd12ee15b40ca81e081bb020c2518605056a1544a0f8ee30f0e159c3e189a7076a0372218c2d30c222f9479c878d1346269c4bb83bb16861f2c21845d3858a1c3459b8b310bf21b7425187e10c7514b61bb86f323e62ad436385af174e546c1a1834106560be456183a705620b3c29686230ba62a8c5338a09166e2c245998b31015e17e40d9836b0a9e29cc36e85d7285218e22e9c62304b2174c50b8a1313aa28444f58a032ada153c36e9021101250522e9c5ff04b2188c03e826f0efe174c5598a4f152a18ce0db90208ba717fc03e826f0efe096431185d314de2c3c0d990208ba717fc03e826f0efe0964311863314da06d42a790212a1e2c32296c5af0b3a265c4ac89ad131626a44bb81b30a9e269453986dd0ba650543f8852c956b546c19583770de62b0c55a82b9058a265a55ac6630cca194c2f5951b06860d0419582f906ee1bcc56183a7052e0b3ca958c3714e6256450989d502ba496a539ca7312d626a40ac8ab494e7058c2378c3114e62cdc057870d8bfe1c3292dc6530c66546c1a1834106560be41bb86f3158629b461b8ab51412285c4ac89eb0bfe1b7423780af0a9e041431c9551102607349aa4ab5956a25dc4cb89ad0a9e17fc36e84a32a3218e255ac0af156a2cdc618c6dd094630c261bc6630cca546c19588eb07cd29b65368a4e956b11bc03e8c3724b61b742a78ab4aadb06d40db89e8aab313441f383ab003e005422180a115421212aa1c1b50289219e1f38ac910ce251449a894710922374186950e8b9715bc2e5552b8b5e52ec2a1525ba8e6496c06b4a6d94ce29c453689d512d629cc2a7831f2a1d123e05a89a280ef007c03b848f2565546e37983a4aa1f17fc237807d24fa51ca561c2c706760e820e2c62f038a0aba553c2f9151625ec561833b0e662a9aa85d2992b314c46a1593108ec30d7c0d982bb0ec15406242847f0c865792995c415083a4caa2e7d15b265240aa28fc71b295114462df85bd0a3d143628685cf0a2137de1f48df6a9d308ec83451118a024442a6fc0312591429e1f590a6a9b30fb485d54c7846a08e483e47cd81621f32a60c3ed227d52862698446a53f11fc94f8482a92718c4af74c7f98fe5942245c48b0cba12caa3ad5912b2a1044347545da61e56725d8c6310c5e0f125d7cbaf17621b7c5c0544185320a540a9542d8252) (ReplayFast.packedGroup 6 0x457cad7913b01e605a417d8d4e8fc33f343e98ecd0196009c3f081270252353c8af85c500b245c435481050432575a3f0c3ab229200f41f0801f020e040c16d8137020a060c38f92630092072c0e690350fc222323e9c3e110ce04843e9486787c23d3443387d3a636457c2e287d290cf0eac8a48fcd24261c7439e83e3004204b40978d4f22be4b4416d82dd00b2080c83f43bd9abe3f341d59149007a0f8c1f088671d9a04144778f4d242604e438f92630f6e3ed41de903508564f646a783a5071a043c43a885b00b2053426788a723aa082c990907e91df04141d59149007a0f8400a812128924f7c02d813705b6060c38f92631f6a40d4116888da5d645c49ab907e90cf357c7e683ab22920f84013913301961c3c955813d15e2459a428c3e922e50bf642882fd060222d2428c8a70616241241dc83b114e0c0c469483b85fa0bec45148399072229418e88f290730c0c18388b48fe318bc15382ab0c5a08f42db47e18042005428b93ca8fa70fb48b847cf87d641723e5c50520b91f1e6b68ca91b1e53e46ca47c383a631023cac90b29fe20fa3c3c91b12421dfe1d683ab08de115442092ef12311d8e30a851c8e67216c472830d12091c3614c92908e13178cb3a46e98da61692364c03f027a0184355d3c325e9191698784ac8c1700fc925460387d235622eac6f71851173686194c71c6914b62e686ba814f029c9f295088a4f0fac718450b93360f4cb2287ba8997166437a86a8891f196c30686e90d4910362fc865515b90fce255936e87df0a5414b9441048a12dc2ce86b687870b3c94e437b8aaa0f0a1b3c6610d550d96307851c854b233436f88ca851f1bac9154271865a0bca135c3f3083d034e15b86090312155c1388b1d0f0e0a3c38480d284b317f4b1440dd8bf21b7431d40b585a61bec05a8a43163d02d613580b50df630a406e89bf05a6096456682c11e7215845ce8ba1074a0e9ca7a832b06760dd45168b51168a29fc12d941d091e1dfa135c0b5038a0b4c15286fb074a2c1c05a8c290a8a03744df8acd05823ce45218561173a2c7c5d081871f0609ac278876317461f6c30085890a150ad63028185056a09b2135c2c1068a0cfc5168b4500fa061413582b5a80e132a152c6fb051b0be41d24267867a495206ecb9701ba2d14595809b145a02e405e8a7f09aa2e4c25d815904ce11ec06f8b8d24ce127c25a8fe484cf2e5c06e8b45165628b404d80b914fe056405e8b9309761354a968fdb1746112c2518b8d1fca5514a7689cc81bb1bec1338259159a0ad406e80b5172e0b4c3268bf10746112423c8b8d05f22e4c305826f0f0e1f0c85883ef145a12741a28ba284cf096456682b5016a2e5c169837306ea0dc458f8a7f16a206cc37d864d17e211e43e58b8d17265524314836684b302d40e240dd81ba1bec5f840dd80f20b4c06e82b5159a49d407282a505520e9c32381e2838b1bec3c640dd81ba2e7405a8f3881bb2e3405a80dd0df630a206ec1c500f2062430582d301ca51f40718647172602e45cb91bf14fe0be4aa4826d0e161f3a05ac5f70c26183c5a28b9d04ce037416c80b516d60a345668365243615845d08627036a290c58f80e903120ad412c82710efe14b4075428d851a0d9605a86fb16d50a361338428816b0374133860f173a184c5a2860d17460acc18980b52a9603a603c80e4816b099c06e80e9243602d40e2c56d159902d63bf87ef038a29fc13380dd01d2486c3068ba30c262d14159860f173a178c0c485611742189c5a181b5077230ec97780b51725071613380dd05b202e407540e981ba0b6413381c500f203a4aa38a7e81d3071403c86cf0c1a2e8c3098b4506260acc1c280dd04ce18445c68361172e057c1cb87a50f061f24293954901d22b320e2c6cf0c1a2e8c3098b4506260acc2fb826f0f021e8c0e28a7f28ca057c5cb41c58bee18345d18613168a0c4c159826f0e16208c3c387c30f0a1d9c36780dd05b2099c3078b9d0c222e342f285e30c5602e41468b1b0d02441433f8b510baa0dec20685010a0e2e5c2258b9325de26d41e491d7038a2b3490a8b1e851b18445c6860d174612745cb40dd8c262d143088b8d0c1a2e8c4df80dd0d9e0d945b5864505190d9637d80dc851b0adc040831328de1e1c3c087090f460a3406b8463172d03764df80dd16d6191430182990c262d143088b8d0c1a2e8ca3787870fc61c2413385e306ca2e4c22084b7172e118c24e86e109d5180e06e8b6b137e180c322c167172d180e3088b8d04ce2e5c23186c91fc50d9622880b1144103763098b450c2218345d182d30e1a1fc45a28b8d137e020406e87870e121f4a133c613168a18445c6860d17461904322826706ca2dac301870d85f20c1c5a8837107450d963098b4504ce26fc15b8611171a0204224860d17460c4c5cb849d0dc22c6a133c6410c86184c5a28611171a18345d18479172e2e4c3f08a7f2a921f3c91f826716d60acc1b083130e1a057c1cb42678c222e343098b450fc229fc3068ba30c822e5c24e844908f22e4c2fb87cb27aa020c51695490f8e1e543c084bb09aa183c5ce8733163e099caa094f5160d099e133808b29ea0d923f0c6410c8a1f849388b6a8fc318445c687e1017218345d18613168a183c5ce82b30626302caa5818900f249d456647e1817211e45c9860d1746)) (q (ReplayFast.packedGroup 6 0x2ace48386d711f92abe1628b90955b0eec47d4aa7929a1b544a54a7f8c560f8c1d78661268a5952538c6df0db216644a749a7870648aa4cfc8890779262e53389048b9b17344c594c7047641824c5cdf3046e38123edd0bb20ea08d4716474ba14a41ac104901a8a1322cc37188ac85c70b8c85283931f5d0b8e1c783911f39077e2e285b1217e319c63483bd05c6077c9bd85990b2a440c4d3838f114d077e171850913f2077c93d89ac83bf0ef40ef8a71113a241416b853f92961b8c49c450985c6077c158853f0b6216141de85970e960b5c16482d5133e29fc4a5894111c221342ff84f10a121f6c4058b91131529fe0ef82e30e960b5c1de8a719112299e4818a2b8dba23f2444c6df0dc224da3a5c3bd111e222444e42e383be0ef416982cf11361d2c44e86d1113e01dc0ef82cf05a6226c1de874b113a1b4444f82c7111616c485f8021002a27e444381a7063a1484abb910304122e9c17190788e9716642ca89a7110d077e29f85b1217e319c63483bd03be4dec881838f0b3216544d38887114e22c45158e270e9645ac450859f116d269e2d88c6718d24dec88183af07c64d1485f8021002a0854105852120f206bc580866124811f4ea1e825485c70f8c01087d283bf0b8c2de89a70b6242fc6338c69077a0f8c1f083ad1f8e0e4c51283a5074e0a8c1b881df0cda2d249bf4a25877a284e48389050da623f24d3c5b122d642fc1de89a71f8e0f0c1c988bd047238c24d3cba7070257cc0dd86671449222637088948fa708940ff42e38a7e16c485f83bd1f8e0e4c44783a5074e4a7452182e329b6269c444453f875e0eac941853f113a14ec29483bd0b5e29fc36988948a7f14a42d890bf18ce31a41de937b0a7e440c1c78a728b630ebc1d585450fa6284c53385990b2a16c453885550aa6244494188908b630ebc01080150756251449f88b30a764a0c2d8889b0356232c0c3824720152a8e2d7853a8a7f0ebc1d5862f0a7e4dec54ac297243929fe1d783ab12924a0c44f4a73875e0eac4809283111d29c62ca819d077a0ebc1d5893d0c5e14ec29f85af26f60a5c151894307421b6447f4a6d8aae156449f4a67875615141d787d3142629b453389450ab22442536ca130fa615141de8a6d128a251c36e893494db0ebc1d58a6d0a7529be1d783ab127a4a0c44b4a6d875e0eac94185af11362274368889e942715141d783ab1426299e2de853a94271514402862b033a1f4c010801511ba299c2cc8595246e18349bd81ab116222642ea818514262402533c7d3077a251c53389490da624d2533c7d3128e0f8c5338901099201dc2cd4a67877a1b8449a4a278c5a285632d8ebe8fa71f4c50a8545144e27e491b89aa949f240c2a388fe948f0acc6054a2b9c4e1d2ca6d4a27945608ac3e983bd0b7a27d44df838f074a289a51dc9410a922452516c3e326f608942cd49ab93564f3c48749ab8a9226aa515c54503c22852513c8ff0a9223da510c9090a92247250ac7d3142a152c2a8890e942b225c2a4889094270c3c80d47d38b2e1f4c2a289ad0b2a283c1de4a1181023a1a507ca09113a226c36e88949413153c2a889129407127443147d38b7a49ec2ca89f50a8a0ef40f087d314f648a44da8a03046e1732501c2a5117927d61d590c30a5642da4d2c9a5115127ae1d783ad13ea23cc482830f0db223844f5894e93eb0ebc1d6831d062e1b4446988e5120e27ae30e923293ab22cc4a58317120526fe1d590fb0a56441a4dac3ab20e214ac83e49ad875e008400a94830c1e148a4d5c547122526a60108015100a49ec0d349a7a2d641e411d8e308bcb0a4c2f2864a933f267c4a349a59166153445849a3911e1b7c44d499f928a1b7c48049978776450a4c5c8f712261b7c48a497787c60f8416996cb0745256646c86db11c523be023884c911b08646a742138e7a482410947cb8f9611ac229892c8f97244c22a890a88df20fc23789128f8f0f84258451f8b62473a1dec3bd07561f2c28f88ef020a16f42e296350fa61f3c1d58891225a1f1a28fc7cb077a0eac28f8227045a08bc0828d4f071a3f5c67d8f891f3200ac1e796c11bad08f60dd8f3d0479147e00a805b12b2049c3e596d705d604141de83ab0b8a58d42de88a90f8e09241268c47005622346d5851f1da9256608283bd0756353c1c68fd719f60c8401583cf12b20924126851f8a3e479a4acc3cf115123be3e583bd075623dc2e296348fa70f8c1f08021002a0e949fc8229067a0cb41a2957b035e0b3c1d382a7053a0ddc97d866d0a323afa3e5c8ef0f951f3e1678a268f971f3c82e83ab077a1f4c6c981050f9639849a194b68f9f0eac1de87d30f9e25641d288f692d7498c9e6495992b20ef23e7c3bd0f9e04144778ffd071a353c4acd4ed12b11016202948c911b0fa47b293f11c9d1f3e1de87cf111a353a3e7c3bd002a1f3c9d888ef12b30fa48da48ef87d60ef2446c105071a34f23e7c105077a0eac3e783eb0fa746341e78d928f9f0ef43e7803107d6364c85096c11cc11f3e3e783bc8f9703b408281e10fa622343e58896911b074c0e78d128f9744443e5486791a60c1c47247e1a7ce23e23e9c3eb23890ef671b83ab2292357c01e8fcd077a0f4c1ea915522da1f4c766802701961f847a6810d242604e4035948d0e3a1c844e2936507f61c4c39e92d322ce) (q (ReplayFast.packedGroup 6 0x234a1b2c3bd067a299c1de81df24720ebc1528365077a077c91c82a5100a008400a8229035d0a9601080150ace15b45d540d58d620ef40ef80d524720a941a3899f04520e0229fd0310ce640aa233c3ab228a19cc89f438183be10a41de86e1103a19cc8158381126623640c48894870315b40f042a5877a1b840ef83e300420a944cf842907020b5c40e856d0ce657cc815932903fe22bc10890748703077c21483bd103a19cc81588ad0d8e16245868896854b0ef40ef86df067a0a941c089a311660934917438180420054a4142a580420054152927b24da06ba152c3bd0dbe19bc0ef88b3154e0e041528249245d035635881df0042005406a853f0d520d2c1a6856508ce142692281ae88cf0f8c0ef86a9069a008419c8203077a14242b5846720f608248604467842e119a2b5d0312002083480545658a7e1ac40ef86a9069a00841a582f901aa0ef400a81a7174a15942c58021002a069c445856b112d162e1268b0d2015159645988a3110e22bc15f86d90bfe2c342aa88b704da51b43c288a10ece485229fc0d503090e061f18021070216cc5d3866704064e92233d0610422402a0c2c53f0779035635881850b16035423383472a11119e06a88e10dd21e340ef84291282005400f86111246159442686d1014e020476485031d8e190c7608467122915963088923075e0eac2b2864308f24a0c48a892f128e15244cb456585ae0eb41d5865125de15944978915128e11341dd913c8dd323840ef8429128222740c4902b077a24e42728f788da3213400a801f1246029c5084429875e1b4206ac1df075e03540ebc60f0ace147206ac1810042005406a81ad075e0eac2b6878d250a10a4308894703ae11e448a8a3b132e24ba0ebc94109e2248c470884d147627f206ac181100a0d1c9cd819b17ba4efc224889d00f2213415d893902ce158448a88ef128e035439a81d68b17008400a858b0dd206bc93681aa8dd3159c4d4458b8d62077c1d786c70b161b4630785248d8f54240968bba8b1706144a088b503be23842b5c18b0b1640c20c2c6b103be1aa4306834b069a06142b5893306960d3401080150c1a15ac0d7881d0b161e244438b0d2d0d15ae1d7851d0a4a15acabd41858c1a077c35180210d520d341a5865b077a005436d8959116e1e24a41889f049a061480546b1867a077c1de885b0d621b1c43488630dc21b6c435886d0c1a196c35146c7867a216c36383bc8d630cf442d83bd0d6221a4363c6e310c51ac619e885b0f8e077c1de83af075a18ac43186db10da176e0ce868f091d172e1f08611154116e67ce8f21021a3a8a2d8c3ed21810cf619e8021002a16e41d285b100b60d142ed8297052a0b3c99d81df077a0ebc1d583fd0b7e150c36390e70b95192e4568895118a236415a89388bb70ef494e83fc8b630e942d885b985a6290c19e856107c60f8401083ad07561c3451c83a729b60dd41b882050b9a134ca5088bf10de233c46488c5118612f41dd91408b630ef41a184c980ee0ff21a0c3af07562a8a19ec3a503be0f8c1d78021075613241a08345065a0cf410185b125060b3c52545b183be09dcabd881d0a2a16c44438589112d16c6586900b2002083445488af218a228a28ac89d122a250486288e084ef0ebc010801501da147413b81a68993132400a805a8a1b0ef41f1802103fe080c52185b3065e0b4c1fe44c9877a0d0c264801f07c20cac08383430676077c1de80150962065c05080a917e247cc1bb83fc832f0eac0cb822327f240ac85d90751c5a44fc918915a8993218c43580770da621b20efc5bd0b8a132458383bd0b6245ac71882390756450c01f8c6718d2077c1d2937b119a1ba446244c983be0dcc2d885c518ce31a41de8241048a2a549bd850d145a0b9c2648ba707f914361f18021044a080a1fec3fd0a1a24ec36889388a1b1b5c36e894e87fb252c4a686d3126d0fce515890483bf17141f983fd0456192c0ef85b10a42143446981890b2e23fa286c64b0b62319c1f98c6926f624141de880514cd0ff61f9864b03be072c2d883bd033a1714634937b13f224144d68a6687e72c1c32581df03962c4445389eb16360fcc3a58215041640021f9cb11002a192c45381df039627ac58d805b160e16e412388bd0a3e2404313819d0b6216141de83e30042080c28a88ff0b36061c278850d28da51643308a7f183240cc3f3890716e253ac1f989030d623a1c81588f90bf60ff42ed4515875e0eb42b385950a2a240c48292330fed2c6e0108015225127ae32581df160e2c4445381cb0b620ef41f18021002a440c10a820b0a4241e4a4181ab0406240c2ca82db13d52c463258599120a0ef45338b110b8a201228fc3af0756147a588c64b11a6077c0e58021002a494c32581df0b62165c47f81890bd12c3e0788f30961b59dc0c2818711b5192e3258b078b62171485f48ef91de245256ecb0914e3253c36d89388c9717141de8add0c962226444853e8c9729c41de85b1071e440c0ef824d04962b744028b070dc22c3416c88c50c96177c5d34b0d83be16c44868845008e3562538c5b1077a0e3c88181df049a2b745388aa7100a2c1c584c6e10daa24ea583c8b511c2165c115901912812b762d883bd0b8a31a463390bf26f60e3c8814a718db229c445b4acd8c2e107a561c44f124d2ad636d946d113d) (ReplayFast.packedGroup 6 0x77c1de83af075a1f1c91c83532466184447c84a5026102b612c860d0b0d029e12c80d50216077c1f080ad17e212cc0e480d502160054053801f04b202b45f880a907c212cc470892301063b0c157c49f127102b605680d502161f1c0ef81c9903a0ef433981df1f860e4c91740ad81aa042c0538015003e028442688e102c201f473b40a784b24e6c00f80d502160f841d683af0c2648cc0838805077a15840e484b103be005414780a3014e352ca84923908524bac05641c981aa042c1f084b104b2077c1de83ab17e211e41f9892f1246245449c89470776127c89f40a781aa042c00a805b044609641478275100a0ef400f83e1075a0ebc30992330ac212c40ef80a71a9602b41f9801f02160f8408388f31272051444140ad8706035408583e104b212c49cd8449100a1514166825d0c56077c1de8021003649b42b0925903920abc056834b07e71b842338927121a0eec49a434b909a245444e88cd02c206cc1259234851f2eec9fc8bdc84b30ef412c888904b203541a5828f07790d2e12c834b0a1e14221a5c1d704b30cf41de890307e60cf4481858b0696067451386150c3223fc12c85550a8e29ca287c58b01aa042c1de8015003e15ac2878259015218d430b841918be289a2c5c3bd067a0d961b2933c86970cf42c583bd0696262a2c5c3bd06962222214c8f30852220a1a5c545077a0d2c12c825d0c32289c1b2825d0c32289c19e8ab3077915ae19e83bd04ba18645138ab304ba1864513836484b30354085833d077a005400f83ab04b202a405086170cbe143c20c856b06ca161e316865b033a3afa2b5c8fb11fa115436b8c5f18c22854483450f81aa042c00a801f0152185c19e81df077a1a8c32d83651565096606a833d03be0eb428488d3057217fc28786a905f209644058781283e4a0447c4259857251cc224842111f20964227883d29fe23ea287c3bd067a03540ce8ab30cb618b408583e11d7e185c2574509877a0ebc1d685090c2e109421383650c5a196c0ce92728a13035408581df07c2005400f85090d52016c19b8107032d142606a810b267d10a617f8b0e8697035419e83bd051e240a19cc68f1d610a3e08583e1002a007c1b289370c5a196c0ce8ebf0c2e186425780a91242237c24f813181063b0a06ac3bd075e0eb406a828f026222241b2862d0ad5075e44483bc83ab0ebc9724185875e075a098c131051e0b8c1de4131830a1ac409881df075e008400a8bab0c1e0a9428e41858a1e10a2098c0d50d6206140ea950902622eea0eac185051e1ac40ef83bd11120ef41a5861924ae0d920c2c1df067207542c381850a12252a0c2c1d50b0e0ef40c2828e8b0f0ef414781d501aa0d9431683af075a15ae0ce868f05c50d961b2893b0db224da1b2c6e30db625320eac28f03be0ef40ea860d06ca143c247878d112a1b6c44f450f8c5603541d783ad033a1a3a1b2c1d50c1a1ac406a833909fe0a3c0ef83bd04da17bc60d86a5069a2c32136c60d0c560ebc1d6868f1d7e123c33089590312406c17d88eb0db623d20eac33909fe0a3c1de836511c20acc30489150852227428a81890aae15844a381b509e2143c3f6870b0ed209b41c781d4885310a406a436586ca0ce2214c3e10ad50ce614780d503be0ef421483388a7f15a40764429875e0e04b03840792661b8c49f4381875e0eb4315842912661b6c2ed894286730a3c1de833912821b84499433981aa077c1f083af070214920c2c6df03090a3e06a81df07c20ebc19c828f0a4a18541c0c61b09590a3e19c80d50d620cf41de83af075a0eac47f819d06ca241425588fd11f20e0444792850f1224044818a4f0dae1184483862d28da1a3c45e8407036e234ca3988090fde1fec2ce8f3d051d0e0619e88ff06ca24140ef881d033a0ce406a86b1075e0eb41c0834d0a7e1a3c5868c1c87030cf435880d506ca241425588f90c0e23f419c849b080e234c0c48587120611842aa83808b0f0ce419e8365120a1ac447e840711a6062480d81df0c1a1a9433088e500b220ea203c33d03be0ef430c95090d4a240c32d86d7120d0d960ef850886731ac40108339002a0d945d582f9067a23fc06a81df07c2207429f88d3035e18241a68407120615ae3c68611095914fe1a58347120a16244534365867a0ce447f81df06ca2414284c5871039101e47f8181075e008400a83ab11a606b4a9892850f0a24043f5854709e2143a1b2c33901aa126c358833d095623f447c833d11fe0604010801506ca101c48192372c61101e303833d03be0ef436b8461120e196c1a086a5120218642a388d30703101ca394365867a23fc303818103be0ef42a2836512061b5c2308907080e196ca3986a50c32234a1b2c54511fe181c0c08021002a1e242b081ad120223dc5ee84f108be01e428793d708110ce606a833d03be0ef41d7833906ca185435288fd0a3a196c48386d70ace240a1b2c33d120a077c1de83650ace299a1b2c3e1075e488425643398d6204cc06ac6b1067a077c010801501aa0d9448286a906960d3419c8509034d0ce61f1833d06ca24140ef86a9067200841a68203114e0d2c4698ba511fe062c2b54365867a077c1de8365070203b447f85cf0ce620721c0c3bd03be0d9429f9239067a162c21488ff0ada223c0c481870701162e19e856594ce0ef21c0c8a7068e)))) (q (q (ReplayFast.packedGroup 6 0xdae10595fe80bb0dac02e449f875a321a233c21f18e10ade15b928688bb0f548ec44298c3e47321fec31716590fce24395c0854b033415243a38aa62aba1c0c6d313cd0d2e01995a2867318342ea430786ee57d2057c66f015d01ee3ad807a859b17b4b4942c1804e44ea15ac02925e50a9601793ba83bf043497f41d7ad3a567a05ac11d2b1d02be0ef83bd016a0ff405783e300420e940eb850d2812080a0ebc1df015e0ef405a83fd07864a7416383a505f20ac414b83771a56075c2d782a5113622cc46588df128a283c15a41d7877a02d41fe80af06ee4a7414b8d2b074a0be416382b103be0f0c1d783ab2812150c0eb82a58dba2254325854f1269077e05783bd016a13220ebc8f11166232c0f482cc838b2c3444b888b0316221a09fc1df123502d605780d5027e10c405a413f815e0b4c09f929d04da067431580af01aa029c1f183e1069e238c30882c1149104fe05782d304da0354053813f17e2071209fc0af05a603540eb813f253a213a0ebc26d05a6029c30881c5a53a0d3a09fc0af05a6290c136819d0c56035461481c51d7e15142b0897705f2075c09f929d1285075e94e889e827f0adc023845d036606d446440af81aa02b405383af075a241c05788d3054a09b40eb833911fe240441e82b706960ed42a488f90c2248cc3c688e5111e0c1c0da813e869702b447b433d828230f2152c0ad0ac902be0568565015a0cf4053826d015e0a9447f433d815a23dc056885b07c20ce4936883d111e011c47e84b10946058c678433984da23fc0538bf1054b0a9447c40d3808e034a194c3ad0c22109a0cfc5690b2e067c07642cd9166237c01080151136069c12392a085830b1c1b88329074508161f183e1054e0dc452440d5877a035435783fc81ab09b4160894101aa0b4c35780a707c20eac48a83b5040a248c2b0856d17e22f9449c8947113a23bc49784cf09720eec6b242c184da0ef43698933077a1b4c06a82d30d5e18941f083ab059a243448d8bf10c222f944228c29038a249c2678561112a02c449a804705820eec0da8b43179235943f986b50f210b361de86d3067a029a06ac6af01aa0ef2152c3b511ed02b61de8385015a1abc06a428392460ed44a040ad877a02b444440db8abe0d02056c26d015a24e4056894f03ae251c4a080a7075e0eb4141856d113a24541da892317e21844426923302ce036c4794283815a2454102c8051282029c0108015076a248c308878d035a14520ebc5610681036e0da862706ba096c5f8884d057a011c0eb88e1273611d449780b123d6036a0ebc54b036a0bec22e40af8c220a0c40240ad877a0ebc1d586e1015a075c057886315ba16d45d3826d126a177c33389330f1a23ac44a833906020aec0da854b121a08145f88845008e117446c8283859a027c14082a5050502be0eb834b015d0d3e48b8943076a24921a5c3bd0dc2029c1d58add118a44c4493834b077a2b7444a8339057606cc12585450ac2159c49a8933121a08141dd8bf10a5e21143f987692a6d02be0eb83bd0dc22b74462887d069e22540578339870224cc136c26d067102be12583bd15ba0ebc1d685450ac224d44868627040a2fc43088845246602bc02388eb04b61d821c0c4ff112a008400a8805068206b446c8a8112690d3e1de86e1014e0d2e93d856d252a24cc308891b067b0ed44864339a4f6159c4d6426d8b2e061212cc8af076a22aa0e4c8c7076a23020cbc87f076a21e2098c3af075624449428890815b0ef437080ad026222240cb8bf1040a24320cbc07902160ef41d78015075a007c050939701464e6c224847515ba211494f89272466158415e8161112a18a405888eb126a06d406b825b06ba47aa098c10b002a007c09881d7100a0722098c10b077a005400f80a9100a2222056c1d7015a065c2a2813102161f1c2e58319077a0e142b0856d0ace09643398671094a235c48f8893123a0acca9984f1031257dc3c24259802a0eac7678eb519760d4c1ac96a1044600f416d8ee51d363a9c9ab8da4840b029c48d856703bf0ed44994197815a1794098810b0f8e172c18c83bd0dc20e1451a8eb51dc60d4c31580a7077a0ebc1d68add2466183c49985010a0a3b949bf8e8a8263042c14740ad821602b414781d681e30eb430f8426815b042c1de86e11112172c041c8d90106246a053c3bd067a029c05680d595ba284a056c0f1015a029c12c862b01aa042c19e81df077a0f8c1f083af004200541d6860d026212bc0cb8bf1164e067475f868f0cc2016c3c48185035a08c41028305070209b455a4305920e2394469883d11f60c140b1807d0972175a0cbc13101e202b412c862b01aa042c19e83e1075e0eb425788fd11b22fc41888845033a01f419c413184b2183407880ad01aa042c19e81df07c61aa435189990cc2065c1a740f1815a096406a810b002a007c1a540ad81aa042c0ef8015015a03c4354834900b503c605682590c26097431580d502160f841d783ad0d1e473425740ad814e0ef40568b09077a029c53880ad814e0cf451240a784b20354085833d03be0ef41f083af075a007c1d580ad014e24140988613100a48cc08388e511fa12c425184671e8603c42b0887511ee24048988aac8263096406a810b002a007c098834b815207265f880a082630cf405680a711a6241412c80d50216) (ReplayFast.packedGroup 6 0x519417c83132a8a235218ac90d013623dc06b89130dc60ef43758915030e03a415f83ab0cbe1f2c06e88090f26202c3f48021002a006c00f831510ba128c18c86d686b7008400a801b003e05940af885d10ee0c5604c80b924ea2244126824b115222fc92c84f703ce0b7c47340e99226245447b82bf121a1b8c1f08909095a118c24e8b991016204c3df87e90fc60c540af838d10ee476c2a5840b08fa03a218ac91308c624341d683ab09d612dc403847d1fb1061e48988f7121a1b8c1de86eb122a0f8441f846f02ce061c48484ad090a12747ec418791ee243448986e3077a1bac48a83af075a061c189830111aa239c30f9232830f2434237891311ee1b8c1de86eb122a17e441f85d5102a48fc408876702ce0afc1d783ad28c247b41cb8877117e0d7495e925911ce3e6c91981f70c36061a06bc19d11ee24341d789170db60d8c1de835b12261bf415f831506ce20fc237836f02ce185c1cb80d70f4a524c40686850c7e17542a285fb0a3a243a1b3c90d122e1b6c1de83e1075e008400a83ad0036007c1d5836712121b8432f885d099e242c0b284b9011630243444367857e0d8c36d8021002a006c00f8b99182a202440a885d252e48fca34815f10ee06f447386592a2a22fc25b8c56862b243448b835b12260afc36d819d07c20eb41d5838d07020fbc4848463173220243e283151736235417d88e7037a134c43b88070fca242a18ac2f907c2008400a801b003e21742578311062a0bfc46a88a911ce18642cc836687df0be401080150036007c370954510ba0c4446a438192260afc48689170db60ebc0108015075a006c00f883f08de0dbc30b80d7292617d433088e705f60bfc46a86d910b9035e48b890d075a0314212890b00f212e4058842f01ad0dbe41f8913122e2434484848526ce0314404890b0f8a12e40588b9e86b71b6c1de8021002a006c00f86f5122a0b6417c831706320c4c18088a910ba23544738399277e2f74448883f013e092c48488bf13ee13dc43b42d98db60ef437a8915051220bc91f88290fd2195401080150036007c8ed890906b651ac0b2815f02ce217443b883f08f60b6405c929a86b70aec15e8891107e15b4ac04289aa460e0425b84b910ee175c48541318042005400d801f02ca059c42e93bf107d026e04d86f9002a0e941a2834300b5026e48a80af0de6245405786cf121a0f8400a89170caa026c4488131099e242c25c828912221bec4898a090f9617e431b8809252e162c1b795212a2a22fc43b835b11ce0fbc5ea839f06f70cac02d42898262245405786fb122e243448584b9122a195405786cf12261f2c161851f01ba22fc404836d2c8504c648a89170caa02bc367890d018a112409889110df6244c161851f01ba22fc404836d252e1aec1c084b70bae21da098c915015e1bec0628449122a245c32a80af0d9e243401080150036007c4898a090bf218dc404880b252e1fa42c58381117e21dca8385d707de0e7c25b82f92a2a1034473832d10b9026e48a89170caa02bc367890d03960b3c0ce86fb0262244c2fc8289018a112404d8809252e162c1c088bf0d0621da04dca0d0baa235441f80bd01350a2648985f9015e1b3c3e5890b09720dec415880d0f92037431b8a0d0baa0a244d588d5107e52bca89809d12110dee32a80af0d9e162c1b786b7117e21dc2ce8f9a86df0dbc25f9520830f244c448890f0aaa008400a81ab1152061c1bd8521117e147c2b7444f815e1b3c2fc83af075a20a441587e9101a18ec22789090c36107c910849b0b0a19ea234c5970c51113e22784690f291fae49087e792260ed449f47c7907e0ed442347918c2a186446d478d869249823c3c30f11491e1631895ec8eff23fc36d894288c31b842308a0d0c7617f446b4525875e165429246d9813e1b623b4c8e3013e24923b0c2190ac51186224846088c711242318461899253fc2308ac28e9717242e286a88e7323ec25c89068e6b0eb456646e98c1a289a370c0990c2e1b6236fc617144d1b661d684ab084d020e0418862865f19841b8832f05e104061ba80b902011b5e1f586808da3431c86c852b21b9076616181b50a9e2c640ec46c7a1721ad61f590da8d6312dc25c85d7125519ce1118d3e8ce3362c6a486791af518a60d186288cb716149fe45db8bfe176a286c50d113919464a088db062623fa325d53124922e62314c3af147d189e0fb93d28c130ebc1d6825d12a517be29788668bcb0fa48a845d187d2356a217c0b10e621ce43e28815085e17442ea44b385320aa40f14463899212cc2348463126d12ce22488450966212a225c5e51086112c42045e58bca112c22b891a8bcb249c2318918818b0f841d683ab087e110c06284d28bb70ae44ce8a0c8baf0eb41d580c5088d1756162863a8b9f0b1415e890288a318142fc88de8897114422588448b6b09041bc8b008b6726ac53789110aa625122c5c59f28f5161e48182df11e115ae0f48a4085bf195c1ae830105bd159615f839b0f4a203431c85f90bf625022afc1bb1e7a09122a5c0ad075a0eac06295bd088d02b605680af1209035605780d5129d12ee25d89308a5f0c4c18088d08a2b0aa414b80ea8a1f0d7418083948a1b222c189888e810f009c04342cd89120b32284c3e5256908161bb8204899311243c344b388c21dfa252c02b14f1)) (q (ReplayFast.packedGroup 6 0x1824470830f062222d402c886a83ef0bec17e846911c1068604d819d03360ef4375894b12720afc06e8815247e202c3c088090f2618b41d783ad0756061c4a083b512460684470861f246617d447986530d7e1b040a782f905fe5514435809f050210940ecc2992485053e1ae82e1072e03bc0af81671106053c42641a1857e0ef43758b6f116a0684a988691031201e444e81d9072e0d7c1ae88cd012e23ca0ecc167105a21320d0c7ef075e0eac1c682fb11e6025c466824b113a4a144a381b728f208e419040e9833a026c07489050dbe0a1c3f040e991fa026c481846b010619bc2fc86dd034223fc0c3948110161e043f481d911ca03a4a9e828b03ee229a0ecc8ff076a23e436e83af075a48cc30f88d3057255040ec95310a0e128434041d991a60c7c453805910b5068647e86dd0bf219bc235862d075e0eb406d89010a9a18dc40587810fd20a2433392330c12186c46988f905721274619885b05b254c434082170575020e0ce862d01360f841d783ad0756020c47e890308d6068406d89010a9a0a1c05689050d9e17e431b880b0f021fa414486672466182430d88d311f212b415c849d1866216c16c95310d0206042c2853f111e43241e781d885b30c7415dc059114d0a2648285f9015a1b3c4728289051611a417e428b8cae476caa688f90936128c078809f10b50a26472865711a617bc32d88d311ca0ebc2f794112a6223e40c093608343020c47e809b120611ac0ce88ff030e0ed447c86df015a1b3c2e0948110161fa414588fd08d606741da88f90dbe02b4367948110261f8c40587e90f02241407481a105124dda145c19d0dbe02b43678905120617ec47e83af075a187c91988e52a7a229c0fb954d1872128c1a3885a83ef016439941a1833a1b7c05686cf120a23f41f083ab11a603a4333837d26ee068417c831f2662216c07f887509a2057432f883c83430ae4aa088a72a6230e428383350d02128c42d40e991a623942f786572a62141c9fe409783ee4962041c19d01360ebc1d6819b077a1bac04b893712720afc2fc80830b82061c4998639076a202c40a891b0f0248fc28788eb2466187c46c831323e255043198895115a23140dd9610810724dc1de86eb127217e415f819d0c5a036c49a854d034218e448d880b102a1e0491f850f11d6199c1be860911b20c4ca99946f072a020c42283610de221f204bc09b033a066c1de86eb01d2057c14588810a961f2c04b80db0b9225141d783ab0b82171c910847d0da1025e145809b033a066c1de86eb01d2057c440854b125a1f2c0b3884b0172059443483ab012e24fc04c92751136155c2e48341128a0eec866428b813606740cd83bd05160ebc15d85c90b8e488215dc09b030e172404d83ab219a0f3c69b41878a8a15640c3428b813606740cd82bf01ba204c3f1846b01d2057c1de86eb07c20eb41d584ad051611f42a58807110621e425b849d09d10a2e2e483ab07d258ca121c3af0b922ada04bc3e1013606740cd83bd0dd612b4074816702be059431683af075a0eac0cb854b08fa025c31085f50d7e1724b1984db21ad025e04d8243076a1f1c04b88648487217c4208097812e55ca0cdc889144e1b7c30a8407076a246c371892081d3067404d80e9126e0afc0cd80db126a15340d0891b08c617f431e8815247e090c44482878c2a289a121c3bd050e0e6c37582f906be0d7449c88c511d60c5c31388ac834324dc15f83af075a1b7c30d8889127248cc2fc88eb0c72497c287419b926e0afc0ce8933076a17ec2a9891b0dbe22242b2863905160d841af880910fa23143f7854b0a3e249c121893481d3067407488890dc6289c30b86150fd503a61de86eb01d20aec15f85cf0566226c4a5884b11be04c4478865706020a1c3d187e923b624844e6819b034222cca9e893e826318b41d783ad0cce48cc304861f0fd503a61de86eb01d20a1c8e9839b05f20d7c1ae8131119a21bc45d83190cce0bcc42a413181360ef437580e9050e0e6c1af835d0262037440987e308d6474c95e828926ee21cc2a58c5709063e82144c4b709d904c617c89d51196189c47840e9813603a404d81310a8a29b40c3c3410b6504c61de85c91f4d03a61de87a5101a03743b283ab01b6251407481310ba6226c2b48fa682630f3c2e48fd281d30eac1e68f9e81bb0ef4375846b299a037431f89410a9a036c4a3409b921a026c47b80e90262244c37182bf077a06f40c386eb122a0a2416c87a5101a037422494ff0f950b6601080150036007c287828723a6239c17c831910ee199c179885c8513245447b8913057e1b8c01080150036007c0b2815f10ba21dc1c1854b01721f2c06e8815247e143c36588e6837b23dc486813112261b8c1de82bf0042005400d801f0dfa0a240b2815f02ce217443b883f173606f446a846111ce497c3d44289922e0d8c48689130dc60ef415f819d075e0eb41cd87a5101a2e64484828905b218c43448c3885b31e8494b87a5101a244c48587cb097214b431d428987de0e02098c8f7062a245c36d836305b20ef417c86f5122a0a2418b8313105e22a446a923f073204c444882bb07350c560ce831481d3067404d80d701d20c5637786e9015903a604d80d711ee24341d589130dc60afc1de86eb122a061c074865f0f96037440488150f2648fc1ad831510ee) (q (ReplayFast.packedGroup 6 0xcfcb6987cf038a1482074c0150b8a17241de80d506ca039e3a58b3f068a016a06ec3af075a067406dc68f074902be41b859f109102761d783ab0a8a29b44d585b314de4a0c2a9889a8133026449d84bb1109026604c887d097221ea04cc4bd097e249a04bc945129a232c459856b11e1020e1f4917a8103026c1d9809b0762247203fc7c7108101de1f0818880bb026c0ce805d06ee1bcc8f980af00fe036c1438947109a252c2a6847100ee2384163929c80ef1bcc1bb91f3015e0674143884d00ee0f8c1d78021075a17fca39880b0f0202043339233174e186c0ff892327a60be415b408180ee1bcc05788b510720f0c926889c80ff017437980af06ee47cc03b809b00fe22d4426894b12820b141d183b50bf6202c491878101022384146953e810301dc00a950300b501fe02e86f306ee47cc03b819d01360f8c010946d144e1b7c0ff85f70c321fac197818701e201fc1da84650f8e1e444579473058a0204181927c80ff235c48e88ab1082062c181880280bb03a40a7807f06260c0402e88df026223c202ec09b029e03a403f831306020c6404c831701060e341c3838b05f206740cd83bd0dd60ebc1d5809d0a5e228c12c866706fa47541798097101203bc43888b90fde1d24125805d0a1a4a1446e854d036e03743fd819f0ca103762ce8c35028e1b3204ec5f9013606740cd83bd0c5a0ebc1d683ab01ba061c31c88090f8a027430f809f2a8a17d421282810d7e076206ec62d0c12199c0d081a3114902762fc809b033a066c1d683ab027e061c078866705e6065c04e83b5093a2794aa484b7100e24a204ec0591155026631683af075a215c42c86672466182430f828a80ff053c04d819d01d2066c1de86eb00fe114404c80e7057e027443188d901ba28d407f81f710160b620fbc3e10f021fa4523826f0cfa141c03c89330313186c55040ff946a0afc0ce862d075e0eb432986570bea23ac30d8187126618e4ae686910316205408d88ad247e0e5c04b835f1189037615f8243185a21f42a5892708b203fc506409d81d2026c0a7807f0132039c15f819d033611ac06e88130fc6027415d8856813b026c0ce80e90336053c03f809901ce0afc06e8815247e202c3c083e1077a1bac2288a4704de060403c81890946127442f8aa10c36061c432851116de141c42993fd0cae216404b885506be027471188328313037407fc1f71015039e1f0819d03360ef437584b1075624dc43488df02ca128c1598243185a0e5c440835f0a96232c496851f24b225141dd8b89221502660a7807f08a2026c0ce80e9033618b41d783ad01ce0a2449b88df05660264478923306fa186c49f80ff03121e943c18b6f05c103fe49f837d0cce026c0ce80e903360ef43758083004200541b0835f0712220446580ff05e64af428f809723923e6c2b781af23f506261cb809d02be212c378888081330d7416f893f01320624a9e82e180b222ca0c4c82110461e0c91f8a47013a06040c4884b1c46226a04cc2b300f20264aa5884b0f021e8c04e42df86ba0ef40ce83af075a186c2fa81a10302291c3c0870b0f46208c04e954d1096126c04c84268513053c03f845101360674074819b057e0a2412c82d98c760f5ca0a4289901603a40a7809b07d21fa40ce819b0dad096646c88df057e0372073c09b01d2053c03f83b108a2026c0ce819b077a1bac31689210992235c15f863b10161e043f48a470302039c2e385c901d90686abb85c321cd039e22883af075a188448e85f50a0e194c33e407f829e026c0ce80e90336020c0d0807f01ce04fc16c892109920afc2fc863b1012202c40a87930fd248fc12c80f10cce0a2216cc09b0fce17f422f82bf0c76202440588150f261fa491f825923b603c4329828986660bcc0cb815f28c9096632b82df0cfa083402c825881e323a41da88ec81cf0ef431683af075a187c04f92330bea03c421286530d821af424d844901ce0afc61740e7813e03c424d861f0042005449b88f1127e0d74300867f1036208c3c9923f0b0e079c04e884b255a27341a38bab11664e9412488ca813b173c5f3407f8342053c04d819d01d2066c1de86eb07c212c403f893710d204c447887e7127e0594251835d12421804aa6809d1046212c91f85cf072d01fe1f0809b033a03a40cd83bd0dd612c40d0814f0c5a0afc2fc81870c72202c40988150fd21f8c91f80e70512187c03f828a8513067431683af075a48cc2fa8653051101fe04d8015003e118c24280a3146a0b6476b884500fe246a073c5f9057e0f84258809b075e0eb4165809d051630b40cb8463146a02e42a5867f08fa194c88a93a701cd0b6623582bb82ca128c277428b90be0ed4432409d813a03c2144c28911d62114431835d08e230aa144c5f9057e11ac06e880b0fd219fc251885910660d740b3945e84871e8c0fbc7e90dad0686074809b033a066c30e82430779053e04d819d01d2066c1de86eb010618b44a58939057e11ac06e88091022202c40a87930f7a1e0491f81a101b6251c2a681f7051223cc1ae839702be059c441884d0706152c49783bb0516238430486530d7e053a145d5310d22060403c8e23113a07341ef4289877a1bac31683af075a199c91986090bee186c47089230d220adc03c884d105a2274126824b116a025c46641f78dd618b40fb88f30cce) (ReplayFast.packedGroup 6 0xf6c1e68d6281ab0c6460b404780ee025c05683e1095a02bc03f80ff01b20ebc01080150756171c2e0809b0a761f84141813f01ce059c0c48fe701aa127448e8893008e362c3388bab222102be03f80ff00ee025c06c83e1075e0eac94280af095a026c3f0813f02ce039c0c48fd3015e036403b809b012e04fc1d580ff07c212b403f87e102ce0ebc94280e703120f3c67a418981b201dc04d828307560f6c1e68a21093a358a073c0d9123e0ed449e40af875e0eac942807f01fe01dc04b805d062a0364911844908ea026c05783cd01ba039c4a38901126a1f3449540e781360f3403f8077012e036451d8549126623fc3e6892881bb250c2a48948815f025c02e831501fe488c23a809b075e0eac942807f015e241c4a4893112760eec0b38fd2815f01dc02e819d0c56184475f865301fe488c23a8449075e0eac942807f012e02b436780af120224d4495836302ce12e435d87df09d902be03b8097015a01741f0831501fe488c23a84cf0b82026c1d580af01323e6c06e91870b3e230c25c88c481bb03fc04b805d062a0f3c1dd8197118502be1d59181079e360a03fc0ff00ee025c056805d062a03641f083af0756170404d853b01ba01fcac09223108a213c423884908ea152426788430776062203fc0af01ba03fc1d783ab00ee025c05685c10a76026c02e831501b20f841a7807f22ee4abc23c81bb099e07240cb83cd1ad6039c6b2419787c2133c1d783ab0a7636346c180e78b3e053c04c40af81ba03fc1d783ab00ee025c05685c10a76026c02e83150c56067406c83cf07b645dc95791870c8206ec0579581050619141a7813f039245ec2cf849d123d02be057884e81bb03fc04d809700ba0c541f083ab01ce45dc1e783db01ba560423a8845109e210c26781898972460207fc077012e172405640e78756026c8bb83af075601dc04b80ad0b8214ec04d805d01ba560423a8835109248ec42140dd875e0eac03b8097015a170429d809b00ba0c5406c83e1069e01fc09f8479099e036c1da89191126247c1dd84b90aae460206dc3ab112e24a449e83bb097215448c040d981b2159c02e40d981e201dc04b80ad075e01743208ab681a7148484c955d1b15025e069809681ab035449182af10d5035651a8a0310bd034e218805c812f01dc06a86fb00b9020e14c930880ef01dc02e40819fbe032c76d407d875e1d8a03bc3af075a18ac03b86f7033a036c03b86f70672020c00a80e680ef0c5404084490dea0ef403e81890c560ebc00a83ad033a1e24136868f013601dc1fd8bf108ea0ca403c80971276241c4a1884f113e059c06989590ed21e3402d409787c2133c312809711d623f44938845112a096c1b48047057a02c406c87310f1606cc0da88c50a3e24d204bc3ab0efe1b6c447883d11f61ce42ab80471b0635942b083bb1201020637a83bd00fa183431583af075a1934149868f0e6a09b403bc077013501f637a860d00fa19242b383ad075601f4306864d0532110c16b939b2546020c3548021002a06b404084ab00b2112c04d81c501b9020600a83ad003e0284212933e80fb020c354848f03120f843c4826d00fa025c04084af17e211d41f0801f020e133c0a68099011603fc182885a810312ac040409781061aa41f0802117ba301404b931a80fb020c04d826d0f121aa444a813f12662fc421484ab108a2364431819700fa034a0a7c6b11269020e2e38083004200541d5862b0312026c2e2819d0b3216543c48339100a4deca4181c5029e40741e685208313097c330818883430fac7fb419b8232043c736419790c621140b088fc8317043c73841898c56183475f418786860e920a7c83b11ca1e1c46840ff81fe215c17f88d081ff0c4417d8858817b0fac7554077827e01dc3f0409780ba02f41368096817b0d3425584ca812f0174306819d144e020606a83bd01360d3c09f86db0fc20d141d240778db60d3a02ec3af0102020c02e86150b2a172428e405d81fe020c040805d07c20ebc00a83ad003e0eac04b85c90b8e1bf4076922103aa55ec242847d05a202f4a5083752ba24b64054832b00ed051e09396a080ef0eb400f83ab020201dca448b0a812f020c2e380968263082c84040978102067c1d783ab250a15a407f844901061b3c02e809b07c60f840108015075a007c0ea853f0a3a48840c085df0dfa121423e82d1017a4bec90f80e329424b640dd8079015209c417c81ff012e58dc2ed88a3117207a446840ff81061724078c09b075645da074c5c70b9209da06ecd07079e40da04ec2dd2ae1020e040805d01aa18541d785950a3a15a4292819d077a0d9404e80dd05360a9c1d08343010502763548b3f01070cfcabd4081810601740108015033a02041de80d506ca027406e862f05360a9c155856f074207741a1833f035d037602e83bd06ca03541d783ad01b5027602e8081077a0d9406a8083013602741d580e901b902060ce808301360274040805d07c60f841d78021002a0eac2e491770832105c07492730d0e1bf4ac882050cda099c196839f059e4eb42908059038903a663783cf17ad020e04d809d0102017404183cf01d235ec07885c707da362a078c0e917ae06741d783ad077a03541b286170bea03c434683a48107026c04e805d01d20eac04140f180420eb41de80d506ca185c3548b3f084e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3e1238b14860b12442bd81b2855f0abc6684301823a0e349a042ff855a0a9c0a584d685fb579c0b442f38196368a173c1391cdd0b8624392c5038a15ec097932b28a50b7e39e940a85b30e340ef42d7874a2d8c168c27f020a0e4461c42cb9bf6383c7dc8e5a858b164c63f42c3855a0a9c0a595fa857f15cc93942bd8d3648b215dc6a102664be213ec2c704f90ae61f59074856f00fc75742af9a7e516c68c429980da0a3675d81c08517481411c96a683db08dc0f642898e424b4c5a6428780524d62141c02b0062341a12cc259235509fe1c68d4684ef5acc7a34271a42604e4136d3c30169099e08e8111199d097e1a59317059654ba12dc10f25b5096609b813928963d8a121c38d023256c200ac0150915086e00a9310840b0054a2e40b3802a02ca0ffc015259902fe00a80be818f00540634149802a05220dcc015037102de00a80b68123005404841f9802a404a0fbc015088907c600a96ba833300540cc41eb802a4e2a0eec015081d076600a92e083ab0054a1941c9802a4afa0e3c0150cb9071600a8706838300549ee41bd802a50aa0ddc01523fd06de00a92b8836b005495941b3802a0f9a011c0150045068e10b8702833f2d24abe419786d62bb4b0c8c3c8313083c9614185846a03ea0add5912b261a1c93984ae81f70b740a093990e3a1cf4904815b01f5057e14295092552105c242415b801607aa0a7c37f251e091209fd3f5040503fe1f48cea81e31d0c0f840d58a06073c06a40e98cd60bd2073c36b18790376395808881b7044c78140d9adca3e9206bc20d0ac503562c6818f0626095a062c5e3093102be24280af0905030e7df83eb1fa902e611b81cd04121daa058d6ab02be056c0ab8962815f186c98e40ad825e513c24680a7802a01b401993df02063aec0a99441017202fc0619397014207e413f409b9d1a026c85d84031d4d026e1ff84011d45023e047809b16fa114c5bb409b88d611645ba408f96ce2d8c22a8b608113023c001808881330d24a594097802a42d203ec0150382071c011405d9b1a073c6884047802a0f9c98192c5085900861f5900a803f44b487481d303a2404200dc01b2016086480d401b843636b200ac047014e0f8c1d783ab012e15142e385c1103a14ec00a80af039616cc0cf80ed134a006c4fa820d136a29ec96f401b808e029c2e380970a8a00541d783ab0b8214ec05781cb0b6603b40c0819f134a48840ea807d0d9e24d44a3894511ba247c15c831d0c95005604b8545075e0eac02380a70b8214ec2e386fb062a061405680150aae154449e4015808e029c37d8315015a171c0c2881d0b82025c00d8021003e15244fa8015112e0be410c8399115d007e02380a70dea0f8c1f086fb062a0674315801b0042184c75f866d0136171c0c280970a8a0ebc1d585c10a76207444c893d0b1222c41988398802b011c05386f507c60f8437d8315033a18ac3098ebf0cda170404b8015137e0ccc198805a8037025c02380a70df6171c0c28315015a007c04d862b033a0c4c159801b01323afc2a4864100ba225a04dc047014e171c0c286f5012e15141d783ab0b8214ec51d89468043011c05386fb062a02b42e38185012e15141d783ab0b8214ec46d854911b9006e04b8047014e1bec2e38185062a02b400f82b30035007e2a28a730a9223fa00dc605008e029c37d8315012e15141d783ab0b8214ec05685c7030a037432a86f507c60f84336881d0d9e008400a801b003e02642a489f5137e24cc47f82e701aa26d44ec820d066a22ba04cc605008e029c37d8315012e15141d783ab0b8214ec05685c7030a037440e893514e624f4a8e8503148d017602380a70df60c5404b8545075e0eac2e0853b015a171c0c280dd01360314911805d22a6453489e80990a56053a057c0af012e02c42ac8a09128902c644d854d113102be04b8545008e029c36783ab1122244c50482c30aaa2444487851f06824da445f89170b3a16ec1b6807d03aa245446a865528e220ac227880d08922832056c0d70379025e02380a70b92025c0ce8047014e0ebc1d683ab18d2450c6ac90bf007a171c2e0881d22d638c411c92050b4a1c8c357877d264a440c34480ad29ce095410b820d070a148483c80d70dfa331c86986411d7d02b602380a7004200540e5912d045203a40d5409f8266545a04dc3e1018a133a04bc047014e01fe2e48fc680ef3ee47c6405d80ba117c229891880bb249c226891a808f01dc04b80ad075e0eac02e80ff00fe03240578047016211d404d85c10a76036404f8927112a499449a40d987562274477892f2476251a058c0ff01e1027e07380b100ee0f8c1f0809700ba0c540ce862b008e184475f866d015e01fc07f80ad075e0eac23a809b0b8214ec04f80d901b60ccc5ee40d98756227c49892651291027e023805d0136039c05883fb015e03fc04b831501b2008400a809f035a036c44f8943218a1da206dc021015e005406c81ad01fe0ebc1d58077012e02b402e80470b8214ec1f0831508ea133c04d80db027e223c86288d2827f03fc01080af002a03640d68077012e02b42e3807f02ce47ea058c19d00ba18ac02386111d7e194c03f8077012e0c541f083ad0962172c42d886d1a96107c03c82bd10c2112405884b917c5039e03f80ff00ee0f841d5810b0946058c258809b1fce) (ReplayFast.packedGroup 6 0x2ba204fc70507ca027a328c21f29d519360ba82091909192e5468afe8c67074c3194645847208d484f46419bc202e46fa454f8a9e08e411a909a8c7f18fc06880cf1d0518fe76e80cb1fc118f6716907522ae43fc0c28f428c770b745714639987a39dc1b582eb1f5d18deabe84ac897b12f49c84633804e3102316c6b308d118a67d782151ef1189ea76857d03b205dc10f9563027d14ce299935d294611020b9c1730d4918966e28c3d06d63702310c22719290b965b88096844b08ec9d981752db1010e1138042840715dc1128acb05ca0072021c5770032010c10193a12ac918562bb82270b35184e5809229036e0de49c0460987d235f2300c20f2abd17fe16e80f18272322438e93bd0012001c07842678e3a1cf4904879d01e5045e08b8d4519e2043c66b4117822e099c6744387844e0fac69c42c5825e0b14a2742e5870e0b94a5241a5823206922fed3f11ea10ec60e883b08bf7423c16e8f608bf304dc7d64171821604cc16881708be304bc97545efa5d6558496b45e3a1e608ec83345db82722c122ebc1c5060a15e493982908673514419c45d381d2174a2eac0cb01a23a222e9d5e32975173e0878139277a084c38e45cb856a1cbca1045bb82724f149f745b58052009c74342f381a20bca2d9c10f27d5167e19e8aee8b1700a40138e908b13498c9d445878c2e2aaa2b6c33d030515ae1758c388a3f3ea406890da822f047408b8c3c89db147c28880cf1ce913269588441092a040a228c3ed1b210ea619e84ec8103020406884c885e30bc43348450851b124c14643678752160a108c04326e9037606e876e82fb38cc9ce8dde82f704dca6b41098422501200ed6b5044a15dc1b382e5040600740bd817d048a5154153829506fe042434e966b0b35159e88880ed0ace01644f0456781da444452f456595ca01645024557823a136c2ab4559839e140cad34557827a1aaca174555839e140c016963c8aa708ec74a45518cea19dc8714141828201aca4b874501e9153e6fd82371cb5067e244819e8a3b0fc4256426b8d662daa051d39704d6028a218c5df0bd61474218446188c24e622a6c3e921c9152e11c82352109150e11a8239212114fe91485b529f50f461e8902e8a5f11649f1452da8b630e2292d3b120c1148e01591388a3f0344288cfa11a62032c752450d81961432287c219041a41aa286c0d11d8113de094848d052212c4349965928ad13be6e38e17021e36d2276cc910276323a14fc10f053d13ae08784df053f0eb4adc41c985420a7c02281c887ef12141fb848289d30434a4e440da24230f21fbc3f108190fd61fa83f7020d135e01d81cd065230d2265ccc11aea033467b44c9819e3a0225fd12d295a362a06ac21901a912f614b82448977073c2818eb68973032c0ef434183a60d04a5f41a3846a068a257c71b269d128e08c895689434584281902c893b140c280902c8933107420a8204891f0864045448ba7464b5a213d3632806109a23dc3eb22c906560e9819488e304f488493c3034911bea0786c50cca06ca235c1cd184511a611c803b0b491196b2d877484034ddca92820088c752f4230d4f7292d101e306840688b348a4229c5b5281911461f781b286eb08641ba42638222098a02ed12d00b9011e243804686b715dc1ad413f87ca04fa227c3432a710da62898368889b1064b09444b8f0a5402222c19d0d15110e3679238886300d4640442fa3f643ba214c5e10bd61a9a155c29b0556078a187d5c5061e2aea207c6dd16051036063844685670acc3d3440b859e38bc7e281391e890b3e19e8dc7027636d2115c2cf0455101e40292950351024e04980112b750ff65918b2116490d565d78f0d175a1b545be430386aa2bd41fe8b4106062d3a1aac385226e2bd2163c35706aa0b1c39b4185841606121f7c66b05e10f9e1f48fc687c7032c01d869487670ecc55d43e1987209a46ce43df871e0d3a1dec0330242016a1ddc3db29510ece56986d515a90ec6107803102ea4b2416e8756875f04e42ec805914b90eae088813909b60eaa1d6c74f0e9a1cf48f29288875720c43a695b8874704e490543a180b2275a1cfc4e3019a2a7a192c297073d0a4e09e94f284e708d416e820b022e0c94b0b8798845708ac13941a589c20692131c1391916484a12ec26304ba0a8414995848737032c1c981de87331c6ca5e407b805201ea19ec13d06790e5601f839480f707349cf95550e3e01ec0244397872613940b64395ac424df21c8c3d115f90e1ea438a312b8e124c20d8386869f0d3c9cf437d89664bec1be438b846a08246864389aaee17c424c85e30a450e1e2f18279093201b409180a8804701b401140c5838e03143534383a24a30e21c0cc93042a32621bec39d035d0dde910962680fb01f42a143758cea4c8a1b7c54f0dcd0db6578870f26310c7e2ba831e86d315ccaf043678aee089459c4365891a07621b1c48909590d7e9b6948e86bb4edc025435b82521234b0e84b10b264aeca2b434f8e4608d4a86434daaba41121a5c3e921850d1e1f58ea284b70e34105825a868b484c09c904a86834e3c38b433f9a06140c6ad4339805a511207bc13905ba043c07b4335821e273a197c12f0066447c68c4329842e0854025432182ea3cd218fc49103650c761f58d5486330fac8ae4317a472457a18ac3eb1c59)) (q (ReplayFast.packedGroup 6 0xedc66687ab28b61ab48f293f71a291bc661c86e11966513c09782e515d6081c66685ff1a291bae69680d100520f74b7392ab217a04e40e2835b1e411afe01086e90472014c37886eb1a020bacb0e86be8dd70e3437594f28de304f409c8d0b19921bbe1ad81c48dd7081c105944f19fa1afc24681b68dd333fc80586bd0a4608ec80881dd1ffd00860f080ed00421ba425d81cf00a6356c28283d7158d1ba601080ed03c21ba41eb850503c20fac5c78d388dd334b486081d107ba140c56340218042014c3738d0280a7034489692e907ba014a373c3eb1a1d1b8e88b8f128dc300c4066811904d2100c1db87af01111b7e81486dd87d6411236dc239039a4ba41c682152d711b661ee93f0810b04e403580848daf04f4a1793c318411b5676d8f5b22a235d4368c3db27e11b3e11d86bc8d9b0fac65b46cb99ba356c88b8cc08d8334fc667911719691afe6648caf222e340a35ec03b18864f32230c03b08c11aee1c987d288e7139c23946b78d5e04dc967453d855214f4a51446188c24ba2327c64f242e4b72075c0b701d51ac624681b28d5708e490285a3a7e6168a34ec17725ba4b940d545ff821e17fa25dc1cf042e12ec0008c348d27171c08244bb839e08e410b84ba8ca74c0c24c44f9841e4f1a231c03b25d2034401481cd270911864b5871e83631c6c0d8439582720a9451b806481bb046413480dd0311099e16e826700c9065e1ee92e901a2446a029c0530e3d039e0cb800d1b9a3f647d18fc3072a00d467892e907b200ac38e84af1882482473d81cb27b23ecc1e2939d0a2e4f8c09080e71f210f161f58fe8872b3f0c7d18fd91efe33c4061c3d9268502361f58ec2801b065c00685c5271202341ca8239289e04bc2e480c329da087c31a8097187a07fc23083eb08c507fe99c81ff25f1030e0468395047200cc097825d289e17241e280ad187a118406184639fbe3fc47fe94cf08c5030e11c8c59018511866778cfb08c233ca1e2c3cb040e2ec42e481c52672126497c83c509ea13e40ff868707920d24a73801703960284a3e856e879733ac7e48c591ef10e567ce85c50c9502361ca808d1b8d0e562e485c501b20f2ca76863507d633dc7ef83951d0118d611c8ceb1f9a3ebc97482e30ec253c21e5c3cb0d12073462c86258ac6539a1e5cce31efa39cc7bc839587b212ba061cce31f023e2401d94d4801b00346e48dc31b96324401e83d3072a372c6e48c9107a600f40618dc6872b373cb72899b1b2e1ed43dd944f015a482438c8fb51b7e53b410f862481872f7c5f084870186365ca4891ca8187121c0d9934f0e220fac9048dd3057607741ad8624811b17148e5400d801a3f041f585c51fbd00362ce800d011a04bc05683cb187a05341ca8239018633b47e89343067a3dec53092eb0481030e31a8652811b0f2c046400d8796067406185c9090e1674346800d0d234ce497c861715561342329ccf31f8a4d0c1f58f81273a3fc21cacf9f072a3e92061c487258a524406c8653018503663258f9c811b1a4404684af19da18d4679408d9f3e0364673400d890e042c02a81330252016461e800d1cea157473c400d80d6003467684af1f3d0036201802f007e2bc438787270f564d3c04683b719ce33a4132826909fe481467181af001a1c72348ce751cf218d473e468d9f3a39dc2578cea87970f2c67683d91f7d0f2e1e583d319d51a1665283eb1935008601090148a630fac69643c597620f14298849889a31a142684653890e157231ad6212409157611c803f240a169438f86af0f6e1bfc2674321a5164ba20cbc1971fce3f6419083d71f850c867f38dcd19e23e8c0e98c4100563f0a0cbc19706423f7467a83d91f8d0c8619083dd07b63f02190ccef07ae33aa0cbc3211ba233d42ae8079032d15766e88cf500763f7473f934f262a3e9a190c55d289e04bc1908dc31b8e0fac6e9822d044e36fc3268dc08643081c1908c6d19d60fac67b822d044e338c3268ce48643081c6738f9d07d63ea47ab82270a0a07441908f8a8abb15746e18dc71b96365c648802b0806033c626871124121eb41f583b71ba614146df803529da08b430994eb0c491576329855d03a618cc620802b1ced1576329868d047216746778ceb195a100c017855d19c653b4116861319d20904672820b15cd15762ae86350b8e33ea346c68918da18cc2b1868b87d639da344c68719d5194e7d08ce71cea3e7401d8027269e100c388870f07d61eb48f28fa9076e018c282823304763ddc9148f8a832f513c7d392e926861c742909209043e194c0cb8f9289bb362c9a18e58895f00ec25792e888c3137423044bb986a094400484bb0eed15760e785050aba1ec41db468787d633da342c9a7099d1a0e1f590f08c970fac7d442bfa8860c7c15f81b288b31164ae1430f861e192a340c33308a6069a33fd073217243f4ad28f408cfb5abc52c46018a4243a430090668cf70fa47e5466d8c9a3e72335c139283519a674780ad1e1d154661c85510209197e246865e810b05a496580848ccf3aa40568f2689771d6425d4661a64a50dc3ba465f825212c232ecddf172a385a32dc139287d19360e7864c8cb3340ca768d3e8caf35242818d008cab326411c8d4c86ef123466d4275804e4c2c0284229845256b4096827502f20ddc0d446539f6e4f6473f464b8c96) (q (ReplayFast.packedGroup 6 0xf4461c4655805200ec0e6938687a30f4422fce671d460f6434243d18232037479085c507a1037606893f108be5232042c59d010a34fc61c8cb5199e19541ca40858d82033408c8085032e0e346688283080604f41f580dd19b233740ee8cca810b09a408c802d019a34b466683eb010a34e42e382d08d8332cc65586bf842a147a33ec32f0c26187c230867d2035187e30f8e848cfb11840cb8f088c3f402c37484628c27340467f8197199117c609c8cd88bc70a1430c861f2b55117e22f85ba8a4f04649f5451f871a08e41dbc13929e50cbe06880cd195d0b2e06684a283df0be409c810f0cfa542c2b240c3a82e1c72010c02129da030c07c8e091c56386c1f58e45273a184c0948df52bba36da07cc0c329da167407c8e0f1c42328c06881ef1cb24e74116812f0c2603941208dfb0a9e1b2a0f7c0c30a4e03e606194ed0b3a0ddc07c81ef273a042c094812f01ca0cbc30982410a3e0b2c11b898e8597366c64a83b71b6107be07c94ed03de0b2c719804b1bfa32941c6823703a60344626930704a90b2e2ce82cb012e0fac28fce171be657746da42cb87d636842e68c9b0a1e0d020f7c37729da4bac0858129025e0cbc16581ef1c66369c6528dbb076f01ac20181d304e907be10c83eb1c2d03e6a768c391c0a0fac708939d021604a40978db31b3a01ac152872723c203e430981ee85974bac10f812f01ca261a061d4ed01860b2c6b990d922324ba41c6871d0e461cf43be83b71eb204a497595d9210d0edea76911929c203dc76c85f1210d0b2ea76859d05960edc09492eb273a147c2308d491a46362c1c694370eea576228fcd370bc61af21dbd4ed076e08e42308d4919b604e41ca941b197e1c74a27873d043e03dc69143b79a6e3ca41ec802b01a21eca165d4ed1ab242fc88192e901a20e34391877d032e3d1c09492eb2bb241e20cbc38d0272043c14140c3a9da00d40618197059604a4a75939d040e147c35a42cba9da065c165944f040e08b41db851f87d631b46ba43b79a620f6c28f42cb832e0b2c1f586d5076e1986015865b87b61f0a1dbc6bf1a86577466a42cb9a623a943688f22832f354c85c90fd25d2074c11c838d0fa5030ea76859d018604a4975939d0482065c04b80e5076e08e423083eb0996012c1658cc0876f30e41db8cb30d9e3a521dbc0cd02320faca748954832f167412085cd032e0edcb27865a832f065c69f8d5b0cc2346232dc0e5187234b4751850d059704644aa40c3a9da1674061939d045a042c09780e50cb60b2c11c84610d821b1c65580cd0c26090466586cb84162602363d5a5222e184c65842cb87ae1a147338ccd0a461af479381dd05951a1609c9117196600ac27692aa8cb718840cb8cd10d8232dc09c838d019a0a0a061d4ed0186513c103821f0cb60f5c28f846107d6349402595dd19b9147e1e8813907d634e428f868380564aaa32dc59d0b9a19040cb8cd11a7e569468c464198723c842ff90608187030c1eb864108c632cc733802b09da1eca320c46107d61b2a061c0c30c43188475140c38472065c66886c101861b2a310cd2d0db23c8226ec02b0f65118e88b83d187d63caa1dbc3d1216d0b2e2ce823b0dc61732141cc4f2835030e10c805382724162010c59d0042078402985211c1e328c7188e43039a03441ec83eb00a2137438892090596089ca2780c280a707840298e09193a38ac6f081cf07d61904722857703ba089c0d9944f091a0394179814d1dfe259a029c1e100a60a0c0e78377076e513c103864d08c6034402887170efa095c1c6862105d6089c6f8462181da27fc56344638c421a121dbc0e5065e25ea1bbc3d707ba326a197c0d1019a3232141c05303c2325c70280d103a20f7406183dd03a2513c103805107d61c447088759044e537c6f7405383c2324c6ef8ddb01a244b41ee80510e2e1df41f58de900a6377417580c381ca25ea029c38d2bbe095c6ec820703ba06dca278de5091a366425c8dae8043008429080531ae6436401d81cd18b200a4974919f0e3a1c7c90492631f72012484380cb044e513c76c40538b3a014c23180c3047235641978d23044e15dc141944f22ee32fca5d839506ed0cbe1048b05027a04e46c186ef19b50a0e6ac8227289e039465f80cd072a336ca2d8d49042a261a061c9c918b2030c8b440539a6e42fc29186bd21d2178c0ee86828043008419783b70506073c326865b00a61afe68e8227289e32e435f8d6122ee53e235fc57703ba52ec6b8848d285e42b466a465b9aa641cc01d802925d2089c38f944f24c614340244283865e42e4698828307b6074459e8aef21ae04e40e2835b1e450ede6839029201a44b401583db18810cbe36f86c7097635d48a8805387b64d0a010c1e10b3a008435f83b70472073c029864d065e0f5c32d96d702660bac11780110026039437594850dc11bae1208cb1019a25d2370d565029e27bc562815914a5196e0e786e1289e04bc1728aeb040e196c66546e187ae1414375848d0de21b840db8cb08de306dc68b46eb87ae1414360838d042a1b84b2b94f2865f346419781dd036e039465b8d57091a033409e814d12cd0ede0ce86eb006214141eb86f10076074435e8523279a2bbc11d8711026e04e43d683b70806199c24395fb03ba524474a46f180621bc4b6b813305d600446598403222e) (ReplayFast.packedGroup 6 0x44ba2acd2eb20d514be1f7852581a2195481884532d0d0fbe1ee90bf0b8a0fba28fc59d077a2dc410385cd240241821f7c3dd217e034422490c107de132c85d94ed0b92041416883a509ce1374285c0e513651376a76812f289e4bac10380970c81132e86083ef01a2112424d84e3012a3c841918c39023a4fac2f990bd026e512c04dc0e50842026c4e143ef88a65362081c12100da040c1f7959688a7112424d805687230fb479543798bfe334218dd1ad280245f20fcc4e3089210840728cb7019a38520d3cd050722342a040c4491fe202042858fd4812b04442dd4091806e11241108b01245205dc297837908a6145c32782452b86069c1548297038602440fc806f012a0c6a25ec3e92179128e75196e5216d117e2bb8221160248a40bb93a306f212f222bc21918d910961f480e687fb15dc0de81bb06490fe683090b7263e42fa00ecacb00390ede10b8558814f048405343878102132a1bdd69d0bad0ce627086e4865f5a741fc40f3a43603ca192c22124190b9617582e4860f00ac2da40afa92602ba17dd065263e4322165c1c70d450b0693586c50cca12b215ac1ab26f206ba157c35528aa0ff2118d339082a011a0fac137226a0cf2079c8052ad20292042d0272dca40b203ad12d1881014e073802100ae014c094848d059601d4042945b01e607d497486550e3a032c16041f59aa60fac2e28d7481e704a47528d3120c600ec11d82ae810b04a42ce85e301e608e404281cd25d2195439180cb0efa3acc07bc38d042a093a042c0f31a86021465c40f381ca144475284a3215101d62468129183e03cca2780ad27be3aec03a92f881e7341c80692e90e461df411c81290b3a039474485d501e6516c80185c920920e4c129820d0b8a4112079d00d03ea407a029c02101e600cca27820701ee0ad402982eb276208c462c8f5b0bb64222118ccd5027208c2029c2b50472513c10380530076073468640538472513c103812f0b3a350c66a8053071a0fac0f78d7515d6090215ad44f040e04bc79190b902722c148318aeb0d6903dea2782071e164034814851f203e0bac36e40f381e603dc09982b519723a9462c85c51db50b069048fb91d310ad615a82c1047216745e78bd119aa04e4035810d2836527438e8d712412121c99c8fb9036612c468e857f085a1a641f884d0856b34c4791806b021a52344e283fb2672435a07bc0f719723acc36d8ea481ef03dc15a82c18196195215ac0f70472350c66a838d042a0eda07bcd311e4642a4a4582b481e73c2c7448d0702724fbc065806b291a043438e8721138a0fec389873d25a6410416080f302d24ce417d8133203d021608c8269071a282c07b8a0080af039c01080850252123402b82cba89e02b49ef8ebb25f24b1403ac337102d015e09480ef01ca015c03a803b0052034432a8159064a516c16586bd07d608ecb0e90688597167409490610b9a0abe1128063026e0ce438e415981a21674751852307b2199c95592f9026e4b3c18380b080eb039402b81290b3a056403a945b04820abc1658cb107d608946608137296a051a165c239025203344aa83eb059604dc0ab95a10d5a2634008837a8597516c11285c51a490abe17c8239025203bc65b82af019a0824112898112aa04dc0ab95a10656263203ac0e50252178c19782cb196a0e3410a8373026e04f43568cbd00ea4ce497c861708490dce11c94f2859704a416583eb0b8a012a197ccb7059634fa0acc1290b3a32cc066832528b6345411d824112aa0564112c129160a089410382db29d60044a2343258252178c1658c3880af0cbc02b803b064a08e423092e90e461c843ff92d30b9240d41c984e726a616940b786b720590c9680586e907d6405202bc32f025216746818cff195e08e4192945b0482015a0acc1591325015e11c945b19fa0dcc02b8981041a17146874373828e1b9a192ccff1a0207d61c6811912b6255407bd45506e60c92042c021010a00cca27812f04ba081c07b81f50052034432a844102720e1c58292ab18720f642924441825e01e46018f210a461af4333823b090e4ce43298f12870f034408785bb09ce172408241f580420214019812f04ba03dca278207070e07d417593b1046204e466883eb19b908c65828d1907d634920fad44f040e00cc097825d00a607d45dc8441027a336424393392922194c118444187d62c1466e8aeb199507d611c944f040e00cc097825d0b3a04e41f5941b160a1c849698441032e07d406496648883012c5758d1683eb04e4103838d021e56e40f784570482053c0fa89dd008e031c22040538472513c1038cd100a634fa1c3d44f040e34b46668139160a0e1c68a40f7a89e081c07b845f0472118497487230efa554c2e4903488bf03448058f0707a30f6426e40f7825e00cc68180f705d61b9a07bccff199204e4a0d872125a61c7439e8d010c2603dcadc80c919fa137cb3280471a15021604283d10c3e034432a845f0d0a148c201948d08c60aec79346859e4216e406e461f8266039430f8685196e0fac2e28cc08d0b08e4099859d019a1a1466883eb0b8a3372342c139021a25440a789548c3f03946968ccd196604e41f5810d019a0e544a88d39047605340ee8d1487a30f4430f84611e123a1c33ec10d01b90f466818cff195e332411c8394810b19f404280d10caa)))) (q (q (ReplayFast.packedGroup 6 0x33405e848d03f207640f68119009653b406981e1295a25ea0f6c403005e07b46c2909506d708d435e41c1871a19e425340bd804a02f487b83eb218502f62df84dd03820dac05e81f90c4242fa1b5c19d05c102f62df81c109ba07e423180bc83f3121c0ec8449025207e4094844901ca4ce497c86990c2e1924555846c838316fc26e836b015a07041f78c391a5a42f42d98f2087df53b469690bd217e402c068802907dd0dae0e0836b1a5a42f42dc93ea87eb137c09e896e86d70dac0e084dd089204a428f83f500e234b425190bc8a3f30e469690bd0a4e3a8a1fad4ed1a5a42f485f830707df0f74b7342e981a20f6434141c187d60702038c53326ba01c41fa96490991070669c852321d50496246812500da44d49f081d91d7607040a982e9055a0fba26ed0a70b6242ea1b5c44906d5132e16e826288a704e408892fd02d6000c2c487508883124c09081d50531108e18283ef891a4cac3cf439580764f321b5c0cd09da32ca1b3c42306cd015e224863f019a330a012c44900ae0094073435d9f7e1aac7e34147960248a40bb868108bd03761f48094804b015c01280fe81370fa47ce40578892037402b85c50041015e02b835d047211040a3809b004a32ec1ca8cd680af0d7411c8441028e026c012859d0892015c210836b048232ec066840301ca26421b5c05701ba0d742208147004a16742bb801d037635e465d8d4502321b5a1aec147013600941b5835d19650dae22080251a66015e220844901ba015c094939c828f037401282eb07de110422981471a66335c09c941b0e3a482468f836b1a89051e224814688a7110406e82eb004a1674113944f1a6608e40488d451a1210941c6821529e50fbe06e844905cb2dc41de82e505d60a34081c06d024200cc05380a324fe555c0814197aaca408ca7d40dd804a0fbc11c80dd08a6112424d805729da012c1c68461070e33040cb811919ba1b5c1808d8488c353b42ce812f25d6090423044af829202b2230d44f040e012c04b81ef19b9114e06e80251afa11061f4809a884b04dc09c813d19ae512c6bc43ef804a037469c435da22e3332180d4ed02524bac0fcc4f703fd03761f5809b804a112406e8301013632dc06681f90936015c9ce94ed025234fc0cb8cd08603009406e809b03f2112424d805729da32dc06680211a7e04640cb86d719a2355c09482218b9207fa0fcc0dd004a07e46aa40018802046c0668695000207b606690ae81bb009422481ed01ba00846aa40dd81ba0884146809b05d608e4012849b09c6150469f8cd1071a2e0a146c2eb024201b45b8828c8443026c06e802504420c02192cd671a0a193468d430185d634fc6ab8d5509be04f414f82e519a108861758d3f0aae355a0f6c5c501b905661c9951e828f311402b40dd804a356c04d802507da03749ec82391aaa34fc097932525d61dd4a1b8d1881bb0fb401284531aa9026e0128d2c812315dc110809102ee4e8c5a583fc804b037404d802507b200ac22480d108c20fa429186bd255608cc11d8139028e015c01a822d245253ac7894147a1be3c948328493036d026e04d80dd804a1124212409b804a112423083e90d7a08ec04d90b300ae00d406e83eb08c6194483440dd88920394012802b07b20344955813908c2399c09481588137009401583d901a24aac09b852307d2118404d91352896437a04dc02508c20fa401583d901a24aac09c819d08823c92012c0250136037434683dd01f317147e340dd813600947ce92e90e3a48242ce807905d603749ce81210c723e34048831f0649037604d80251f3a4ba4391877d04723de431481cd18da093c7e382e30b863f3204dc0250892039c04ac3ed1f910096068809501364ba4257871f0e42498c96993ab004a037407c939d045a051c1f78ec329da04a475881971cd1051e06896cd060216d475881471cd103e606e835d0135037604a809b25d21c7c93193ab000a1c8c3be871d241212bc11c80d101ba03e40f68ec91d8653b49928eb083db08e49ec85d5025e513c9758207012e47e42eb819720d503e606e809501364ba438f92632756001439092d30e461df438e92090472034422484e32d9a0c0407c80e5137503e69ec804b0bae07b4090855881bb149404dc449013642ec02b84dd0892026c85d8057012a00ec2ce8ea30d0a4d3c094870f25d647942e6806281370254068803b0892126c27196cd09963c8404d83bd0a3e08b4805409587ba037429780950b7611242e280f88b7717148ac43ef85d60ef409790ff032e3d0a04ac0dd0a5e4e74085822d006a0fbc974872125a6034422484e3012a0c04b0685b501ca16ec0a385c71e9916d617583bd1e6114be06e83ef06bb4ba439092d301a2195422484532056138c04a83011e12406c09382eb01ca3a1c210811b2d0103761f792e90e461df4068852f0b6a176c1ae94ed27f20c8c761810b01ba3d0a1aec44901a20fbc97487230efa14bc2da85db01ca08e42ea80f906ba175c0cb867d1d610d7601a859d025253ac9758207048225541ae9553264a387a2edc23908924f642ea80f9025e513c9758207012e175c0cb95531c3d175e79893251e9117568ad932521fd16d629783ef25d21c8496980d10892126c2718095060216d407284210b760c8c70a8e688b77126c224842109c6385475845b5a7b2) (ReplayFast.packedGroup 6 0x1342033d21904bd00de08e84e3019a10040e040238046040c05e80670046027401b85c1088205fc18286a904fe03442df80f309ce2dfc16b83d9088503ce2248d4f01e62da44d7927f26622d1c185830d15f6532a079c3dd07b245b204ec023020600dc0118067017a170413f817f0d5202745bf80f3047e16fc338423f84fe0f5c5b1417f825e07fa081c5c1074903ce2218d5e813b139c2718d80806f00dc1bc809d01e602f4011808b071a034403384490206108c20f85bf02fd040e01981210206016c2df821f02ff0784076912d084a1272079d16307d205fa04ec0bd00460de4045838d006e03440338449025e513c056814d047e09bc04e821f01e604e4174c10f13ae47444a8426f81a2458c1e8826e813b02741ca82e90e1e04e48f296b71e2d02767a29077013a450211fc067015a053409780bd00460de4045838d006e034422485bf047e189c0f080ed225a1274212961522c5127655e91d112fd109688884a0847f022c2e9842304de08fc84a442387d60ede7a294d120ed0de601b80d1004602f426f813d0a46442438f872124c64b4c0b7838d056216fc88142b187ba4d1a14fc66f076d00de01b82b11b0900de0118067017a137c09e80370096356c14f8cdd015a182201bc13d09be00dc0338033004602f4224842324ee0fb414f837919ae07640368121014616fc93f8515243e03b489595570849108e09e80ad0b7e05340f080ed08460a7c6688cdb199214040fb442383c2195c1c18a5686830d9404b403780460d040258067006e02f4224841f1b0a356c08184df027a0a7c211449987d246a224ac13d0e021d345a6434180ce00dc01180bd08920d0420fc21f02ee4bac0ec8121027d0de6224834182060d0410682868683332c6908d17057304e427542b187d6355a143c3eb06f234fa081c0970242040c02d402380ce04b4019805b04464f6405e802307da0a1c06883e920f6069c8184287804606c61f685d0834f00ec28f402380ce04b4019805b0446112412e93d9017a008c17081a71afa456c847904d07b255720d3c067089200cc096825d00460b8402d822327b202f40d3831d07d63d0c3ed902b20ea04e4adf89ca834f04b4019805b044601b40928a451e0a0b6c09b831d13820ae2011c067025a00cc02d822327b202f4011817f024a069c01d80d104de04e4143823513961c7c9318395036240c2143d07b0a464252137c4231e91069e033812d0066016c111820727b202f46ad8d8500cb3494687813d046a05d4032871d0b7e1d648fa8d8a82ff35f48ad85232351008e2df802281e70fac7848f45050e3cfa028c3411a31008e011814d00ce04b4019805b0446112412e93d9017a078407680f3225a014409c8a572222128426f8a5480a344b406880511e8e148c7b3405180760f741f580512aaa3c52079c0ed03c205fc07580f3027226f40d3850303ef073c52b417f83c244ac21240f381da0784019805b040e03ac09c811f137a03cc26f816505da3482079c4490b822ec40798ac90a6a13ec24c81f714fa2ea45c3411f81da27842b3833f1ab103ae1f58cd08047019c096803300b6088c9ec82f900f21124077806d024a040405384950146032493f851529a6555caa78331262e43e420f817f0bee186c01180eb0b7e00e4158912b093a047c3a3878304de29340ab8aa4893b4f244f9849d234d10962128d7b1a12114e2818a56887f0f7422944239ed2148c66e433b887e59c4b324125891a5a9409292c508450406090806d06760cac05081012b2d14963a981688a3f0734aaa819289bb02a4b4d952e894f25bc53b816113bd128e0e980d3841a538a033c06701a63b24b44806701a63b2425180bd0892121c0ec8e97196e034417344a380ce034c05e8ec509be04f465b803b01a244249f5871f0e42042c93192d302de0e3475893f91d0e06c60e6819280cf019c06680d30892108407281b109c638520d8c0cd1aaa06c427385c122bd06c64dd83dd0b7e4562033c0d3103a16fc06680d30892039403381b1090e076405e82e71e2a41e436c8d1885cf0714072820d046a0b9c23185ad091f01644c04463a672161c97c42e7890e06d426741b18b7e07e2033c0670179021666793b11995019e0668067029a102c0388951023204346688f451e6200ec013910929da1c7c7849263264d01c6099805907ea123c4b44067889204a424681d905ce01c403390771a325b948384067841a08d40d881190682019c8a0808b24620212033c03b027a5b9403390fb02ea0216a7680848683354469f923129da340a0d8c0cd0682009c9f5914103624dca1a0cd571e5e3542173c48d0366076409480cd05ce41dc68c907909be0f744dd42e7819a083411a846302320b9c6ac9161220600ec09e94ed00ce05d429042e7841a0b9c1a0865888c716b44aa43ef890e203c96742e7841a1552069c0d305ce0facb3742e781a602f41f58cc10076148c1ca8eed0e1e121c8f281d91d3a16fc11a81f905ce017a0f6c20d069d034e224840301ca034c21081ed07b20f5c2df80cd1af6138c4e141ed880603344db40d38b7e034c2e083d707b2033405e8d8f0726139c0f68cdb02720a94965816e83db362c05e848d03f207646c1953b1a45034e2df9117017a0fac0698cdd0a460e547b4870f090e47940ec96b71e35034e1f5844901ca)) (q (ReplayFast.packedGroup 6 0x28a047c08f0b8a0042047c011000200dc011814d05d6023c0db8071804a07040798241031601c40588a64811f0bac0198449025e513c25885930d2e549ca5d83a505a20cec04740b187d2173204ec3e922c900de0008023006e009402b80b1004a02741cf948d1afd015e01281231ec500de01b81330002008c0088025017607740c580571d963a7c1b58eac80af00940008023006e04cc00880bb03ba062c22480e500ae040c0ab83fb2919062e69d8d4d1a4e082c0cd4157848229a41d282d1131a26c420185cc820709047968f1d1e7608d405ec20b091d02ee01b81330002008c0128057089203940a683f51b0e3dac777808b29c243b201bc0230002009422480e500ae02ec01b82ef01633b9c1f48eca806f112421080370162257a05dc025004600440008057089203942e3801f029a03cc0818950806f0334137401f890e171c34840018022112417280230022009422480e500ae007c2108001092606dc120803707d23b2c2e6809d132100de12084490842009477390e5013a150c4c84001804a000403883e9006d01c6012807122b902c677383ff1d9500060128cc31b0e00046bf401f80221bbc012802308920044072805702524e7405880bd0b1617140f080bb2dce007c4bd40bd804a35746c390ab1ad502c6008835b2ac5028e01d80252dce4ccc8769555212d020e150829d02a65822038c523235500de8b280011d95008e2de8011804a02f4011801100e2055c01b8083014602c41f6816a816312dc1c680251afe3d8c12c80d1021e05a43a89263072a4572051c38d01460fb40584157802200dc019812100b6055c24981bb053207ec9ef4157817a08fc1c680710046009405883ed1b22055c8de403780e2008c012825f004601c40128037236605ae1f4916e806f08fc05e802300e2009401b8318816300946bf81572355020e012912f224d01c60088023017a0094224808300e205ac1c680b1006604bca27825d040e08c4120824b07d63dc40c5909e849709047a585cd03dd066e120838d19be349c0c5c23503dd02c605e80230022020c0b5838d004a015c058818b03363dc4a708ef4831704640c5419b817a008c041801102d60e3401280570162066c73882478272313c9f7419b817a0044011808302d60e34012805701620faca708f4a8163009466f8cc30272043c0b4874f0e260a946ae40718106004401180bd004a11240a680f3047e0e34038812f016203440ab82e91ed502c60128cdf0572361a038c23f017a008c008808301460094079814d0892015c072807107ea066c4a840838022008c05e802508921234094808325f207fc123805701ca05ac1c6824b0162256c08c8cc303061c7c93183951d95092e3768463099d05ae0b5804a848f04a4b4e8231012d05ae012816a8107004401180bd004a1124056805701ca08fc1c6808302323bbc0ab8cc2810704a4224895b01064cb4264865f12c62584a96845512c908fe01280230022012c0b5c3eb220d055e06884df027a44249e1816e814700940258f71057246f2008c023017a0094008816b01464f64096803300b6088c123815709c608fc088896301a2114211fc02519be034411f4157804a35fc0688156848f008c05e816b006604b402d8223040e4f640518011004a1124064927f2a52055c27183af047f337c78881a71e39055e6bf904f034e4242091c3e91e95028e0b58011089201b4091803300b6055c050833101464f7a0abc16b0066048c02d945b2b8e0044011844902ae29140dd83310b0643e498b4157817a05ac09193d908921454a69927f0066016c080802328b6090400880250382555c11f8157046a401c6939097039a04f452a415794ca055c58a423f943a281c12589f082d700440118025047e091c7738e7109c604e408883ad00ae05aa123c0250046004411f80cd06160bbc2248421013a09bc02c8989048e26440a7896d02723dc41f58f4a848f0be405e8025046a092412389b1138625f419684e70786268435c89c68617112407242ef823604347b1426f8892108404e895e847f004401180bd004a112411f945b024e0c8c0dd836700ae03941378e9f1d22069c661426f804a0274120895f1322046c2a1423f8022008c05e80250892516c093832300ae039411f825f9dce0fb477a423f8482009411f811b0002255411a9096847f35fc848904f007601ea0e0c4df09c646aa04ec40108064572008c023017a009422494ed02660044019944f27620974120809d0382121c1f992f903660bfc20a869906861a3c11f84f50726139c5bc8b15046a173484f8507200d0706008809d004602f401993b1026653b4012814d01e6070211fc02504be03446ca41c1848200940e089d314ca137c0b190571b0e069c84b409da89e04cc3cf93e1015a530c20e82ef25f10046099802308920044243809c80230044224813301ca00940118057029a03cc4a8823f0207040c273896e847f009434c84b507ea0fec7778f6b291a361a081cef9021a3dd2008c4490046040ca618133047e1c3493495a10d5a0cac00887fc847f02f4012802300ae516ca61844901ca08fa12fd05f1b2a069c851423f848200940e0898d072647048b985231b29070601282350b9a349c2919096825703240b384a68207530c095848d0d2103ce09c813d1ed5027697c869908c6) (q (ReplayFast.packedGroup 6 0x538487e40418162009402685bf0082020cb4680270076032c0918143033642dc79f913f03a604e49b591e30091066e06583d52cc64fc42e087151e423d0c7a692d3023658320a1d15904ee450a091d4c1092602541ea9678812b3a84b3140838b7e121c96281d906f6007c0418fc71f3a3efc7c683d50129007e7a38f211e2a3cfc0e983d5003d020ea46810d27e20fecad7808321f6538485b40838272484c1ea871d20f2084c8814025809a009476285bf1d8e000476080b1007639dc09e8ea303a6034c74b968917fe30040ab814d010603d601a812281073b1c74381e101da114a012c0b1004e16fc026803b000200947e0914d229e1434884871f24c601240e990b8804b02c402685bf004e00ec0128c6318ca42f47e291610196074c024870f0e2a479496993bd1e8a055c8ab811b2c1a17048b340258162013401285c102850096058804d0b7e020c2e0856d0e3a1cf40cd82cf03aa0974035940b01b603d40ec8b6d1f5e042c16d802484bb00ec2b6871d0e7a066c0ea940b1f8e128c7c641d5987a06c47a6419b9f3a502c7904083804e020c35881570cbe15e4317862b180e31a4155876315ae44320a1c3ed2176455c7e181b122bd013605883eb033616fc0a18ef107b607ec015803b009a1c3c8f28e8100023b6c0208ed127de2bc42498e6e828716fc0cd83eb016200040a18fdf233e1b541ed81d507d242248ca8301069a436a0a1c02b008207e412e81f902860fa48be414387d23fa4b3193f102861c3a12ec487258a0dec11f824b0bfa3f52125d6230e1e598c98c8ff6847f3ea49f88f2a83370fac05885bf03363bb40158ef107b607ec59e8e8083f7074c755419b8b7e0fac05881fb005600047ef919b0336467a0fdc1fb1fe231e463d91b707b64fc41f48f6902ae46a20fdc1fb07d200ac1e2819b235907ee0fd83db0b823fdc87881b1238907ee015910d181a303c7fb8fa902ae015c61e41f987b60f3c8c240418fea01049ad8535176210e4182819d0b5e16a426a96df093e4a642fa80e308fe184424141c1843248f20d8c0cb027a44249e1960a834300ac7cf90cd03370f6c886418b80d604344e240b18316356cb41818b0002354c65b80b11aa22f145e3815719a20d14675418b87d602c46b48cc10c122f6c5ec80011aea055c66e834519ed055e35882910af615e49394115822a30f20a1d1ad1ec20f34b6e412589c229f2091d4ed0afa087c971932129d610c49b841138742296a081c13d09c2130a074c13d2b6502c607481031ab632dc68185bf005a33ac07681e11ab217046968503039e357c10b80b1064e19cc547410381d200041f58d751a1e16fc67b80ed03c2362c2e08d39295a14146c98ad109ca13846be8d852932121c0da40e9836200040748d531ab632dc6968d55178e53b431385c1065e34fc2878d191abe334408980d681d303a45d883eb19ee34e46be94ed0c4e0cbc0258d2529a23372074c00107d635d206cc3e91ab9020610580810e1d02ee7a6907f0176353a058cd191ab20cfc0e780b081af0b74040879906e9033e79282dd20c90316af180e9036502ee33c82dd15f2016450b4081846a585a012c223294d007e106801e8047438c7da904c803f08d40404001804a0004011801f0cf63faa058c21702ea59047de94188147140c7da91ef2bf1025601d81d3046a035c12887750ef2479493190430099008e2de801f0002008c048c0951f85008e2de8022811f4f6420f408184a21dd43bc91e524c6410ca54403787d20f12011c3e9003e00041e2401f804a00040118c1118263f2c01b8487003e5244040401f804a00040118fcb006e121c0d9844907d63fec0ee801f06b60aec7cb82412bc630f47d58fbb046a0b74105805915c500de012800100463fcc01b81f51f5633e41ec802b15de074c7fc85c501030fac7fd4037804600040128ff308923a0c01783eb1ff633e401d83d90c7e3eac9a792ab0e1e0cf48f2848d2d6e06dc7cb40238892008c01b8071825e00cc12e82e0806f16fc01181f100e211240728487006e0f74040810b08c64be4361952708d900de00080371f8d020601181f100e2000406c81d3249e112401181f100e2000406c81f9187a121c0ec80cf00d609d42018fc905ce3e32038c023000207c434440238b7a000403880230b7e3f1a038c0230b7e00de00081a08047000401183dd006e04bca2780ad040e16f461e803b01b2074c02b840b15de343401482351ef24bac7c6405783a600ac1f594a907323fc201bc5bd00460f74000807100ae00ac01b83eb0101015e2058e7702863e7201bc0010892008c1ee807101ca151401b862703c203b4217805703a60fac1c3897e80af05340728fa509da0cf44b8403780560f740008057006d01c61b280711cee3e747c6802703a64bc2038c02b01b2015e0e983eb25e23e52011c001004500de000864a804716f43444011824a0d02000c023006e0004008807105d6171402b8025011e35748ae916b01a2138c21f408f811e0fa409c80251afe449c0688395021e0e34292407180e200dc00080110892121c019812f04ba0bfca48408f804a1532038c0110b8a00dc008800100460bac04783e5029a02c4051812f00e2024411383890b36171c06240a3804a0bac57580a3031502c601280f31e96430c8b284eb220d028e06883d90056) (ReplayFast.packedGroup 6 0x48c891091fb1010609e804122110096884872125a604f427080e90be6032c75340178b7a023c00b80910002454401280712d15023e00b80910002454400b809100023f048a6813d004a42e46a9818300761c7439192a50eb21df42df914f03a6034c83994c5011e43f406a9028812316f400b8025012200041f5807115e502462df801707d602442de80011fbe35d48cd919f0056074c1ed8b3c8123000400b83eb0b7a436a033c3e91e8101961369210806f0f3c1e68d8a804733ac1ea8fc6803f45ec1ed8d6280370734127401987b62b1a00bc5bd0046009400d803300ca509c2df80171f923e746758fc31f8e00ec0e9801f1f5e00dc00c808f1f7e3de41ea80a2806f3e747e48faf0432150461e85c11f1a035c7e6401fa98a4f647c681a31ef1005e011881d003616fc01294270046005c00f8037011e0fb40334081951e01644f94067a1fe4564040902b071a0a7a01bc025284e019400b85410a1e170406286a9074a0b445118317088602ea00fc0230036005c0129427187242ec33c85c10151005e18285bf004a509c0328033025a53149ec805b002e081c01b801f1a323c54800907920e2074c09c802900af0f54577401f806e08d402b8067003e044409c80c31395019e68192311aa1015e89581a3205500de69690bf20c2402c77d90b68037008c01b80570816006c7e28f9d1f5e30f43b0809100463ebc0128033083204bc2df84b51f8e33ac0c281d3007652f47c68d0d0e3a023c119873d0ff2137200dc057081600dc01280330036458c8608f490096043c1d683ab071a356caf5915b138a032420c812f0e81006e02b814d081600dc012806701321504053808f003617041d282d10225029e1f6863c813300dc02b8067029a102c0128419025e513c2df84b5040e026404780ed03c2029c1c680bf225a113c52840bf823e043c66840a783c20e0c80d84532205026604c83b70115026604c8d1920d641e4884838d03a650ec3914099850e27040ca92ec80cf3c8485e94d91872043c0128033083204bc25a8d2d007627142e7806920c2023c26e4057804a02b40488025015a00dc02b91631ab643048ad804b027a136c144910880af0094019812100b6029c24b80ad006e015c04780670b7e0fb4040c1e101da40ac994912b15b6170418b405787da009405694d922ae41d487f813d071a0bb201bc025006604b4a6293d900b6081c040840b006e33ac7ce8f8d00ae3de201bc081029a102c0128033025a016c9ec94c5013200dc6ad90c120f640c48ad8f49039a08d408889cf047a274a04cc4190b7e52c40a8931b28a612d407684890fe202641a4868f01be0384b1384fd24f214d4223847c810300940568091004a00cc096805b040e4f64a6280811ab6430483d903100760734611839329b9020601280ad27b2531401bc3ed006d015e11a906f23ba272a01bd1570fb641d481595bf2871008e2de8023004a509c02b85bf00ca020405f912d07d60fa4067401988720f1c9ad80190b5e00dc26a40cf80563fa48d682051ec102fea1390a681030c14012806500ae16fc0199427011e4f6413080c50b820fac02580bf0102041c0678c3d1f2a09cc7fe41078b7e4ed421c83c726b62ec429c85af0a6a13542fa9299083609ec0f18a6b0c1e3dca067c27f0096020401581f9019e04e4829918509964262067c03b1e363db410581d3184502067b080b10102423a05fcfa90aa202a42a88c39074a1aa41e280cf05a22d3a054c6a9074a0414168932e80af0094a1385bf00ae03b40f0806507d634e467b8cdd1afa343c6c581110a0a073c4f9812d00b20ca45474017a76a10e41e3935b1762067400b85350bea106c13c80a880cb00cc9da812100da124c0dd844100b650d408392c525ee0cc420d931680af509c0a4808f27b2045c1f58d3919ee3374692804b027208d41334037937202fc0a540238b7a019401185bf006e30f41f58ff71f520f6c02b4037804a02b401b402380ca00ac2df80230246066c1f590eb1ed246dc0e9820582720f6c577419b829a16fc012813d07d6012c0a1808f03aa43c47b6819b075604bc8d641d5a2121c7c931802b00760f6c9078b3d295a40520cdc1e121e23db489683348287442438e873d0056050c1ed8b3d03a6561a0a1d0f11eda061484c412380ca16fc01280ad0246442438f926307d60fa4058c02b235a02c4871402380ca16fc0128033025a53149ec805b01da008c1f590eb236e415484a83db2ab9008e1f580230056106498d8151089a514c244869f01320d243f882050192589c27e96e70a6a07e2091c3eb0931008e01d91090e3e498c1f583e9235a0f6c01140b187b64c12032c5bd01621a1c0128065029a0fac6be8cdd1b0a34e41d584db009604b42ec4065804a00cc090805b040e0fac6be8d851a72136c032804b023a1b2424a8d6880cb34e4a2d93d900c902c63438025083204bc25a944f089e1704008814d016204e41f58d851b26013469c40b1829a33646668ce1067a0136270839314ed010626d9226804b16f4026881d0162010402680251d4616fc76381d30076034c74b857d038a5a22041c3d506d901060588027004a013401d800100823f0485c850d0106452c08d85bf229e074c024871525a658342e09154810702c4026850d0002121c0ec9073034e40a418094ed1e82))))) (q (q (q (ReplayFast.packedGroup 6 0x364033816b013a093c1f6803b0046005c1f1872901d23bd4769842b0216047475e825f878e003cb50424f802e008c8e083e31df102760338017013a00cc1f6816b01b200ec011801709b604f4884872125a62d34127839301d2042c02d820704be0fa4883425f81b200ec00b82eb298a4f6484f846b20b5093e8e382eb1a9d05ae1f6816a8457005c0118ecb07c645920b5c06701b2008c00b816b2306462c26d813d07c64424769872105d64b4c5a6911282d7036400b80230b8e17248de91c309b60f8c24a8ef51e3e4f640ea916e80cf005c1f680670b8e05aa033c3ed003a0364011801700ce06ec10e8439231e462c14685771da60904842854b0196069c130822b2079019e1f6801d01b2005c011824f09ca019c7b88f530b8a1fd47b78f4b00860f6c1208f1d046a2c5a033c02300ce093e00b8850843b06ec249814b8a12052c26740d9802e03620e1c02309ca401207fc3a5258d02ee1f580ba80cf044409c825e803b03fc011801d0272044400083ed075a019c86d8d3100765a7c75282eb215202d43494067803a008c09c8111075a019c0008397038608742e39048843b008c10e86bf003908760008023003a044409c83ad072e506c38e873d2416070c10e823d8b8e353a10ec2eb0b8e3b7a0e1c01d004604e4a0d871d0e7a482c90483ed00ce00048228edb1aea3ee40e1908902135314025401d803a0004791810905ca00740008d310a22008c000801d1d4a046c7918067201a04242ce83e301ca435c24981b70482418c11d8955024e123c10790a882130fb400085e4817b00ec08440a387d63b0200ec001003a028c1f68f5a814700740518067000202f40e1821d28b6400c62c9088843b00040258c59203d070e97487230efa08e4011806700020fb48228155839a03da05ec01d0002055200ec0a3000202f466a8d1d0b3a008c0008b71003a15dc6a181bb0aae35c205ec0a3017a08e4011859d00024ba432a81cd0e46032c3be80f703863ccc1758e6a838700040e18e99003a3aca0e1c2eb16e241b205ec06700460004785900316e215dc74481bb1a0e0f8c82040a380ce00041f480a325d21c749048fb92051028e1f480011aa5019e00080bd0386019c7a08f2319aa19841f68f590b8a3d6a033c00115be0fb400085e500ce008c0e1813928361c7439e92d105b6000458080a280cf008c0e1813928361c7439e92d100ce4f6400082dd07d243f20e1c06727b2005c05e8023000243747ae911d075646740e1822d063e068c17a82412116082c11a863a8387000400b83ed2345019e05e800100ce070c011800102720874003803b2c9a093c698421d80460004b4f83e91d81070e00b80bd0046000405d8edd1aee10147ae414b8922198c0d940bd87d20fb419180350046000400b90fd017642e48a88239045a4e7417281471d8241cc12080e51aa6032c05e411587d6354a07fc3e90175037600b91a281470fa4839402387d2008c0008fc081370fac6ae407787d63b2a011c3ed004501d6113857718a2010c811814a8047026c07f80dd07ce09b497487210fb21c7c3db87230ffe1df40118239002e198463681d3280209542b18fbf0b8e3f3413382e31f8a084c9ad96c71f19008e13680dd0046338c29086611ef1008e01180dd03c209b411c807525d2073438e92091f7201dc7fb8f9301463edc10a94e681470baca2d840d1cfd01de13680dd03c2008c03a92e90e3a48247dc87210fb21c8c3ff81cd0052005c3308c6d2c1e081c2b180771f1e171c1338f9880ef171c25b82011f9a1acc26c8ad480eb09b411c80dd002e33dc67a81cf00ea089c03b821519d20bac2e3945b195a33ec61e8115014501de25b85c719f608043598a9280eb073c67282410ee6082454c8a830a92165c54e402381fe037413680231fde19847e2402384da4ba438e92091f721c7c93180dd005201d40e6801729ce158c01191fd0cc23f4c0e18f92804701dc0118fbf0387010c3fa40dd8b8a037203bc0771ef1066611c92e908d23154391871f0d5e14a43be87b7099e4d6c215955b1faa3ec40e08fd6818f05dc10f8035048a503414b92d7262606aa049c6351f3901be0bb821f047a0872022c46702ee4bac10f96b1006a4f641379101008a4b7c9d1902325ae06ac049824503860662022d3010b0204fc209806f27064f440638435008a0a8c9988a2e84df1724354426d87d2041a133c6b318ba13642948f0109810566272815884c313941c98b1484571c341d2831f0376124c284858f086608ac938929d2941097e1d68396815702aca00425da73a089c2bb8b3b2d0a4e4c2cd424fa3be506a11ec3330915084e175822d040b4e7401a814683f308ec2d1941283c73f1c1c9916c834711641fe40bb802e02ea0cdcf211d465b8c85d41959de23aac32d8ec8829753ec1e44141a9f234e2091d0eb25d246f208fd0df020a04f42634117a7fe0f1a089c4e106a1041e00b8fca81d303a49e193b881c30af49ca40df8aee06ec7b140d7846a153c2e2909e81ab46f484b922920ad034e7b885c51edd033e0dd85c51e9d030e9ad87f52d32071205fd66918f902ee0009152814f35fc6bd8d091a66193468f40a389b2050204cc0171b21024633b8b7e800b074c04880051909024611b81d304a232143bc8009254d023e0e6802924c61d6cab38fb480e3) (ReplayFast.packedGroup 6 0x527c7b38207077a3bac6c1811b2971019e00d80030d560072030c01b0006008c00e92050e3e1edc39187ff007e08e400b809d00c25004295860b0782169c21586af043a13540a7929924e209846af4061813a006c03083e9000608e4011916d03c63d1c272951e80c3180c04e89e30036000c011801d240a1c84969871f0f6e00fc11c801709260874146842b2ab61694357916d1d8e134c272817a803b278c2e3806700da00740508d66803b019c03689e30006006c11c802325d21c8c3be87ff003a462427283932a3e0954b708f4f019e07342bb813100c1007600e806700da278c001801b0472008c00b843926b64e3410e852900ea566c84e81591e31019e03689e30006006c11c80230082005c8c085c71b064e348dd92e900ea13941c9871d0e46424ca8f92090efa3ee4aef8f6700ce1482036c9e30b8e01b4001801b0472008c020809125d219840e987230efa09541c99166812301b44f18003003608e40118041002e35946c4938d09ca0e4c03a951f0482348466c864d1a164e74191810b074a022c105856480db000c00d89e30472008c00e8017093601b404e8091014235b46a08bcd179613941c9951f19a6080c1918324814300744f18003003608e4011801708724d6c9c687f5043a14a403a803924061c8c3ff959b1a5205646654091813a0074001801b13c608e4011801700764ba433081d30e461df412a839304fe0bac8a48439043a3b34b4f8f4c80db278c00d800301221dd48f292e90b8e008c00d838d05f2278c0018239002e0e94050822707fa01b40f082150153073c54440a185f20e941c6811d048209842b2820b1a510246011801b071a0be400189e30472005caef94ef04aa074c2e383a500da09041308d2880db0be44f1801b0aee0ff40dd8d1303863322030c5210646443a00dc06d0122008c05a810509ca006c088813907da0eb469c94d71d55006e011849b016a024400d806128b60e42030c091072201b4011849b016a00740548091003604142728003002e06ec249821d024e10e4a5580bd09a604dc030872125a6034c050838524e205b414b82d30236154c15740d38596071cb3340a1802e02d4054821d0046126c048801b024e02f408284e501420d5205ec4cd281251fa050c017016a008c24d80910036049c036810509ca0a3c1a99409147a046c1f68eaa80db008c24d80b5003a02a4048801b020a13940018017006604b4a6293d900b6034c05e821d289601b45228101099a0cdc198835508f2028205ecccd1e563c1c05e8f1281a7005c011849b016a024400d94c5048204b408284e5000604441f694e9140d024600e80a9004602d408284e5002e126c2e2831f01220a341758c3905a20e9433b8b7f26de1a9c92e84290c1a2de45358b7d0a762dec2a390cd04e23ca2048c0910152008c05a810509ca126c0698c3905a20e9409a8677037616445bf40d38122049c06a802301a60fa4b4f803b1a5903561f48ea2812303542e28023016a035c08284e500b65a841d2859918720b4404840d781520074001800f0fea0fa485f90b703f2418206ac0a9004602d408284e5002e15dc88f81bb002631440a785d901a70fa479040b587d20fb42e390c08153010425e40678646022a020c0670082041404ec3e907da171c40e404180ce008c09e80030d664f0402087d70fba1cf43aa8725016a50e44138c39047657f46664067804604f426d84b70006005c11c941b0aae1c843ec93c100ce353c04e824100ca516c06983ed0151034e01183e322423382054c241298a3bdc66282130abe3a4c0e68a54813b000c0118557027a506c39087d92782019c6a7823909b612dc532814d288249c41f6812706462c545038161132658fcaab82eb1e7a364c82e81cd1535019e01184db000604f42ab8239096e005c033824114ca05341f685c70b923c7c19181e1097e2a6a033c003004604f4a0d872125a608e426d84b7002e019ca6285c70446516c0a68a6514ba0fb404e816d2a3e046c737409d849a29542e48a7a80cf008c001855707da3c7a032c37f28460912001c003002e0d2a00dc5510151000e1f4800300360364011801722ca136c09e91090e424b4c5a6910705d659f2001c01b00ce036400b806503a6000c1f48f4b092605240418029206501961f4801722d61714b3e401b80360fa4032801722e617248b5406580460364032803b2d3e0fa400b8f4b00ce03641ea806507d208ac011849301290196032801b00ce036400b8eef1df2172477981d3000639c424980d30105000e01d802302724d94001805680cb006c03380d90046005c25b84db027a0f8c02091090e424b4c5a68065029a39c413183af0d7207a40f3824114c9019601180d907c6005c26d813d22121c849698b4d1d7a1c7c93184b700ce0c8c74891fd0455006e03380d90076008c00b8393013a04f41f1910901d20194391810b02223af43be8e7128b64fe474f8e91046a082400d409d80ce03640118017013a3bbc1f68ef50b8a3bcc0e980d30106015c24981391ce1034e0158eca813b008c03380d90076046c065802707d25a7cb06874d0ea24794931937323ce4c6402481cd07da08cc00b80d701a603540dd85771039019e06c803b0046005c033816b07da02741278267237a3bbc08d80cb004e58343a892630092074c2e291b884cf)) (q (ReplayFast.packedGroup 6 0x36040338d78810f0c7c9ce822d08721fd408b85090a2655ac22d9476803f017c11c800325d21c8c3be801f03a6198412a8fc30726171c8af401f8006007c2e28fe6803f00ec9ce810b0006171400f91a701d2021a00fc0030b8a456402f801f010f171c8d8401fa5d21c7c93187230ffe1df401d8239273a042c001839304a6021c77180cb289a129414184c5003d021e00b800305d6068c891820b211901a61758ee880bf005c001805f0b8a46ba02fc017000635fc8ae802b00763fac872939d045a00d40e983db167a52a48d5870f23ca01a40d182590a86017a034c00321ca051c77390910a864fc49b989cb1ec617e48bf4045802e000c0008045232e000c0008d6f21aa17148c9866122950116116803529da513ca7585bd00d21714022406980023f846bb911d1dba3d74a7090dc808b000c01bc02101cd008e0018001006e008c86d8c7318ea35d48ca917929da3f7c025838d002e468c010823925d21c8c2e4877d234a5894aef8255233642240e581c5037a121c284843d2582146410d4023806e000c01190e31a72433ca76903901423ea402590c121d63cac087847101b6041475585c90121008e00b8035008a012c011821f02ee5ac4034944f29d604fc043809d01624b0496b85192c5e2f7414080af052a031cb0140b182ee076c2b481af056a4d24256409d82ee021c34e8a7b25f607f4b019330810f17ac2bf957e80d301140258017000635f48d98fe925d208e41c687230efa01a4a7291ac80d3000c6be801723664ba4391877d008a012c0118fe9071a08e401b917d0b9246d4b1282552352072c9f692c0808b00dc00194ed27b24fe41918fe91afa45f4772810b1ec24fbca46806b138a1c7c1fd915b2352498c535935b0ac202c2011c0170006008c6be908f236600ec10583df18da46d42e491ac8047011401b809d071a01a466e8f1b0076008a034c037008a027417c8017025256dc246865f0522515c1fd8069014235a4768918b010e28dc97440a197620cba04ecc3d181e0cbc7ea404581de0be40018045211e17ec1058fe91e6e03c2022c0170c8a00dc0778017048202741c680452bb607ba04ecfd50ac63e5481c80fb1fe10116077838d03de082c69294e11d3900de1dc8003008a151400b8037236635f48718321063500de05080450a8a015c6ad80370139015e00b83d500ae43dc8608fa90a5600ac9468b8527f604e409e81fb284e199a02bc3d500ae53e48b740a1808a000486d8d7507aa53e406e40578056074c3e1931900ae3fec387813d1c0646f204ec141013101161dc80350392000c00080451afa02646c58d391aea2f6ca76859d047233dc025838d08c2481466087230efa027424385c9036607fc16695df04aa016469281cb25ba4b0430e821a813b0264902872125a61c7439e80031afa53b40258119071a2f6c0008d75007e0ee401a8d85027a4a4c074816919ba364c06481d70c8e05e41fb4045813a011404e8003000246b4878919f284e3bc48b48027079e092a022c003000216fc2e4881d079e01148d1919501ce53b4243817f012a3b6a022c3cf007e00d400180a1236631dc87191b51fd24ba411c83930e3e527c9318207289a016c772812d074a04845898045048102861e7942729da121cb1181ff0e1e04a40509663047e06647fd40a19dea1574755409d807e000c04e91a921d6005ca7691bd0246458c7f8804b0e461c7c1e7838d0efa498cb70944d040e513c776409d813a005c40e85c900560f3c05080032366438c31691b4814353b40508fa91ff6158c7fe82391436527a050c3a5027a0b5c1688a752c9650b450c409d800646b4a76801722d23fdc02591c30056006c0ca80ad012304bc975814280db1c8c3ff8b8a80cf0e4c359943909c21c8c3be87ff0faa09541b78c5c8047082c1a7401d8046000c000801d208a4134a1384871a1e3a3c8188f85207240ec030c3cf012900760308003000240fc0f8801c80c3000c00b85c50a420184807904f1a12198481540618b8a148400b9427090e077415d81b304820d6c03090171f0e3444748902529c23c42030c06119fe34046718cfd199208e41c6820b03dd0186030900b1ef23a1c80d94e11e1101861ed86611eee3a149f88f06808312c4163957c8047008c7c280231a1e008c82a801720b64054a1787210fb21c7439e8003209a40c40ea8521008219a496a85c920b901060009045000641348188c272816006c787832f2075008e0018023002e413c807902b00823422011c0170046405c82b90331f0e3444884802b0e3e498c2e2852100ba0eea011c0231eee008c7bc804119c5008e0118d0b205a4044020c6610bd1008e00b801d0046010432f96e32c3a1a5c9358e851d2609fc1d286b309c22e02020c0670082018473240679d0a01860978419289e166425a4041847250bc39087d925aa01042e38e92808300cc09782eb0832513c88f9247040e402407d8d4e8047005c00e80232016340ca1781b10e3a40d439e86972816197c7844023805e008c020910d07b617a2020ccff177a3414a17832f0e3a0b7c6644023827a006c9088cff0e3a1c8c39e87d52816332432f866f0d2e0ce4689401d8006000481f8053208d006e01783cf2219000e4f185c513c6171c030801b0006008c00e92050e424b4c11c804100ce46ec27283932a3e) (q (ReplayFast.packedGroup 6 0x18eb1c907c80af00740e680290076010400b802500363ed459e87110e1e1cf402b90972072588c8424057802e009400d803103ba089c2bb944f0d623bbc079920b1ed5010600b8025003600c400e81810006000402990dd1aee454c0e680290082557459e908b03ba4672020c3db0b8a4682012c02500ae08ec00e817500360604018806919ce00ec031871d24124b0c0c481f3040e30e416d944f02661a84020406980d2009402b801d02ea00c47dc82090ede1dc43ad872323ea4ba404e406980ae0074012866d01f200c202bc01d004a00c4034809919d63e3401480f90b3a1514b0780571f7d026603480250b3a00c404c85450cc25b44676805719c90266012859d0062029c04c8fd300ae3e4a053c069003a009401892050e3e498c8fe809d8b8a33d2034c01b004a00c46738f9d1f1607741138fa5289e39d403485c51f4d01a600e80290036000c0c080530a8a07441ed968f15de0684050833c804b006c00b8025006200747cb8cf91f963eac0ee8577005207347f985c51ff21ac41ed859e804b00c400e801719f23f2c7d5955d07b617147fc401b804a006c033c00319e1009601885c50b8e005c00d801d0302000c6bf8d331b02029c8958239008a0e4c2bb8d7904aa06ec3ba8cd723ca19aa00dc017016a02bc033806922121c843ec92d3027a12dc04e803100063a9c05e81050036138401281a5023e042c61c842b04bd006e001801a817b171c018401ba176006c86440b5815e019c03491090e421f6409e809d007600c400e800305d630e427c906516e23c9496a8692815f019c03491090e461df404e8031003a000c11c8655008a0554065823d05d602ba034c09d00ce00c400e8003016a073411c865525d2032c391877d0b8e09541c9806905a102d604e80b5006200740c08003018e171489581e121c242ec05e850507b61fd49ad8211158d031e00190de817b4384b4790c8816b019c018801d000600042e390d52332073411c86bb25d102be2e38ee8813b000c8ae8003013246bc00e90e5039a019c014803107b6557459e8aef212246ac09c80de81331714018406780ce01b600180171fd5019e03380031f45019e001801d25d21c749048fb91f2200c42e2801d0062167400180291fce583c7e78057a71a01d2018c01d0006005c01890e3236608e46be865525d21c7439192090efa3ee48478fe9019605540848ee48063019c00e818100ae028440e8a1f029a01b4018809919ee3614022813d1b2617240f080ed1b1614140fb403180da015c03380a1143e005c00e809d006246f432a84d70172032c84a94c51dd900c6018809d80da00740e680170c4a3fea018c03b003a019c02b806d039a02842b6871f24c6064c06487210fb22074018833d15de0f6c00b80cb013a470c77a85c929fa471c2158102813b00ec00e806700ae01b40e680a10ada1c7c93181930e461df419e8a1f029a08e426b825502660e14095406d80ae019c0508a1f103a005c00e818121ee34e47d48f2b21d6075405a405780ae34e402b806d013233dc04e801d240a1c749048fb90e421f640338cc11ab6349409796e3284e1064a6296d119ba361400a84b51b164b542e48172813b481438e879b0e7a007404e80452816364c66e94c30cbe012c194866f04850276033801d240a1c749048fb9013a0d1466e409dad3a04a41488d251b0a1044023406d9ad2015e00b801d00ae433c8c581cd04721954974871d0e4648243be8fb921063f5406580f702123b4202bc06d013a43ac03390c1079e005c87b80af091a3cac7d48057016b442487887210b921f6496a8104815f00740148067284a3aac8868fa8813b019c86083cf284e121c75580951f5101b600e81cd0052005c40e91fd079e1c3c9a18aef23ca380c7fd813d0245019e00e8181000600048ca801700a6468a02fc2ad0536038ca49404580da50ba011c2390525007e9c996850c29007600e8035004608b49ce96bf002e011400f94ed289e53ac22f85c50b8e0e94048805f013a021c03380b0813b02bc5e14067803e019c9ce4073859a127a02fc22d2d7e007c04894ed002e00d4a2785c529d64e7404e8073016a021c02f40b1a4e60d8c05840b598b6312c3308c52816349cc5a486368123179c2f685df0bd607aa039c01f29da08b4b5f85c7074a171401a944f002e117ca75939d015e021c0488035045a005c00f85c5273a53b4a2794eb08be5afc2e383a5015e021c9398073033e12b2039d6bf003e00d411680170b8a4e74a76944f29d6117c2e383a5015e021c939869b00e62f749f4848480e75afc00f8035045a005c2e2939d29da513ca75845f0b8e0e94057808724e612a434d85f5016201cc21b40b1845a171c2e280b10b2a101a058c01f045a4e74a76944f006a53ac00b845f2d7e171c1d280af0b8a021c939848524ea16540d440af8c620ab414d82a70bba179c315828101c60bdc24084ab0605027661c809d17fa300c16180db187d0276043805f012317b42ef81ea810f0da40bc851303ca14dc1be81aa80bf49cc02f863700cf12a4222405f8a364c3c2ca84ac803f171c001801f217634cc2e290e107b63e8c02f8017273a042c082806721be021c17d821307f9019e00184710ad6009200fc003003e019c2e28d7a80cf000c00f8d5519e2017c11c80170a8a5b446b185c7010e) (ReplayFast.packedGroup 6 0x1c749528419025e12d4337801b289e081c032858d09fe315429483eb18b200cc0a892eb275e023460e815a80cb008c01880572dc615b438f92630e3a4824a278207083204bc019803b002e01940129033039a00a4837804920fa03249d896532d910196011812f2dc6006ca7692eb07d6015c00b8f4b220e061483e4057809a00c401180790036005c0018063025e513c20c81f5040e12d40c1866f0e3a1c8495287d9004a3e740cd90c325aa0414a5885c9187242fc2ff90610b1a087c6f3404d8002009485c4031806214c400d40318062011600d8001022900c600d83eb008a008c018833d096e053402b812f289e106425a85c9089e33ac0268d5e80af000c6aa404580620cf400180251aaa008c022823900361614a27820719d63564a1f80410976072c69f82291a05011600b8d5c8063008c00d80032dc60c72011c01b0002015c02280312986009403380231aa634b469f80a11aa20a2c675402380ae019c01280310252006c00080232172028485b8065217e0efc1ea900b25d60fe2032c5c90089008e03392e90e3e498c01180270076009402280570062530c03b80cb00ca01240e985c9220501de00180e7014217241ae4067804a011402b80312986008c00b90c31aba441c7e58065871a046403240318062006c61e806701d6015c011801b002e161401d80272212032c391871f0efa498c02481cd004a3c247a594ed0472175a033c031008a008c7908ccd005e44341ed85c91e5100c600d80770a62008c03b801b00ce08e4018969480cf019c03bc02300d6015c00d8585138a036c0868077004a16e4042cfaf29da0f2a03bc01b07d6041a036c0bb00350116012808500ae006c2c2806d011a53b41d28093096e006c00b82d1008a041461c86b30cea13845c0926b16fd011609e801b00ee0114446408da06a3de4022900a810b01b40c0801b0b0a021462c83cb008a357a042c057004604147ce8d2d0226138409e803b01963c84112879720c20464296407784fe0dca036c023002e3f2c8618d5d036245ca033c01b002e026a031c0630035015e0338057000601b47d18fed0c5a33c2033c0570006019c2e48fe680cf015c03680570046000c03b80670c663e8a03bc05700ee000c02b8cf080ef000c1ed8fc280eb005c001800101ce465a02bc01b00ae018e0018a3280af01d4011801b00060114a1782390e461c7c018877d24c64c9403180570076009c0658c590092074c03b85c90a420c8c7af40779eca0c8c828406380ea04f4011800321fe353c031802f221a0f6c2e4912280eb006c00180170631019609e80cb189e4422031c003003634cc6a282190081015e011801b000634cca1782390e3a00c49048cd70646516c6848c491a3d01061c68372806301ac274402380460d1c00d402380461a2c00d40238082015c011803107260e3403194ed1d620b4433085c91d71018e00d8c591d0e3a4c33085c90a410106366801a8047006c001808d00360104a7683eb00463a8a02ec01b0002028a020c01b07d63a1c0208ea28047006c00b8ecb1d6239dc10c802280af00940018ec28083006c00b80770036316436640318036005c03b402587d6006a00ec48705860afc042401b8062006c0328057033a010400b8025003a17142e3805d0052021403190c321e643b41ed8a2880c700c400d80170082015c0ce80650b8e02142e2801d0302018c5d8938d00ea02640d9809d0d4216642549225074a30e4a27968506110276018801b0082015c0ce8025002e01942e3808500c62ec404c81b30b8a4e3403a805d003a06040f0809d2b2212d42f08419014e08bc1d282d118720314142860103a227b2053d57d00b613cc3dc409d826604bc02c815f074a30e4062830281330f942b985750b22587a042c487058601cc07081b280c7017401880570b8e04142e2801b00ca005c012801d08de018c0a6880080cb0d6c3584063a17a432c2ad90e880bb00c42e385c500ae005c012801b1a7634b469b805d1a5e07e41e6852b1a2a4a340ee813d1a69017600b80571a76041402080250036028481c814d199a11bc69a81391031015e0208017004a006c018801d0302015c0318d5d0b8a171c0f0805d1b1a36540328d6b014240e4079814d1b0e138452a4065802e009400d8031003a00fc1e6838b158a349c27081dd1b0d018e02b8041004a006c018801d0b8a171c031864d056e363c6b380452072360a031c031033a01042e385c50472015c00b80250036007403281cf00c6042c0348d29177e01149738d2080d306742e385c503ba089c2bb81b7223e2bac04886b10912004c02f807518a255fc8119475048a1784154829701c6111ca4a4065804a006c0188d231b1e07740228d8280c700740c080310b8a07842e38057002e009400d8063026604a402c8055074a0b445448a97042a053c042813914a1018e00e8181006217140f085c7002e009400d89e913e209040ee82270aee080403286b1139e20942f84057804a006c018801d030200ec0e6806300ae480c11c86550e4617142e3877d03c209540b082d102ce04cc4f84063803a073400b8025006206040f382350412069c12085c503c22a6c541816300b227a202bc017004a006c01880570b8a171c03181dd044e15dca2786b100d20f6c765917303624592034c017004a3dbc779818b2371)))) (q (q (ReplayFast.packedGroup 6 0x5dc05b8bb301c60b5496e400180020dda0edc0010cb9075e0008df682fb00040be41d580020bca0e4c00109dd071e00083e0838700041c041c1800227fa0dec00117e906c60008bf6835700045f641a7800236da0d2c0011949068e0008ca683430004725419f800238f20cdc0011c2106660008dd2832b0004705418b8002325a0c4c0011c1106160008be8830700045f5417b8002369a0bcc0011b4905d60008d9682e700046ce416d8002367a0b5c0011c4905a60008db482cf00046d84163800236f20b0c0011b65057e0008c8e82b700046d74159800236e20a8c0011c1d053e0008bf28297000470e4149800237c20a1c0011be505060008e38827b00046ed413980023262098c001176d04b60008dde825700046ec412780023772091c001192504860008de0823f00046cc411d8002324208dc0011bad04560008dc2822300046dd4109800238fa083c0011c91040e0008da0820300046d440fb8002368a07cc0011ca903de0008e1281eb000473140f3800237fa078c0011ba903be0008e4c81d7000470d40e980023862070c0011c41037e0008e1681bb00046e240db8002373206cc0011c6d035e0008e3481ab000464d40d380023812067c0011bdd03260008dfa818f00046e040c18002366a05fc0011c8102f60008e0c817700046e740b5800237e2057c0011ca102ae0008ca0814f000472340a38002394a04ec0011cad026e0008e06812f000471d40958002397a049c001191902360008e008117000464a4085800237d2041c0011cb501fe0008ca280fb000472e407b800238c203bc0011ba101d60008dea80e700046f44071800236fa037c0011bd901b60008de280d70004722406780023982032c0011bf9018e0008e5880c30004716405d8002379202bc0011769014e0008bee80a300045fd404780022fe2022c3e90005010610f944f01e900ee12b808f0ef100c60008dc6804b00047174023800238aa00dc0011c51005e00083148007327c000c0030036005c0118001006200ec02080251af22f4c2e480451a3e06f402382070432085c6a28d0927f24f64037803502ee14242bf933b087610cc07184270895011e0188025000600ec0008041004635e467885c91b020e4c00b8d7f04725b841b9949f0eea04dc6b1878f0b4101160188025000600ec0208cf10b9236041c9801b002e35fc10694370eea5b82012c03b0006006c00b8319006200ec00d800318b20094815802500624ba4391877d0472010401d801b0b0a000c2e48fc322be17541c993f906464f640858f431d86032c123404180360fac01d80031aaa00ec00b800322ba0104001803b22b101060188c550a5208e401d80010046000c055915726b644fa01dc03100361614022802500ae0214020801b008a00c402884690d5e4b3c09b800118aa14a49ad8057004a08e4a13858500763ac487d80cb0156440c2e4805280770104000848700360114018805108d21abc267843318b200ec012813329da545c60d9035008e0e4c0f6900080a300040208487258a006c02b8025006234fc5e2813328ea40e4981805080af015c0128045008200c4000801b19d640e41458d5080af0be40128031008a08e400d858525d2115c391877d264a01fc31a405383fe09fc0858282808b00940228041090e0004a1380310046005c05f8ecb18d6441c6ae813329da51d401d9033260601ec83e40458082121c00094270062006c00b858505f200947658fcb1aba40e4a708027228e3d2c0418129044245aa020c041004600946ab40418062011411c801b0046010404592e90e461df40e0932508ae008c7f785c91fe9011600d8023002e11ea020c0230036005c23d94ed0062008c00d8c5907d640b2018c01b0062008c1f590bc807f04a42f189fa8063006c1f5819d00c6000424392c5002e00c4022803f284e3a8c7ce8d2d012a032c1ea90bf0b9201040828073009a105c10d847708ea09042e68995103e264a026c14b0365011600080632072009485b40418002018c2e4801b002e40e424394270b0a4f6c99c95af052213440e380550d4a030421d92510bc2190c225807d24ea15ba018c0630002008c00b90ed284e121c8618ead1a7640e47d5806121a100060018001006243540008003006201d400d8017232e010488a8d6f25d2316438e903f0e7a4f641918ed707463d52020c03100ea006c00b80030002465c11c93250eea47949038d6e806301b4026800301ce014ca76804100ba08e400d80230b0a0004022803b004e4ba4065871d0e461c7c389877d24c64c94024808b03960c040188f3300d617ba018c00300da039c026805329da08e400d800100610106036800301ce013411c801b00a653b4000812f25d6025c018c3eb0cfd008e00d80170002019401183eb22a5008e0118031289e081c0fa806500ae006c001800100a6039c02094ed1df900c603280230062015c25b801b002e000c00091971fb201c411c8c590e4640fc3be93d9264a4452032c01b002e000c032831900360fac02b803125d21c8c3be801b18b208e403280230b0a000c7e1902b27b21752032c0230062015c03c84b70036005c0018001025e513c20c96e303ea081c2b6814d096a1c7433792a500ca08e462c8c5518da0fac2c684f100ce090453184090c0e5a5c3e04067804600c402b96e30ada) (ReplayFast.packedGroup 6 0x6e41ce81af06064e340b680e127f603a2021c153008601161ed83e9020d010e4d78b6302ba29d201fca9715720f6c2a74013807616740098b71040a000c007803f002615dc0dd945b0b8a00ec2ce912d03c2171c100827f074a2a24560806f0d66015c35880a6807f171403b85c70036000c1ed800f0aee004c0dd80bb28b6037401d859d074a080408d838f04d5004e00d83e9007e000c007803b00860124009806d039a171c06d814b071a0e94a888a88802700ec024803f0aee000c00780390b3a513c0ee85c7003e0e9410080130b8a07848968a91150a2a245498605062609fc159403f8006003c01d859d007e010c022804900d207742e383a500de0804168805b0b8a078489683b315821b4c55f405b8aee004ea2c801300b612a40db406982960854036404982ee0122022c0db001e00ec2ce944f040a0112021c59d008604cc2e28069006d010e2ce82130006006c01d806d0b8a041c2ad8043028101be6a7821500dd015e1c984e515761714896404581ba08540384003803600ec001944f0089012609f81b680070474024803f00050126007803b009204e41c68057026216742e280370b8e02641d2807f006a021c0488081a68a02c203fc07f03c2048c0e180a880931714049801b009253b4022404980fe003c0f08123039e00fc00181332c3a0aec08e815f0156053408683a9139d00fe1f4801b81aa003c01d859d007e0bac1de801b048217340a1803101be05a410595a905ba0094571831f05e9006e040800f007e00c40f3807900920e34175859d0a8a022400d968f07aa14ac096853f0b8e0e945b2408980761674021403f801e00ec2ce803f010215140e98089060e2e1400d8043808615dc9c681970791022601d803f010215140f0800f03a6167412085cd028604b41048a82807f00fc040c5c500f500fe01d8035273a16740a3800f0a8a074c040803f006217340d5801b010e171c08b80d908720e4c012846504a900fe01d8035273a16740a380e5007d020622e960f004e030201fc241006214342e6802307ba263a007c0d3010217140a8800f027a04549ce80350076062c0ce859d289e04cca758091028e30e42e380d302c20bd406783a505a20f6c16e8b46801f1714069859d0302003c01d818b03c205440e880890a0a0f6c04d8043271a0f246418ac6801f034c045809b007e04541f481952dae04cc350800f0b8a06540c0818b030a06742ce81e102a200840e8850507b60f24ac88ac70a6e4dd2045c0890b8a054201fc115019e060401d818b1872083c069808b02e6071c2e5811902c20fa401f8194811700eca27808081135a3c0c54037893600da01dc5c50076062c047815101a6074411380cf045e30e408a820729be0ec4003816107d205cc17295b5032900ee0478227045e081c04f85c50112031c0458149019207341c6850507b600ea04fc08f044e08bc103859d01aa173406f80310286038c9af4089846e3ee4326876d00fe01dc04480e0811f0164113822d007204ac0be8123027a081c2e28521000b0f6c002408d87d201b2040c3e9032901260a180df298a040a01cc3ed0033005c04283eb003100a61e7835f094900660148049025e04cc09481e3003204b40b4803101be040c10c838d019657740a1821f00720202014c049025e04cc09481e30052167404283eb00f605a401880df02060e349fd84b90036030c0124049809202161f580d2809301240f1802900320fac096807b29da4bac06f80310286577422e81690142006a024c3eb0052006409680d329da037c018804902320724b71810280931674975824129da1614024823702920e343118a1d0b9202340ff84e1016901262e483a505a2281201cc035043e02da014c1e301ce005c0108019005204f409080d1025a0f642e4806f09ce0e4c4dd927f23e62d8a014d4ed005206240758219071a00e407281d501f604640248129034e5774042821f0103188c4c240498c46256a01cd4ed01d604bc25792eb034e5774042402981a20fac2e480d329da037c1c6858501b20e94273850b29da037c09784af02fe4bac0b481eb004900660c080290a8a006407380210006065408483dd011d0066014801703c615140c0858501da078428181d1007200640694039877e07442a281810b0a03b4281821707d62a3c326801b028602040508223039100a61f5803900c2034c06a807b042e00c40e6859d0172050c024802908321e7ca1385c905820534012840b10320362014c103019600a2024c25704a20e341c9823301be027c06c40298052060c0d581810eee1de43ac92630092002401e8191031a006c27f81db2c5a04cca3a403987d6039c0f4801701aa034c01180b9039a085c01485c90071027626f84e7013900e6068818302860364273839304ae1de43bd926325a64c34024817102de064c01c83c703de08c423141ef826e56242054193832603520f5d5a9028505961f58030811f07ac2c28545011e078409181d3038203b4563408f8a8a0fac0e782170a0603540f0808f151601643bc8ac513de059412b41ed87d6008a0f5c3eb00f507a601b810683cb53b40eb41e387d603520c9c3d300350556107950481c71db4044c77502a900b61348119005a08540e680cb000e02240c6872d00121c54024400781961d743af872d0e2e59cc0038192816f)) (q (ReplayFast.packedGroup 6 0xa4ae983eb022100be1f5806a805707b403540238006006c009849b0042032c01180a10056009c00c800903360444089940b00ce1cfc2e49263189a018a015c5bf0b8200bc01580af02b20e6c03e402f829a02f40a88161020a0f6c09d8124804700840098023005e00ee1f5819a805f16fc065819d0056025c0a780af094a055c38882df02b100ae065819d189a1c4439e83eb014606c4a0581570221008e0108013004e00bc24d80190012067c0cd803d079e583ca2680630e221c5c39e87d52816044432f866f06721724033401b8036007e001881c8037006c03d849b0b7e006406b401b8072035c00d80210026009408181830356055c0b4940b23c21d34086840b003e13842e080d8803f47a4081401b8a8a16140818013004a008c26f80cd00420394000801b0232037ca7680d3038203b40f0912d12fd006e00d812912b9006e0a6840b12dd004e0038003090e06cc00f801303b215e40108183103a034c0818143041a032c2e085bf0b56036403d92cf099e0e4c0e981370036095c08582fc803f00c4009c013001f000c0074013800e16fc24381b3000e15e41828021003e0ee4001803b005617040da84cf07de118c09980128057121c0ec802b00064b140ce81572c3e49cc33795af07d6066c032811100964c64af4825a803f001c2df801f0077000c01ac3eb00c5007e001801f005b0fac0bd401f80060fac0cf90390042001c1c3806b07b6100c0cd82b10e221c5438987d1054a11cc088801f00cd00a61f580a2801f0fac0cc4007800e151400780270042000c00c8199034200dc0619427033e4fec0bd4007800e003c01381e9000600b400780270342008440e806b07b217240cc802100d6034403384e713760394097802902fd001e0078021005a00d42e281a10332207424385c92072509c026819f02f610ac00340358006018a016c039004d00a6001803903364fe4a62807301720192007c0270006003a013c003012a0fac06b40218006078c0d2401f8022530c1b284f6803b12cc95b401b890e4b1499c83f10859005e00b81a080271c2428e400f8072276a004c0030072028a003c0cb0051001606582d8800716f4001800701ae0014099800e800b000c07b81a3000a074c2e28082800b000c009807501e203dc0b5822d000a01e401a8007028e03cc10581a30196002400d8003002601d407880f702d60e34116800500f200d4003814701e6082c0048bdd0b8e03d41d280ff081e2bfa00dd34917360b244b940138006001c00980030346001407880cb0302002403c816b04fa53245b980f7039a0e344bc4007800600140d180f1000e05ac00e80f901ae0fa401080ee8017137c4dd4007800603dc0d1939d00ea07340048265000a009c03c82f9000e007c0054009800a000c0d1802700f203dc078801b02d60464004939d00ea0734134800704ba002e0aa80f28013000c00d816b0346001407880cb01ee01e402c802d001201d413482151306388c54240098006068c07b8059005a0154078801b02d60e34002807908be03cc10585c5001253ac0b180c5001500260018008805b072c0e681d300ea06a428b8082803708bc00180f10346001400d92bb01ae007407c83e901de1a841ab835906e20e142e383a709725104356816280431a84b0e84b502c60fec39d401d8006035c15d800e8037000c009c133001303bc1f480d6800b16f4002800300a203e4080804701ae0024007c3e901dd002e16e8af7007e2a1a004c2c50389001600180050b7a035a002c3e90b7a12dc00180ef0202513c17580ad025e08b40b580f701e205340b1807503460e34087813b039a275c9a889ce8007167400d80130482007400280090006002c046811f0d4204cc97c961d00ba01c40a6815b021a50c2001c009000a004c01d80030036003c11b80c70182075c06586a102664be405a802102ce053487a810d03be09244e84021846e58740eb400b8006003c0e68009000a00742ce8013048200ec00d800b018e030406581d702660084086961d02cd00864aa8e2313d1002e0e682092a222a0a004c005003a004c01d80030036003c2ce824100120374093816d0292073410480cb046e2a0c7118980801316741208009046e082c005817500e207341348a8316e62b82005c38d15ca4d4499a8a8313020734065811e801300ac06380c10256032c08c81cd042a09a4003802d031e06341da80090016013a002c00f003600ec001801300090076009803b0006006c007801d000b513c17585c50042031c06e807704160012010c0430b8e008201fd2fb269500862ce8241074a09fc5728b1307b6038410580c8803b5afc01a939d0076167401f801d026a02442e2803700be021c04c8080803b53b42e2801b003a0fa406d401d803a00ec01a859d00260904001801b001e00841f48178804300ac2ce80cb008a0fa40298107010e074c5c2898f028214f493a8a98803b004c00d800f046e07940018013001e08dc06380c1007e059cb5f939d0b3a04d40a4838d097202d42e2801d004100fe2e2803e808708dc0eb403fa73a04a419180350076004c001801b001e167412085c7074a010c01f81cb03a60c3c03e84e5020d010e06380dd023608dc105838f15c900fe2e383a50b3a090413f803f05564bec25982f124ea010c24981bb0166163c2c884d301fa) (q (ReplayFast.packedGroup 4 0x44426f813b14f900462df80348017278c00b400180160004008803b01a6004601089e301a2074c00a81bd13c606842a28013000a00dc04a801105c20444051814d09be04ec4b7801d14a9005600283eb00c2060c007802700220b84012840b029a137c53e4013802a007c1f48012802b0fb4009c013000a5b8c20c8003025e513ca1384b5029a00540518199022204ec00c85bf0b92009c160881900cd0066001819b0222066401080630032074c025810f071a275c01f89ce802b02140028039004e16fcb719427029a10640978015096a5094a2780190b8200140979453096a00cca278003030e4d34352860d0c320294b13801b008206b490f92fb24de06fc99b85b6803700840e081e1225a295c55489f315a22b3c55e8ad906c20c4460a40198042001400193d9066e03b40e081e1225a2ac452b89f3028a2b42005c165033100160058005002701841f580030341003e00180391039002e00189e2800b002c00280308017003c002c003003600b400d80130046008407280cb000a009c00c83d90016002200cc0270936000c00c806a800b0084065802301ca006c0098029017e00bc0a68eff034e04344a8813301d600140c4402f8d6215c401740298042008c072801b002600a41b2803d298613da01ec3d9019602744dd40298006) (ReplayFast.packedGroup 1 0x18001002600aa000c001000a01ec00785bf004d0016000800b13c6004c002802107b200440038027015a003401c8009029a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35670 : (runProg 6 (evenMask 217) (s35670,get4 s35670 0) p35670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h70 h72 h98 h104 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u80 := (R u104 (R u72 (R u70 Z394 70) 72) 104)
  have u88 := (R u104 (R u72 (R u70 Z395 70) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u104 Z2011 104)
  have u103 := (R u120 (R u104 (R u72 Z2047 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2056 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2057 72) 104) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s35670 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R Z7491 u98 98),(R u1 Z3 1)⟩,⟨(R Z1092 u69 69),Z5102,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨Z2130,(R Z6196 u98 98),Z2130,Z2130⟩,⟨(R u57 Z2951 57),(R Z7106 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z475,Z4244,Z7601,Z475⟩,⟨Z1356,(R Z5297 u112 112),Z1356,Z1356⟩,⟨(R Z2272 u112 112),Z6694,(R Z2272 u112 112),(R Z2272 u112 112)⟩,⟨Z3182,(R Z7199 u80 80),Z3182,Z3182⟩⟩,⟨⟨(R Z665 u69 69),Z4536,(R Z7692 u98 98),(R Z665 u69 69)⟩,⟨Z1504,Z5458,Z1504,Z1504⟩,⟨Z2553,(R Z6795 u68 68),Z2553,Z2553⟩,⟨Z3319,(R Z7303 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z883,Z4952,Z7787,Z883⟩,⟨(R u91 Z1597 91),(R Z5737 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2746 101),(R Z6873 u68 68),(R u101 Z2746 101),(R u101 Z2746 101)⟩,⟨Z3564,(R Z7406 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,Z7517,(R u65 Z33 65)⟩,⟨Z1128,Z5145,Z1128,Z1128⟩,⟨(R Z2165 u98 98),Z6386,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2998,(R Z7124 u71 71),Z2998,Z2998⟩⟩,⟨⟨Z506,Z4316,Z7631,Z506⟩,⟨(R u91 Z1385 91),Z5339,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u38 Z2343 38),(R (R Z6743 u68 68) u71 71),(R u38 Z2343 38),(R u38 Z2343 38)⟩,⟨Z3204,(R Z7227 u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u70 Z702 70),Z4612,Z7718,(R u70 Z702 70)⟩,⟨Z1520,(R Z5569 u112 112),Z1520,Z1520⟩,⟨(R Z2590 u98 98),(R Z6813 u68 68),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3386,(R (R Z7333 u88 88) u98 98),Z3386,Z3386⟩⟩,⟨⟨Z924,Z4993,Z7828,Z924⟩,⟨(R Z1654 u88 88),(R Z5782 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z7043 u71 71) u98 98),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩,⟨Z3614,(R (R Z7427 u80 80) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,Z7547,(R u65 Z129 65)⟩,⟨(R (R Z1197 u71 71) u88 88),Z5180,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2219,(R Z6478 u88 88),Z2219,Z2219⟩,⟨Z3090,(R Z7153 u71 71),Z3090,Z3090⟩⟩,⟨⟨(R u91 Z554 91),Z4388,(R (R Z7649 u88 88) u98 98),(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),Z5372,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6761 u68 68),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3241,(R Z7250 u98 98),Z3241,Z3241⟩⟩,⟨⟨Z739,Z4688,(R Z7736 u98 98),Z739⟩,⟨Z1540,Z5606,Z1540,Z1540⟩,⟨Z2645,(R Z6830 u68 68),Z2645,Z2645⟩,⟨Z3446,(R Z7355 u98 98),Z3446,Z3446⟩⟩,⟨⟨(R u91 Z977 91),Z5021,Z7848,(R u91 Z977 91)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5982 u68 68) u88 88),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R Z7069 u71 71) u80 80),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,⟨Z3712,(R (R Z7446 u80 80) u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4160,(R (R Z7568 u88 88) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5225 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2235,(R Z6544 u98 98),Z2235,Z2235⟩,⟨(R u121 Z3138 121),(R Z7171 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z607,Z4464,(R Z7674 u88 88),Z607⟩,⟨Z1470,Z5418,Z1470,Z1470⟩,⟨Z2445,(R Z6778 u68 68),Z2445,Z2445⟩,⟨Z3280,Z7278,Z3280,Z3280⟩⟩,⟨⟨Z789,Z4913,(R Z7759 u98 98),Z789⟩,⟨(R u27 Z1559 27),(R Z5709 u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u120 Z2678 120),(R Z6849 u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3508,Z7385,Z3508,Z3508⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5067,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u101 Z1898 101),(R (R Z6112 u71 71) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2932 121),(R Z7088 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3760,(R Z7472 u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3858,Z7500,(R u1 Z10 1)⟩,⟨Z1096,Z5115,Z1096,Z1096⟩,⟨Z2139,(R Z6332 u80 80),Z2139,Z2139⟩,⟨(R u57 Z2955 57),(R (R Z7111 u71 71) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z482,Z4260,Z7615,Z482⟩,⟨(R u27 Z1365 27),Z5316,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2307 101),Z6706,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3188,Z7208,Z3188,Z3188⟩⟩,⟨⟨(R Z670 u69 69),(R Z4556 u100 100),(R Z7696 u98 98),(R Z670 u69 69)⟩,⟨Z1508,Z5509,Z1508,Z1508⟩,⟨Z2562,(R Z6800 u68 68),Z2562,Z2562⟩,⟨Z3337,(R Z7310 u98 98),Z3337,Z3337⟩⟩,⟨⟨Z898,Z4957,Z7793,Z898⟩,⟨Z1614,(R (R Z5754 u100 100) u112 112),Z1614,Z1614⟩,⟨Z2771,(R Z6877 u68 68),Z2771,Z2771⟩,⟨Z3570,(R Z7410 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R Z7524 u98 98),(R u1 Z38 1)⟩,⟨(R u70 Z1138 70),(R Z5152 u100 100),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R Z2169 u98 98),Z6394,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7128 u71 71) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z510,(R Z4332 u100 100),(R Z7636 u88 88),Z510⟩,⟨(R u91 Z1390 91),Z5346,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,(R (R Z6747 u68 68) u71 71),Z2365,Z2365⟩,⟨Z3208,(R Z7233 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u70 Z706 70),Z4628,Z7722,(R u70 Z706 70)⟩,⟨Z1527,Z5574,Z1527,Z1527⟩,⟨Z2594,(R Z6817 u68 68),Z2594,Z2594⟩,⟨Z3413,(R Z7339 u88 88),Z3413,Z3413⟩⟩,⟨⟨Z931,Z4997,Z7834,Z931⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5799 u112 112),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u120 Z2833 120),(R Z7051 u71 71),(R u120 Z2833 120),(R u120 Z2833 120)⟩,⟨Z3620,(R (R Z7431 u80 80) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4104,Z7551,(R Z162 u8 8)⟩,⟨Z1203,Z5190,Z1203,Z1203⟩,⟨Z2223,(R Z6492 u88 88),Z2223,Z2223⟩,⟨Z3099,(R Z7159 u71 71),Z3099,Z3099⟩⟩,⟨⟨Z565,Z4404,(R Z7654 u88 88),Z565⟩,⟨(R u91 Z1422 91),(R Z5377 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,(R Z6765 u68 68),Z2420,Z2420⟩,⟨Z3260,(R Z7254 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z766,Z4708,(R Z7740 u98 98),Z766⟩,⟨Z1544,Z5657,Z1544,Z1544⟩,⟨Z2650,(R Z6835 u68 68),Z2650,Z2650⟩,⟨Z3460,(R Z7359 u98 98),Z3460,Z3460⟩⟩,⟨⟨Z985,(R Z5029 u112 112),Z985,Z985⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5993 u68 68),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z7073 u71 71) u80 80),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,⟨Z3719,(R (R Z7450 u80 80) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z406,Z4180,(R Z7575 u88 88),Z406⟩,⟨Z1324,Z5236,Z1324,Z1324⟩,⟨Z2239,(R Z6556 u98 98),Z2239,Z2239⟩,⟨(R u121 Z3149 121),(R Z7178 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z615 u68 68),Z4480,(R Z7678 u88 88),(R Z615 u68 68)⟩,⟨Z1483,(R Z5424 u112 112),Z1483,Z1483⟩,⟨(R Z2456 u40 40),(R (R Z6782 u68 68) u80 80),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3291,Z7282,Z3291,Z3291⟩⟩,⟨⟨(R Z798 u8 8),Z4922,(R Z7763 u98 98),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),(R Z5715 u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u120 Z2686 120),(R Z6853 u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3515,Z7389,Z3515,Z3515⟩⟩,⟨⟨Z1044,Z5074,Z1044,Z1044⟩,⟨(R u38 (R u37 Z1910 37) 38),(R (R Z6124 u71 71) u88 88),(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,⟨(R u121 Z2938 121),(R Z7092 u71 71),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3776,(R Z7476 u80 80),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7507 u88 88),(R u65 Z21 65)⟩,⟨Z1102,(R Z5131 u112 112),Z1102,Z1102⟩,⟨Z2144,(R Z6342 u80 80),Z2144,Z2144⟩,⟨(R u121 Z2975 121),(R (R Z7115 u71 71) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z488,(R Z4276 u100 100),Z7621,Z488⟩,⟨(R u27 Z1377 27),Z5325,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R (R (R Z6733 u68 68) u71 71) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3195,Z7213,Z3195,Z3195⟩⟩,⟨⟨Z675,(R Z4572 u100 100),Z7702,Z675⟩,⟨Z1512,Z5529,Z1512,Z1512⟩,⟨Z2567,(R Z6804 u68 68),Z2567,Z2567⟩,⟨Z3352,Z7318,Z3352,Z3352⟩⟩,⟨⟨Z906,Z4970,Z7818,Z906⟩,⟨Z1622,(R Z5765 u100 100),Z1622,Z1622⟩,⟨(R u120 Z2781 120),(R Z6881 u68 68),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3579,(R Z7417 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3891,(R Z7528 u98 98),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),Z5162,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2195,Z6434,Z2195,Z2195⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7133 u71 71) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4352,(R Z7640 u88 88),(R u27 Z522 27)⟩,⟨Z1394,Z5357,Z1394,Z1394⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z6751 u68 68),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3213,(R Z7238 u98 98),Z3213,Z3213⟩⟩,⟨⟨Z716,Z4648,Z7726,Z716⟩,⟨Z1531,(R Z5591 u112 112),Z1531,Z1531⟩,⟨Z2623,(R (R Z6822 u68 68) u88 88),Z2623,Z2623⟩,⟨Z3432,(R Z7343 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z935,Z5003,Z7839,Z935⟩,⟨(R u38 Z1723 38),(R Z5852 u112 112),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2839 120),(R Z7055 u71 71),(R u120 Z2839 120),(R u120 Z2839 120)⟩,⟨Z3639,(R Z7435 u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4128,Z7556,(R Z166 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5197,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2227,Z6518,Z2227,Z2227⟩,⟨Z3103,(R Z7163 u71 71),Z3103,Z3103⟩⟩,⟨⟨Z583,Z4424,(R Z7658 u88 88),Z583⟩,⟨(R u91 Z1426 91),(R Z5397 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R Z6769 u68 68) u98 98),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3265,Z7262,Z3265,Z3265⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4904,(R Z7751 u98 98),(R (R Z774 u71 71) u80 80)⟩,⟨Z1548,(R Z5671 u100 100),Z1548,Z1548⟩,⟨Z2657,(R (R Z6839 u68 68) u98 98),Z2657,Z2657⟩,⟨Z3471,Z7367,Z3471,Z3471⟩⟩,⟨⟨Z1005,Z5058,Z1005,Z1005⟩,⟨Z1826,(R Z6004 u68 68),Z1826,Z1826⟩,⟨(R u57 Z2917 57),(R (R Z7078 u71 71) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3729,(R Z7456 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4204,(R Z7588 u98 98),(R u65 Z443 65)⟩,⟨Z1331,Z5255,Z1331,Z1331⟩,⟨Z2243,Z6590,Z2243,Z2243⟩,⟨Z3170,Z7186,Z3170,Z3170⟩⟩,⟨⟨Z621,Z4504,(R Z7682 u88 88),Z621⟩,⟨Z1495,Z5432,Z1495,Z1495⟩,⟨(R u57 Z2490 57),(R (R Z6787 u68 68) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3297,Z7287,Z3297,Z3297⟩⟩,⟨⟨(R Z803 u8 8),Z4931,(R Z7767 u98 98),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),Z5723,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2729 101),(R Z6864 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3524,Z7395,Z3524,Z3524⟩⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R Z5081 u112 112),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u121 Z2093 121),(R Z6154 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),(R Z7096 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3789,(R Z7480 u80 80),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7511 u88 88),(R u65 Z26 65)⟩,⟨Z1110,(R Z5138 u100 100),Z1110,Z1110⟩,⟨Z2156,(R Z6361 u98 98),Z2156,Z2156⟩,⟨(R u121 Z2979 121),(R Z7119 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z498,Z4296,Z7627,Z498⟩,⟨(R u91 Z1381 91),(R Z5330 u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,(R (R Z6737 u68 68) u71 71),Z2325,Z2325⟩,⟨Z3200,Z7220,Z3200,Z3200⟩⟩,⟨⟨Z683,Z4592,Z7714,Z683⟩,⟨Z1516,(R Z5545 u100 100),Z1516,Z1516⟩,⟨Z2582,(R (R Z6808 u68 68) u98 98),Z2582,Z2582⟩,⟨Z3359,Z7328,Z3359,Z3359⟩⟩,⟨⟨Z918,(R Z4981 u100 100),Z7822,Z918⟩,⟨Z1630,(R Z5774 u100 100),Z1630,Z1630⟩,⟨(R u120 Z2794 120),(R Z7039 u71 71),(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3598,(R Z7422 u80 80),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z88,Z4072,Z7535,Z88⟩,⟨Z1158,(R Z5172 u112 112),Z1158,Z1158⟩,⟨Z2201,(R Z6452 u88 88),Z2201,Z2201⟩,⟨Z3074,(R Z7139 u71 71),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z544 91),Z4372,(R (R Z7645 u88 88) u98 98),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),(R Z5363 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,(R Z6757 u68 68),Z2388,Z2388⟩,⟨Z3233,Z7244,Z3233,Z3233⟩⟩,⟨⟨Z726,(R Z4668 u112 112),Z7731,Z726⟩,⟨Z1536,Z5599,Z1536,Z1536⟩,⟨Z2639,(R (R Z6826 u68 68) u88 88),Z2639,Z2639⟩,⟨Z3439,Z7350,Z3439,Z3439⟩⟩,⟨⟨(R u91 Z964 91),(R Z5013 u100 100),Z7844,(R u91 Z964 91)⟩,⟨Z1765,(R Z5968 u68 68),Z1765,Z1765⟩,⟨(R u120 Z2886 120),(R Z7064 u71 71),(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3649,(R Z7441 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z4144,Z7561,(R u72 (R u70 Z287 70) 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5208,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2231,Z6526,Z2231,Z2231⟩,⟨(R u57 Z3118 57),(R Z7167 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z589,(R Z4444 u112 112),(R Z7669 u88 88),Z589⟩,⟨(R u91 Z1430 91),Z5405,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,(R Z6774 u68 68),Z2438,Z2438⟩,⟨Z3271,Z7274,Z3271,Z3271⟩⟩,⟨⟨Z781,Z4909,(R Z7755 u98 98),Z781⟩,⟨Z1552,(R Z5688 u112 112),Z1552,Z1552⟩,⟨Z2667,(R (R Z6844 u68 68) u98 98),Z2667,Z2667⟩,⟨Z3489,Z7379,Z3489,Z3489⟩⟩,⟨⟨Z1014,(R Z5063 u100 100),Z1014,Z1014⟩,⟨Z1833,(R Z6018 u68 68),Z1833,Z1833⟩,⟨(R u57 Z2926 57),(R Z7082 u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3754,(R Z7468 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z459,Z4220,(R Z7593 u98 98),Z459⟩,⟨Z1352,Z5265,Z1352,Z1352⟩,⟨Z2259,Z6678,Z2259,Z2259⟩,⟨Z3178,(R Z7193 u80 80),Z3178,Z3178⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4520,(R Z7686 u88 88),(R (R Z643 u5 5) u45 45)⟩,⟨Z1500,Z5452,Z1500,Z1500⟩,⟨(R u121 Z2525 121),(R (R Z6791 u68 68) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3305 120),Z7292,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u65 Z866 65),Z4941,Z7779,(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R Z5732 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2738 101),(R Z6869 u68 68),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3547,(R (R Z7401 u80 80) u98 98),Z3547,Z3547⟩⟩,⟨⟨Z1073,Z5087,Z1073,Z1073⟩,⟨Z2112,(R Z6162 u71 71),Z2112,Z2112⟩,⟨(R u57 Z2947 57),(R Z7102 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3817,(R Z7484 u80 80),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7494,(R u1 Z5 1)⟩,⟨(R Z1093 u69 69),Z5103,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z2132,(R Z6248 u88 88),Z2132,Z2132⟩,⟨(R u57 Z2952 57),(R (R Z7107 u71 71) u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z478,Z4248,Z7602,Z478⟩,⟨Z1357,Z5313,Z1357,Z1357⟩,⟨(R (R Z2274 u100 100) u112 112),Z6698,(R (R Z2274 u100 100) u112 112),(R (R Z2274 u100 100) u112 112)⟩,⟨Z3184,(R Z7200 u80 80),Z3184,Z3184⟩⟩,⟨⟨(R Z666 u69 69),Z4544,(R Z7693 u98 98),(R Z666 u69 69)⟩,⟨Z1505,Z5461,Z1505,Z1505⟩,⟨Z2554,(R (R Z6796 u68 68) u98 98),Z2554,Z2554⟩,⟨Z3320,(R Z7304 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z892,Z4953,Z7789,Z892⟩,⟨(R u91 Z1598 91),Z5742,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2748,(R Z6874 u68 68),Z2748,Z2748⟩,⟨Z3566,(R Z7407 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3879,Z7518,(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1129 70),Z5146,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2166,Z6388,Z2166,Z2166⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7125 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z507,Z4320,Z7632,Z507⟩,⟨(R u91 Z1387 91),Z5340,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R (R Z6744 u68 68) u71 71),Z2345,Z2345⟩,⟨Z3205,(R (R Z7228 u88 88) u98 98),Z3205,Z3205⟩⟩,⟨⟨Z703,Z4616,Z7719,Z703⟩,⟨Z1521,(R Z5570 u112 112),Z1521,Z1521⟩,⟨(R Z2591 u98 98),(R Z6814 u68 68),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3388,(R Z7336 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z927,Z4994,Z7830,Z927⟩,⟨(R Z1655 u80 80),(R Z5788 u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z7046 u71 71),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩,⟨Z3615,(R (R Z7428 u80 80) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,Z7548,(R u65 Z130 65)⟩,⟨(R (R Z1198 u71 71) u88 88),Z5181,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2220,(R Z6482 u88 88),Z2220,Z2220⟩,⟨Z3092,(R Z7154 u71 71),Z3092,Z3092⟩⟩,⟨⟨(R u91 Z555 91),Z4392,(R (R Z7650 u88 88) u98 98),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),(R Z5374 u100 100),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6762 u68 68),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3245,(R Z7251 u98 98),Z3245,Z3245⟩⟩,⟨⟨Z745,Z4692,(R Z7737 u98 98),Z745⟩,⟨Z1541,Z5607,Z1541,Z1541⟩,⟨Z2646,(R Z6832 u68 68),Z2646,Z2646⟩,⟨Z3447,(R Z7356 u98 98),Z3447,Z3447⟩⟩,⟨⟨(R u91 Z979 91),(R Z5022 u112 112),Z7849,(R u91 Z979 91)⟩,⟨Z1811,(R Z5988 u68 68),Z1811,Z1811⟩,⟨(R u120 Z2896 120),(R (R (R Z7070 u71 71) u80 80) u88 88),(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨Z3713,(R (R Z7447 u80 80) u98 98),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z4164 u112 112),(R Z7571 u88 88),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5226,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2236,(R Z6550 u98 98),Z2236,Z2236⟩,⟨(R u121 Z3142 121),(R Z7172 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4468,(R Z7675 u88 88),(R (R Z612 u68 68) u80 80)⟩,⟨Z1475,Z5419,Z1475,Z1475⟩,⟨Z2448,(R (R Z6779 u68 68) u80 80),Z2448,Z2448⟩,⟨Z3283,Z7279,Z3283,Z3283⟩⟩,⟨⟨Z790,(R Z4914 u112 112),(R Z7760 u98 98),Z790⟩,⟨(R u27 Z1560 27),(R (R Z5710 u100 100) u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u120 Z2680 120),(R Z6850 u68 68),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3509,Z7386,Z3509,Z3509⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5070,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 Z1899 101),(R Z6114 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2933 121),(R Z7089 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3762,(R Z7473 u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R (R Z7502 u88 88) u98 98),(R u1 Z15 1)⟩,⟨Z1097,Z5116,Z1097,Z1097⟩,⟨Z2140,(R Z6334 u80 80),Z2140,Z2140⟩,⟨(R u57 Z2956 57),(R (R Z7112 u71 71) u88 88),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z483,Z4264,Z7616,Z483⟩,⟨(R u27 Z1371 27),(R Z5317 u100 100),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2310 101),Z6710,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3192,Z7209,Z3192,Z3192⟩⟩,⟨⟨Z671,(R Z4560 u100 100),Z7699,Z671⟩,⟨Z1509,Z5521,Z1509,Z1509⟩,⟨Z2563,(R Z6801 u68 68),Z2563,Z2563⟩,⟨Z3339,Z7313,Z3339,Z3339⟩⟩,⟨⟨Z901,Z4967,Z7794,Z901⟩,⟨Z1617,(R Z5758 u100 100),Z1617,Z1617⟩,⟨(R u38 Z2772 38),(R Z6878 u68 68),(R u38 Z2772 38),(R u38 Z2772 38)⟩,⟨Z3572,(R (R Z7411 u80 80) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7525 u98 98),(R u1 Z39 1)⟩,⟨Z1139,(R Z5154 u100 100),Z1139,Z1139⟩,⟨Z2170,Z6398,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7130 u71 71) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z511,Z4336,(R Z7637 u88 88),Z511⟩,⟨(R u91 Z1391 91),Z5352,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2374,(R Z6748 u68 68),Z2374,Z2374⟩,⟨Z3209,(R Z7235 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z707,Z4632,Z7723,Z707⟩,⟨Z1528,Z5578,Z1528,Z1528⟩,⟨Z2600,(R (R Z6818 u68 68) u88 88),Z2600,Z2600⟩,⟨Z3415,(R Z7340 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z932,Z4999,Z7835,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5820 u112 112),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2834 120),(R Z7052 u71 71),(R u120 Z2834 120),(R u120 Z2834 120)⟩,⟨Z3632,(R (R Z7432 u80 80) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4112,Z7553,(R Z163 u8 8)⟩,⟨Z1206,Z5192,Z1206,Z1206⟩,⟨Z2224,(R Z6496 u98 98),Z2224,Z2224⟩,⟨Z3100,(R Z7160 u71 71),Z3100,Z3100⟩⟩,⟨⟨Z576,Z4412,(R Z7655 u88 88),Z576⟩,⟨(R u91 Z1423 91),(R Z5379 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2424,(R Z6766 u68 68),Z2424,Z2424⟩,⟨Z3262,(R Z7255 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4724,(R Z7748 u98 98),(R (R Z771 u71 71) u80 80)⟩,⟨Z1545,Z5658,Z1545,Z1545⟩,⟨Z2651,(R Z6836 u68 68),Z2651,Z2651⟩,⟨Z3463,(R Z7360 u98 98),Z3463,Z3463⟩⟩,⟨⟨Z989,Z5033,Z989,Z989⟩,⟨Z1820,(R Z5994 u68 68),Z1820,Z1820⟩,⟨(R u120 (R Z2907 u88 88) 120),(R (R Z7075 u71 71) u80 80),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,⟨Z3721,(R (R Z7451 u80 80) u98 98),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4184,(R Z7578 u98 98),(R u1 Z411 1)⟩,⟨Z1328,Z5247,Z1328,Z1328⟩,⟨Z2240,(R Z6562 u98 98),Z2240,Z2240⟩,⟨(R u121 Z3150 121),Z7181,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4488 u112 112),(R Z7679 u88 88),(R (R Z616 u68 68) u80 80)⟩,⟨Z1487,Z5426,Z1487,Z1487⟩,⟨Z2458,(R (R (R Z6783 u68 68) u80 80) u98 98),Z2458,Z2458⟩,⟨(R u120 Z3292 120),Z7283,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z799 u8 8),Z4925,(R Z7764 u98 98),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),(R Z5716 u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2688,(R Z6854 u68 68),Z2688,Z2688⟩,⟨Z3517,Z7390,Z3517,Z3517⟩⟩,⟨⟨(R Z1063 u5 5),Z5076,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u38 (R u37 Z1911 37) 38),(R (R Z6130 u71 71) u98 98),(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,⟨(R u121 Z2939 121),(R Z7093 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3780,(R Z7477 u80 80),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R Z7508 u88 88),(R u65 Z22 65)⟩,⟨Z1104,Z5133,Z1104,Z1104⟩,⟨Z2147,(R Z6344 u80 80),Z2147,Z2147⟩,⟨(R u121 Z2976 121),(R (R Z7116 u71 71) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z491,Z4280,Z7623,Z491⟩,⟨(R u91 Z1378 91),Z5326,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),(R (R Z6734 u68 68) u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3196,Z7214,Z3196,Z3196⟩⟩,⟨⟨Z677,(R Z4580 u100 100),Z7703,Z677⟩,⟨Z1513,(R Z5532 u100 100),Z1513,Z1513⟩,⟨Z2574,(R Z6805 u68 68),Z2574,Z2574⟩,⟨Z3353,(R Z7320 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z909,(R Z4972 u112 112),Z7819,Z909⟩,⟨Z1626,(R Z5767 u100 100),Z1626,Z1626⟩,⟨Z2788,(R Z6882 u68 68),Z2788,Z2788⟩,⟨Z3589,(R Z7419 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4052,(R Z7529 u98 98),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1148,Z5164,Z1148,Z1148⟩,⟨Z2197,Z6438,Z2197,Z2197⟩,⟨Z3052,(R (R Z7134 u71 71) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z529 27),Z4360,(R Z7641 u88 88),(R u27 Z529 27)⟩,⟨(R u27 Z1395 27),Z5358,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2380 u102 102),(R (R Z6752 u68 68) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3219,Z7241,Z3219,Z3219⟩⟩,⟨⟨(R u70 Z717 70),(R Z4652 u112 112),Z7727,(R u70 Z717 70)⟩,⟨Z1532,Z5593,Z1532,Z1532⟩,⟨Z2626,(R (R Z6823 u68 68) u88 88),Z2626,Z2626⟩,⟨Z3433,Z7346,Z3433,Z3433⟩⟩,⟨⟨(R u27 Z941 27),(R Z5005 u112 112),Z7840,(R u27 Z941 27)⟩,⟨(R u38 Z1724 38),Z5854,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 Z2841 120),(R (R Z7056 u71 71) u88 88),(R u120 Z2841 120),(R u120 Z2841 120)⟩,⟨Z3642,(R Z7438 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4132,Z7557,(R Z167 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5198 u100 100),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2228,Z6520,Z2228,Z2228⟩,⟨Z3105,(R Z7164 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z586,Z4428,(R Z7659 u88 88),Z586⟩,⟨(R u91 Z1427 91),(R Z5401 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z6770 u68 68),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3267,Z7263,Z3267,Z3267⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4906,(R Z7752 u98 98),(R (R Z775 u71 71) u80 80)⟩,⟨Z1549,(R Z5680 u112 112),Z1549,Z1549⟩,⟨Z2661,(R (R Z6841 u68 68) u98 98),Z2661,Z2661⟩,⟨Z3472,Z7368,Z3472,Z3472⟩⟩,⟨⟨Z1008,Z5059,Z1008,Z1008⟩,⟨Z1827,(R Z6006 u68 68),Z1827,Z1827⟩,⟨(R u57 Z2923 57),(R (R Z7079 u71 71) u80 80),(R u57 Z2923 57),(R u57 Z2923 57)⟩,⟨Z3743,(R Z7457 u80 80),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4208,(R Z7590 u98 98),(R u65 Z447 65)⟩,⟨Z1344,Z5256,Z1344,Z1344⟩,⟨Z2249,Z6642,Z2249,Z2249⟩,⟨Z3172,(R Z7188 u80 80),Z3172,Z3172⟩⟩,⟨⟨(R Z639 u5 5),Z4508,(R Z7683 u88 88),(R Z639 u5 5)⟩,⟨Z1496,(R Z5436 u112 112),Z1496,Z1496⟩,⟨(R u121 Z2516 121),(R (R Z6788 u68 68) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3299 120),Z7288,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z830,Z4937,(R Z7768 u98 98),Z830⟩,⟨(R u91 Z1584 91),Z5724,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2732 101),(R Z6865 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3525,Z7396,Z3525,Z3525⟩⟩,⟨⟨(R (R Z1068 u5 5) u53 53),Z5082,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u121 Z2096 121),(R Z6156 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2943 121),(R (R Z7097 u71 71) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3792,(R Z7481 u80 80),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R Z7512 u98 98),(R u65 Z27 65)⟩,⟨Z1113,Z5139,Z1113,Z1113⟩,⟨Z2159,(R Z6362 u98 98),Z2159,Z2159⟩,⟨(R u121 Z2980 121),(R Z7121 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z499,Z4304,Z7628,Z499⟩,⟨(R u91 Z1382 91),(R Z5333 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2329,(R (R (R Z6738 u68 68) u71 71) u98 98),Z2329,Z2329⟩,⟨Z3201,Z7221,Z3201,Z3201⟩⟩,⟨⟨Z684,(R Z4596 u112 112),Z7715,Z684⟩,⟨Z1517,(R Z5546 u100 100),Z1517,Z1517⟩,⟨Z2585,(R Z6809 u68 68),Z2585,Z2585⟩,⟨Z3382,Z7329,Z3382,Z3382⟩⟩,⟨⟨Z920,Z4982,Z7824,Z920⟩,⟨Z1631,(R Z5776 u100 100),Z1631,Z1631⟩,⟨(R Z2804 u102 102),(R Z7040 u71 71),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3599,(R (R Z7423 u80 80) u88 88),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,Z7536,(R u1 Z89 1)⟩,⟨Z1164,(R Z5175 u112 112),Z1164,Z1164⟩,⟨Z2203,(R (R Z6454 u88 88) u98 98),Z2203,Z2203⟩,⟨Z3075,(R Z7141 u71 71),Z3075,Z3075⟩⟩,⟨⟨(R u91 Z546 91),Z4376,(R (R Z7646 u88 88) u98 98),(R u91 Z546 91)⟩,⟨(R u27 Z1399 27),(R Z5366 u112 112),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,(R Z6758 u68 68),Z2389,Z2389⟩,⟨Z3234,Z7245,Z3234,Z3234⟩⟩,⟨⟨Z728,(R Z4672 u112 112),Z7732,Z728⟩,⟨Z1537,(R Z5601 u112 112),Z1537,Z1537⟩,⟨Z2641,(R (R Z6827 u68 68) u88 88),Z2641,Z2641⟩,⟨Z3441,Z7351,Z3441,Z3441⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z5014 u100 100) u112 112),Z7845,(R u91 Z967 91)⟩,⟨Z1773,(R Z5974 u68 68),Z1773,Z1773⟩,⟨(R u120 Z2887 120),(R Z7065 u71 71),(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨Z3651,(R Z7442 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z4148,Z7564,(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5211,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2232,Z6528,Z2232,Z2232⟩,⟨(R u121 Z3132 121),(R Z7168 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z590,Z4448,(R Z7670 u88 88),Z590⟩,⟨Z1447,Z5406,Z1447,Z1447⟩,⟨Z2439,(R Z6775 u68 68),Z2439,Z2439⟩,⟨Z3274,Z7275,Z3274,Z3274⟩⟩,⟨⟨Z783,Z4910,(R Z7756 u98 98),Z783⟩,⟨Z1553,(R Z5690 u112 112),Z1553,Z1553⟩,⟨(R Z2670 u56 56),(R (R Z6845 u68 68) u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3491,Z7380,Z3491,Z3491⟩⟩,⟨⟨Z1030,Z5064,Z1030,Z1030⟩,⟨Z1834,(R Z6020 u68 68),Z1834,Z1834⟩,⟨(R u57 Z2929 57),(R (R Z7083 u71 71) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3756,(R Z7469 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z462,Z4224,(R Z7594 u98 98),Z462⟩,⟨Z1353,Z5266,Z1353,Z1353⟩,⟨Z2265,Z6680,Z2265,Z2265⟩,⟨Z3179,(R Z7196 u80 80),Z3179,Z3179⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z4524,(R Z7688 u98 98),(R (R Z644 u5 5) u45 45)⟩,⟨Z1501,(R Z5454 u100 100),Z1501,Z1501⟩,⟨(R u121 Z2529 121),(R (R Z6792 u68 68) u80 80),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3308 120),(R (R Z7295 u80 80) u88 88),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u65 Z868 65),(R Z4942 u100 100),Z7783,(R u65 Z868 65)⟩,⟨(R u91 Z1591 91),(R Z5733 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2740 101),(R Z6870 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3548,(R Z7402 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z1077,Z5089,Z1077,Z1077⟩,⟨Z2117,(R Z6164 u71 71),Z2117,Z2117⟩,⟨(R u57 Z2948 57),(R Z7103 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3818,(R Z7486 u80 80),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,Z7497,(R u1 Z6 1)⟩,⟨(R Z1094 u69 69),Z5104,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z2135,(R Z6294 u80 80),Z2135,Z2135⟩,⟨(R u57 Z2953 57),(R (R (R Z7108 u71 71) u88 88) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z480,Z4252,Z7603,Z480⟩,⟨Z1358,Z5314,Z1358,Z1358⟩,⟨(R (R Z2275 u100 100) u112 112),Z6702,(R (R Z2275 u100 100) u112 112),(R (R Z2275 u100 100) u112 112)⟩,⟨Z3186,(R Z7203 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R Z668 u69 69),Z4548,(R Z7694 u98 98),(R Z668 u69 69)⟩,⟨Z1506,Z5462,Z1506,Z1506⟩,⟨Z2557,(R Z6797 u68 68),Z2557,Z2557⟩,⟨Z3321,(R Z7305 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z894,Z4955,Z7791,Z894⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨Z2753,(R Z6875 u68 68),Z2753,Z2753⟩,⟨Z3568,(R Z7408 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3880,Z7520,Z35⟩,⟨Z1130,(R (R Z5150 u100 100) u112 112),Z1130,Z1130⟩,⟨(R Z2167 u98 98),Z6390,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7126 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z508,Z4324,(R (R Z7633 u88 88) u98 98),Z508⟩,⟨(R u91 Z1388 91),Z5341,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R (R Z6745 u68 68) u71 71),Z2348,Z2348⟩,⟨Z3206,(R Z7231 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z704,Z4620,Z7720,Z704⟩,⟨Z1524,(R Z5571 u112 112),Z1524,Z1524⟩,⟨(R Z2592 u98 98),(R Z6815 u68 68),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3390,(R Z7337 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z929,(R Z4995 u112 112),Z7831,Z929⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5789 u112 112),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z7047 u71 71),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩,⟨Z3616,(R (R Z7429 u80 80) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z4096 u112 112),Z7549,(R (R Z139 u68 68) u71 71)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5182,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2221,(R Z6486 u88 88),Z2221,Z2221⟩,⟨Z3094,(R Z7155 u71 71),Z3094,Z3094⟩⟩,⟨⟨(R u91 Z557 91),(R Z4396 u112 112),(R (R Z7651 u88 88) u98 98),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),(R (R Z5375 u100 100) u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6763 u68 68),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3258,(R Z7252 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z747,Z4700,(R Z7738 u98 98),Z747⟩,⟨Z1542,(R Z5616 u100 100),Z1542,Z1542⟩,⟨Z2647,(R Z6833 u68 68),Z2647,Z2647⟩,⟨Z3449,(R Z7357 u98 98),Z3449,Z3449⟩⟩,⟨⟨(R u91 Z980 91),Z5026,Z7850,(R u91 Z980 91)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5990 u68 68) u98 98),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z7071 u71 71) u80 80),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,⟨Z3716,(R (R Z7448 u80 80) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4168,(R Z7572 u88 88),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1307,(R Z5228 u112 112),Z1307,Z1307⟩,⟨Z2237,(R Z6552 u98 98),Z2237,Z2237⟩,⟨(R u121 Z3143 121),Z7174,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4472,(R Z7676 u88 88),(R (R Z613 u68 68) u80 80)⟩,⟨Z1481,Z5420,Z1481,Z1481⟩,⟨Z2451,(R (R Z6780 u68 68) u80 80),Z2451,Z2451⟩,⟨(R Z3288 u56 56),Z7280,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z793,Z4918,(R Z7761 u98 98),Z793⟩,⟨(R u27 Z1564 27),(R Z5712 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2682,(R Z6851 u68 68),Z2682,Z2682⟩,⟨Z3510,Z7387,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5071,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u101 Z1901 101),(R Z6118 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2934 121),(R Z7090 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3763,(R Z7474 u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3860,(R Z7505 u88 88),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1099,(R Z5120 u112 112),Z1099,Z1099⟩,⟨Z2142,(R Z6338 u80 80),Z2142,Z2142⟩,⟨(R u121 Z2973 121),(R (R Z7113 u71 71) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z484,Z4268,Z7619,Z484⟩,⟨(R u27 Z1372 27),(R Z5320 u112 112),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2311 101),(R (R Z6731 u68 68) u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3193,Z7211,Z3193,Z3193⟩⟩,⟨⟨Z672,(R (R Z4564 u100 100) u112 112),Z7700,Z672⟩,⟨Z1510,(R Z5525 u112 112),Z1510,Z1510⟩,⟨Z2564,(R Z6802 u68 68),Z2564,Z2564⟩,⟨Z3341,Z7316,Z3341,Z3341⟩⟩,⟨⟨Z904,Z4968,Z7795,Z904⟩,⟨Z1620,(R Z5760 u100 100),Z1620,Z1620⟩,⟨(R (R Z2775 u53 53) u56 56),(R Z6879 u68 68),(R (R Z2775 u53 53) u56 56),(R (R Z2775 u53 53) u56 56)⟩,⟨Z3575,(R (R Z7413 u80 80) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R Z7526 u98 98),(R u1 Z43 1)⟩,⟨(R u70 Z1140 70),(R Z5156 u100 100),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2175,(R Z6402 u88 88),Z2175,Z2175⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7131 u71 71) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z512,(R Z4344 u112 112),(R Z7638 u88 88),Z512⟩,⟨(R u91 Z1392 91),Z5355,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R Z6749 u68 68) u80 80),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3210,(R Z7236 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u70 Z714 70),Z4640,Z7724,(R u70 Z714 70)⟩,⟨Z1529,Z5587,Z1529,Z1529⟩,⟨Z2616,(R (R (R Z6819 u68 68) u88 88) u98 98),Z2616,Z2616⟩,⟨Z3417,(R Z7341 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z933,Z5000,Z7837,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5850 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2836 120),(R (R Z7053 u71 71) u80 80),(R u120 Z2836 120),(R u120 Z2836 120)⟩,⟨Z3633,(R (R Z7433 u80 80) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4116,Z7554,(R Z164 u8 8)⟩,⟨Z1212,Z5195,Z1212,Z1212⟩,⟨Z2225,Z6514,Z2225,Z2225⟩,⟨Z3101,(R Z7161 u71 71),Z3101,Z3101⟩⟩,⟨⟨Z578,Z4416,(R Z7656 u88 88),Z578⟩,⟨(R u91 Z1424 91),(R Z5381 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2427,(R (R Z6767 u68 68) u88 88),Z2427,Z2427⟩,⟨Z3263,(R Z7256 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4728,(R Z7749 u98 98),(R (R Z772 u71 71) u80 80)⟩,⟨Z1546,Z5660,Z1546,Z1546⟩,⟨Z2655,(R Z6837 u68 68),Z2655,Z2655⟩,⟨Z3469,(R Z7361 u98 98),Z3469,Z3469⟩⟩,⟨⟨Z1001,(R Z5039 u112 112),Z1001,Z1001⟩,⟨Z1821,(R Z5996 u68 68),Z1821,Z1821⟩,⟨(R u57 Z2915 57),(R (R Z7076 u71 71) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3722,(R (R Z7452 u80 80) u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4188,Z7581,(R u65 Z437 65)⟩,⟨Z1329,(R Z5251 u112 112),Z1329,Z1329⟩,⟨Z2241,(R Z6566 u98 98),Z2241,Z2241⟩,⟨Z3155,Z7183,Z3155,Z3155⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4492,(R Z7680 u88 88),(R (R Z617 u68 68) u80 80)⟩,⟨Z1493,Z5428,Z1493,Z1493⟩,⟨(R Z2460 u40 40),(R (R Z6784 u68 68) u80 80),(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3294,Z7284,Z3294,Z3294⟩⟩,⟨⟨(R Z801 u8 8),Z4928,(R Z7765 u98 98),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),(R Z5718 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u120 Z2691 120),(R Z6855 u68 68),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3519,Z7392,Z3519,Z3519⟩⟩,⟨⟨(R (R Z1065 u5 5) u53 53),Z5077,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z6132 u71 71) u98 98),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2940 121),(R Z7094 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3783,(R Z7478 u80 80),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7509 u88 88),(R u65 Z23 65)⟩,⟨Z1106,Z5135,Z1106,Z1106⟩,⟨Z2150,Z6350,Z2150,Z2150⟩,⟨(R u121 Z2977 121),(R (R Z7117 u71 71) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z495,(R Z4288 u112 112),Z7624,Z495⟩,⟨(R u91 Z1379 91),Z5328,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),(R (R Z6735 u68 68) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3197,(R Z7215 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z678,(R Z4584 u100 100),Z7712,Z678⟩,⟨Z1514,(R Z5535 u112 112),Z1514,Z1514⟩,⟨Z2578,(R (R Z6806 u68 68) u88 88),Z2578,Z2578⟩,⟨Z3355,(R Z7322 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z910,Z4976,Z7820,Z910⟩,⟨Z1628,(R (R Z5771 u100 100) u112 112),Z1628,Z1628⟩,⟨(R u120 Z2790 120),(R Z6883 u68 68),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3591,(R Z7420 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4060,(R Z7530 u98 98),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1151,(R Z5165 u112 112),Z1151,Z1151⟩,⟨Z2198,Z6442,Z2198,Z2198⟩,⟨Z3069,(R (R Z7135 u71 71) u98 98),Z3069,Z3069⟩⟩,⟨⟨(R u27 Z531 27),Z4364,(R Z7642 u88 88),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z5361,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z6753 u68 68),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3221,Z7242,Z3221,Z3221⟩⟩,⟨⟨(R Z720 u80 80),(R Z4656 u112 112),Z7729,(R Z720 u80 80)⟩,⟨Z1534,Z5595,Z1534,Z1534⟩,⟨Z2632,(R (R Z6824 u68 68) u88 88),Z2632,Z2632⟩,⟨Z3436,Z7348,Z3436,Z3436⟩⟩,⟨⟨(R u27 Z945 27),Z5009,Z7841,(R u27 Z945 27)⟩,⟨Z1726,(R (R Z5958 u68 68) u71 71),Z1726,Z1726⟩,⟨Z2850,(R (R Z7058 u71 71) u98 98),Z2850,Z2850⟩,⟨Z3644,(R Z7439 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z4136,Z7558,(R u72 (R u70 Z284 70) 72)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5201 u112 112),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2229,Z6522,Z2229,Z2229⟩,⟨(R u57 Z3106 57),(R Z7165 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z587,(R Z4432 u100 100),(R Z7667 u88 88),Z587⟩,⟨(R u91 Z1428 91),(R Z5402 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2433 u103 103) u112 112),(R Z6772 u68 68),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3268,Z7264,Z3268,Z3268⟩⟩,⟨⟨Z778,Z4907,(R Z7753 u98 98),Z778⟩,⟨Z1550,Z5682,Z1550,Z1550⟩,⟨Z2662,(R (R Z6842 u68 68) u98 98),Z2662,Z2662⟩,⟨Z3475,Z7377,Z3475,Z3475⟩⟩,⟨⟨Z1011,Z5061,Z1011,Z1011⟩,⟨Z1828,(R Z6014 u68 68),Z1828,Z1828⟩,⟨(R u57 Z2924 57),(R (R Z7080 u71 71) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩,⟨Z3750,(R Z7458 u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4212,(R Z7591 u98 98),(R u65 Z450 65)⟩,⟨Z1350,(R Z5258 u100 100),Z1350,Z1350⟩,⟨Z2252,Z6644,Z2252,Z2252⟩,⟨Z3173,(R (R Z7190 u80 80) u88 88),Z3173,Z3173⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4512,(R Z7684 u88 88),(R (R Z640 u5 5) u45 45)⟩,⟨Z1498,Z5441,Z1498,Z1498⟩,⟨(R u121 Z2519 121),(R (R Z6789 u68 68) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3301 120),Z7290,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u1 Z836 1),Z4938,Z7776,(R u1 Z836 1)⟩,⟨(R u91 Z1585 91),(R Z5725 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2734 101),(R Z6866 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3545,Z7397,Z3545,Z3545⟩⟩,⟨⟨Z1069,Z5083,Z1069,Z1069⟩,⟨(R u121 Z2102 121),(R Z6158 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2945 121),(R Z7100 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3799,(R Z7482 u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,Z7513,(R u65 Z31 65)⟩,⟨Z1126,(R Z5141 u112 112),Z1126,Z1126⟩,⟨Z2162,(R Z6364 u98 98),Z2162,Z2162⟩,⟨(R u121 Z2981 121),(R Z7122 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z501,Z4308,Z7629,Z501⟩,⟨(R u91 Z1383 91),Z5334,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,(R (R Z6741 u68 68) u71 71),Z2341,Z2341⟩,⟨Z3202,Z7224,Z3202,Z3202⟩⟩,⟨⟨Z687,Z4600,Z7716,Z687⟩,⟨Z1518,(R Z5548 u100 100),Z1518,Z1518⟩,⟨(R Z2588 u98 98),(R Z6811 u68 68),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3384,Z7330,Z3384,Z3384⟩⟩,⟨⟨Z921,Z4985,Z7825,Z921⟩,⟨Z1632,(R Z5778 u100 100),Z1632,Z1632⟩,⟨Z2806,(R (R Z7041 u71 71) u88 88),Z2806,Z2806⟩,⟨Z3604,(R (R (R Z7424 u80 80) u88 88) u98 98),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,Z7537,(R u1 Z92 1)⟩,⟨(R (R Z1195 u71 71) u88 88),(R Z5176 u112 112),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2207,(R Z6458 u88 88),Z2207,Z2207⟩,⟨Z3076,(R Z7142 u71 71),Z3076,Z3076⟩⟩,⟨⟨(R u91 Z548 91),Z4380,(R (R Z7647 u88 88) u98 98),(R u91 Z548 91)⟩,⟨(R u27 Z1400 27),Z5367,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,(R Z6759 u68 68),Z2392,Z2392⟩,⟨Z3239,Z7246,Z3239,Z3239⟩⟩,⟨⟨Z733,Z4676,(R Z7734 u98 98),Z733⟩,⟨Z1538,Z5602,Z1538,Z1538⟩,⟨Z2642,(R (R Z6828 u68 68) u88 88),Z2642,Z2642⟩,⟨Z3443,Z7352,Z3443,Z3443⟩⟩,⟨⟨(R u91 Z970 91),(R Z5018 u100 100),Z7846,(R u91 Z970 91)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5976 u68 68),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z7066 u71 71),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,⟨Z3656,(R Z7443 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z317,(R Z4152 u100 100),Z7565,Z317⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5215 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2233,(R Z6534 u98 98),Z2233,Z2233⟩,⟨(R u121 Z3136 121),(R Z7169 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z591,Z4452,(R Z7671 u88 88),Z591⟩,⟨Z1455,Z5407,Z1455,Z1455⟩,⟨Z2441,(R Z6776 u68 68),Z2441,Z2441⟩,⟨Z3276,Z7276,Z3276,Z3276⟩⟩,⟨⟨Z784,(R Z4911 u100 100),(R Z7757 u98 98),Z784⟩,⟨(R u27 Z1554 27),Z5699,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2673 u56 56),(R (R Z6846 u68 68) u98 98),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3493,Z7381,Z3493,Z3493⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5065,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1838,(R Z6022 u68 68),Z1838,Z1838⟩,⟨(R u121 Z2930 121),(R Z7084 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3757,(R Z7470 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z471,(R Z4228 u112 112),(R Z7595 u98 98),Z471⟩,⟨Z1354,(R (R Z5270 u100 100) u112 112),Z1354,Z1354⟩,⟨(R (R Z2270 u100 100) u112 112),Z6684,(R (R Z2270 u100 100) u112 112),(R (R Z2270 u100 100) u112 112)⟩,⟨Z3180,(R Z7197 u80 80),Z3180,Z3180⟩⟩,⟨⟨Z645,(R Z4528 u112 112),(R Z7690 u98 98),Z645⟩,⟨Z1502,Z5455,Z1502,Z1502⟩,⟨Z2537,(R Z6793 u68 68),Z2537,Z2537⟩,⟨(R Z3313 u112 112),(R (R Z7297 u80 80) u98 98),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u65 Z875 65),Z4943,Z7784,(R u65 Z875 65)⟩,⟨(R u91 Z1592 91),(R Z5735 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2742 101),(R Z6871 u68 68),(R u101 Z2742 101),(R u101 Z2742 101)⟩,⟨Z3550,(R Z7404 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z1089 u69 69),Z5090,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨Z2124,(R Z6188 u88 88),Z2124,Z2124⟩,⟨(R u57 Z2949 57),(R Z7104 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨Z3823,(R Z7487 u80 80),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,Z7499,(R u1 Z9 1)⟩,⟨Z1095,(R Z5108 u112 112),Z1095,Z1095⟩,⟨Z2138,(R (R Z6312 u80 80) u98 98),Z2138,Z2138⟩,⟨(R u57 Z2954 57),(R (R Z7109 u71 71) u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z481,Z4256,Z7614,Z481⟩,⟨(R u27 Z1363 27),Z5315,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2304 101),Z6704,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3187,(R Z7205 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R Z669 u69 69),Z4552,(R Z7695 u98 98),(R Z669 u69 69)⟩,⟨Z1507,(R Z5472 u100 100),Z1507,Z1507⟩,⟨Z2560,(R Z6799 u68 68),Z2560,Z2560⟩,⟨Z3326,(R Z7308 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z896,(R Z4956 u100 100),Z7792,Z896⟩,⟨Z1608,(R Z5753 u100 100),Z1608,Z1608⟩,⟨(R u38 Z2770 38),(R Z6876 u68 68),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3569,(R Z7409 u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7522 u98 98),(R u1 Z37 1)⟩,⟨(R u70 Z1131 70),(R Z5151 u100 100),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2168 u98 98),Z6392,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7127 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z509,Z4328,(R Z7634 u88 88),Z509⟩,⟨(R u91 Z1389 91),(R Z5342 u100 100),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2352 u45 45),(R (R Z6746 u68 68) u71 71),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3207,(R Z7232 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u70 Z705 70),(R Z4624 u112 112),Z7721,(R u70 Z705 70)⟩,⟨Z1526,Z5572,Z1526,Z1526⟩,⟨(R Z2593 u98 98),(R Z6816 u68 68),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3412,(R Z7338 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z930,Z4996,Z7833,Z930⟩,⟨(R (R Z1657 u80 80) u88 88),Z5793,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2831 u39 39) u56 56),(R Z7050 u71 71),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩,⟨Z3619,(R (R Z7430 u80 80) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z161,Z4100,Z7550,Z161⟩,⟨Z1202,Z5184,Z1202,Z1202⟩,⟨Z2222,(R Z6490 u88 88),Z2222,Z2222⟩,⟨Z3095,(R Z7158 u71 71),Z3095,Z3095⟩⟩,⟨⟨(R u91 Z558 91),Z4400,(R Z7653 u88 88),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),(R Z5376 u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2407 u39 39),(R (R Z6764 u68 68) u80 80),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3259,(R Z7253 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z748,Z4704,(R Z7739 u98 98),Z748⟩,⟨Z1543,(R Z5653 u100 100),Z1543,Z1543⟩,⟨Z2649,(R Z6834 u68 68),Z2649,Z2649⟩,⟨Z3454,(R Z7358 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u91 Z982 91),Z5028,Z7852,(R u91 Z982 91)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5992 u68 68) u98 98),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R (R Z7072 u71 71) u80 80) u98 98),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,⟨Z3718,(R (R Z7449 u80 80) u98 98),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z4172,(R Z7574 u88 88),(R (R Z326 u5 5) u39 39)⟩,⟨Z1319,Z5235,Z1319,Z1319⟩,⟨Z2238,(R Z6554 u98 98),Z2238,Z2238⟩,⟨(R u121 Z3144 121),(R Z7176 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4476 u100 100),(R Z7677 u88 88),(R Z614 u80 80)⟩,⟨Z1482,(R Z5421 u100 100),Z1482,Z1482⟩,⟨Z2454,(R (R (R Z6781 u68 68) u80 80) u88 88),Z2454,Z2454⟩,⟨(R Z3289 u56 56),Z7281,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z796,Z4921,(R Z7762 u98 98),Z796⟩,⟨(R u27 Z1565 27),(R Z5714 u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u120 Z2684 120),(R Z6852 u68 68),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3512,Z7388,Z3512,Z3512⟩⟩,⟨⟨Z1042,Z5072,Z1042,Z1042⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6122 u71 71) u88 88),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2935 121),(R Z7091 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3775,(R Z7475 u80 80),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7506 u88 88),(R u65 Z19 65)⟩,⟨Z1100,Z5127,Z1100,Z1100⟩,⟨Z2143,(R Z6340 u80 80),Z2143,Z2143⟩,⟨(R u121 Z2974 121),(R (R Z7114 u71 71) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z485,Z4272,Z7620,Z485⟩,⟨(R u27 Z1374 27),Z5321,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2313 101),(R (R Z6732 u68 68) u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3194,Z7212,Z3194,Z3194⟩⟩,⟨⟨Z674,(R Z4568 u100 100),Z7701,Z674⟩,⟨Z1511,Z5527,Z1511,Z1511⟩,⟨Z2565,(R Z6803 u68 68),Z2565,Z2565⟩,⟨Z3351,Z7317,Z3351,Z3351⟩⟩,⟨⟨Z905,(R Z4969 u100 100),Z7796,Z905⟩,⟨Z1621,(R (R Z5761 u100 100) u112 112),Z1621,Z1621⟩,⟨(R u120 Z2780 120),(R Z6880 u68 68),(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3577,(R Z7414 u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R Z7527 u98 98),(R u1 Z44 1)⟩,⟨(R u70 Z1141 70),(R Z5158 u112 112),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2193,Z6406,Z2193,Z2193⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7132 u71 71) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4348,(R Z7639 u88 88),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R Z5356 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2377 u102 102) u112 112),(R Z6750 u68 68),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3211,(R Z7237 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u70 Z715 70),Z4644,Z7725,(R u70 Z715 70)⟩,⟨Z1530,Z5590,Z1530,Z1530⟩,⟨Z2618,(R (R Z6820 u68 68) u88 88),Z2618,Z2618⟩,⟨Z3418,(R Z7342 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z934,(R Z5002 u100 100),Z7838,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5851 u112 112),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2837 120),(R Z7054 u71 71),(R u120 Z2837 120),(R u120 Z2837 120)⟩,⟨Z3637,(R (R Z7434 u80 80) u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z165,Z4120,Z7555,Z165⟩,⟨(R Z1222 u8 8),Z5196,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2226,Z6516,Z2226,Z2226⟩,⟨Z3102,(R Z7162 u71 71),Z3102,Z3102⟩⟩,⟨⟨Z580,Z4420,(R Z7657 u88 88),Z580⟩,⟨(R u91 Z1425 91),Z5384,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2429 u103 103) u112 112),(R Z6768 u68 68),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3264,Z7259,Z3264,Z3264⟩⟩,⟨⟨(R Z773 u80 80),Z4732,(R Z7750 u98 98),(R Z773 u80 80)⟩,⟨Z1547,Z5661,Z1547,Z1547⟩,⟨Z2656,(R Z6838 u68 68),Z2656,Z2656⟩,⟨Z3470,Z7366,Z3470,Z3470⟩⟩,⟨⟨Z1002,Z5057,Z1002,Z1002⟩,⟨Z1822,(R Z6002 u68 68),Z1822,Z1822⟩,⟨(R u57 Z2916 57),(R (R Z7077 u71 71) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3724,(R Z7455 u80 80),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4200,Z7585,(R u65 Z441 65)⟩,⟨Z1330,Z5253,Z1330,Z1330⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,⟨Z3158,Z7185,Z3158,Z3158⟩⟩,⟨⟨Z618,Z4496,(R Z7681 u88 88),Z618⟩,⟨Z1494,Z5431,Z1494,Z1494⟩,⟨(R Z2461 u40 40),(R (R Z6786 u68 68) u80 80),(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨(R u120 Z3295 120),Z7285,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4930 u112 112),(R Z7766 u98 98),(R Z802 u8 8)⟩,⟨(R u27 Z1572 27),Z5722,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2697 u100 100),(R Z6863 u68 68),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3521,Z7393,Z3521,Z3521⟩⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R Z5078 u100 100),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u57 Z2067 57),(R Z6148 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),(R (R Z7095 u71 71) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3784,(R Z7479 u80 80),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7510 u88 88),(R u65 Z25 65)⟩,⟨Z1108,Z5136,Z1108,Z1108⟩,⟨Z2155,(R Z6354 u88 88),Z2155,Z2155⟩,⟨(R u121 Z2978 121),(R (R Z7118 u71 71) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z497,Z4292,Z7625,Z497⟩,⟨(R u91 Z1380 91),Z5329,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6736 u68 68) u71 71) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3198,(R Z7217 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z681,(R Z4588 u100 100),Z7713,Z681⟩,⟨Z1515,(R (R Z5544 u100 100) u112 112),Z1515,Z1515⟩,⟨Z2580,(R Z6807 u68 68),Z2580,Z2580⟩,⟨Z3357,Z7327,Z3357,Z3357⟩⟩,⟨⟨Z914,Z4979,Z7821,Z914⟩,⟨Z1629,(R (R Z5773 u100 100) u112 112),Z1629,Z1629⟩,⟨(R u120 Z2792 120),(R (R Z7038 u71 71) u80 80),(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3596,(R Z7421 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,Z7532,(R u65 Z69 65)⟩,⟨Z1152,Z5171,Z1152,Z1152⟩,⟨Z2200,(R Z6450 u88 88),Z2200,Z2200⟩,⟨Z3073,(R (R Z7136 u71 71) u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u91 Z541 91),Z4368,(R (R Z7643 u88 88) u98 98),(R u91 Z541 91)⟩,⟨(R u27 Z1397 27),Z5362,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,(R (R Z6754 u68 68) u98 98),Z2382,Z2382⟩,⟨Z3232,Z7243,Z3232,Z3232⟩⟩,⟨⟨Z724,(R Z4664 u112 112),Z7730,Z724⟩,⟨Z1535,Z5596,Z1535,Z1535⟩,⟨Z2636,(R (R Z6825 u68 68) u88 88),Z2636,Z2636⟩,⟨Z3437,Z7349,Z3437,Z3437⟩⟩,⟨⟨(R u27 Z954 27),(R Z5012 u100 100),Z7843,(R u27 Z954 27)⟩,⟨(R Z1736 u33 33),(R (R Z5960 u68 68) u71 71),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2858 u103 103),(R Z7061 u71 71),(R Z2858 u103 103),(R Z2858 u103 103)⟩,⟨Z3645,(R Z7440 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z4140,Z7559,(R u72 (R u70 Z285 70) 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5202,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2230,Z6524,Z2230,Z2230⟩,⟨(R u57 Z3112 57),(R Z7166 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z588,Z4436,(R Z7668 u88 88),Z588⟩,⟨(R u91 Z1429 91),Z5403,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2434 u103 103),(R Z6773 u68 68),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3270,Z7272,Z3270,Z3270⟩⟩,⟨⟨Z780,Z4908,(R Z7754 u98 98),Z780⟩,⟨Z1551,Z5684,Z1551,Z1551⟩,⟨Z2663,(R (R Z6843 u68 68) u98 98),Z2663,Z2663⟩,⟨Z3488,Z7378,Z3488,Z3488⟩⟩,⟨⟨Z1013,Z5062,Z1013,Z1013⟩,⟨Z1832,(R Z6016 u68 68),Z1832,Z1832⟩,⟨(R u57 Z2925 57),(R (R Z7081 u71 71) u80 80),(R u57 Z2925 57),(R u57 Z2925 57)⟩,⟨Z3752,(R Z7460 u80 80),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z455,(R Z4216 u100 100),(R Z7592 u98 98),Z455⟩,⟨Z1351,(R Z5261 u112 112),Z1351,Z1351⟩,⟨Z2253,Z6664,Z2253,Z2253⟩,⟨Z3174,(R (R Z7192 u80 80) u98 98),Z3174,Z3174⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z4516 u100 100),(R Z7685 u88 88),(R (R Z642 u5 5) u45 45)⟩,⟨Z1499,Z5443,Z1499,Z1499⟩,⟨(R u121 Z2523 121),(R (R Z6790 u68 68) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3303,Z7291,Z3303,Z3303⟩⟩,⟨⟨(R u65 Z862 65),Z4940,Z7778,(R u65 Z862 65)⟩,⟨(R u91 Z1586 91),Z5729,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2736 101),(R Z6867 u68 68),(R u101 Z2736 101),(R u101 Z2736 101)⟩,⟨Z3546,(R (R Z7399 u80 80) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1070,Z5085,Z1070,Z1070⟩,⟨(R u121 Z2106 121),(R Z6160 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,(R Z7101 u71 71),Z2946,Z2946⟩,⟨Z3811,(R Z7483 u80 80),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,Z7515,(R u65 Z32 65)⟩,⟨(R u70 Z1127 70),Z5142,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2164 u98 98),Z6376,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 Z2982 121),(R Z7123 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z504,Z4312,Z7630,Z504⟩,⟨(R u91 Z1384 91),Z5337,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,(R (R Z6742 u68 68) u71 71),Z2342,Z2342⟩,⟨Z3203,Z7225,Z3203,Z3203⟩⟩,⟨⟨(R Z696 u6 6),Z4604,Z7717,(R Z696 u6 6)⟩,⟨Z1519,(R Z5550 u100 100),Z1519,Z1519⟩,⟨Z2589,(R Z6812 u68 68),Z2589,Z2589⟩,⟨Z3385,(R Z7332 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z922,(R Z4992 u100 100),Z7827,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5780 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2824,(R Z7042 u71 71),Z2824,Z2824⟩,⟨Z3613,(R (R Z7425 u80 80) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4084 u100 100),Z7546,(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R Z5177 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2217,(R Z6476 u88 88),Z2217,Z2217⟩,⟨Z3077,(R Z7152 u71 71),Z3077,Z3077⟩⟩,⟨⟨(R u91 Z550 91),(R Z4384 u100 100),(R (R Z7648 u88 88) u98 98),(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z5371,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z6760 u68 68),Z2401,Z2401⟩,⟨Z3240,Z7247,Z3240,Z3240⟩⟩,⟨⟨Z737,Z4684,(R Z7735 u98 98),Z737⟩,⟨Z1539,Z5605,Z1539,Z1539⟩,⟨Z2644,(R (R Z6829 u68 68) u98 98),Z2644,Z2644⟩,⟨Z3445,(R Z7353 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u91 Z971 91),(R Z5020 u100 100),Z7847,(R u91 Z971 91)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5980 u68 68),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z7068 u71 71) u80 80),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,⟨Z3708,(R (R Z7444 u80 80) u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4156,Z7566,(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5216,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2234,(R Z6542 u98 98),Z2234,Z2234⟩,⟨(R u121 Z3137 121),(R Z7170 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z595,Z4460,(R Z7673 u88 88),Z595⟩,⟨Z1469,Z5409,Z1469,Z1469⟩,⟨Z2442,(R Z6777 u68 68),Z2442,Z2442⟩,⟨Z3277,Z7277,Z3277,Z3277⟩⟩,⟨⟨Z787,Z4912,(R Z7758 u98 98),Z787⟩,⟨(R u27 Z1558 27),Z5705,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u120 Z2674 120),(R (R Z6847 u68 68) u98 98),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3495,Z7384,Z3495,Z3495⟩⟩,⟨⟨(R Z1037 u88 88),(R Z5066 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1843 u40 40),(R (R Z6110 u71 71) u80 80),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2931 121),(R (R Z7085 u71 71) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3758,(R Z7471 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z472,Z4232,(R Z7596 u98 98),Z472⟩,⟨Z1355,(R Z5276 u100 100),Z1355,Z1355⟩,⟨(R (R Z2271 u100 100) u112 112),Z6690,(R (R Z2271 u100 100) u112 112),(R (R Z2271 u100 100) u112 112)⟩,⟨Z3181,(R Z7198 u80 80),Z3181,Z3181⟩⟩,⟨⟨Z647,Z4532,(R Z7691 u98 98),Z647⟩,⟨Z1503,(R Z5457 u112 112),Z1503,Z1503⟩,⟨Z2541,(R (R Z6794 u68 68) u88 88),Z2541,Z2541⟩,⟨Z3317,(R Z7300 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z878,Z4946,Z7785,Z878⟩,⟨(R u91 Z1596 91),(R Z5736 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2745 101),(R Z6872 u68 68),(R u101 Z2745 101),(R u101 Z2745 101)⟩,⟨Z3563,(R Z7405 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z1091 u69 69),Z5091,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z2128,(R Z6194 u98 98),Z2128,Z2128⟩,⟨(R u57 Z2950 57),(R Z7105 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3824,(R Z7489 u88 88),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35670 ok35670)
