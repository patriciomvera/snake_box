import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s18579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6936696424625011425292) (lf 57349) (lf 57349)) (lf 15906250925) (lf 6107603027) (lf 3195149)) (node (node (lf 1206980094170578948) (lf 129753110380576) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1387172460931514421) (lf 16443613413) (lf 3424599)) (node (node (lf 10671546503) (lf 130855172161606) (lf 10671546503) (lf 10671546503)) (lf 106115557138589) (lf 110621361578709332567834702) (lf 107212853280796)) (node (lf 53328528793629) (lf 56630687899719) (lf 25233924152) (lf 7822194192156302082076))) (node (node (node (lf 1597603) (lf 114358605185036) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 15101255893) (lf 3277083)) (node (node (lf 927828394321764486) (lf 130852622024736) (lf 927828394321764486) (lf 927828394321764486)) (lf 1515577) (lf 15504023721) (lf 3162479)) (node (lf 1269787) (lf 8523341871) (lf 1657386792662171696) (lf 1026927929504596020)) (node (lf 106113677910161) (lf 876635) (lf 2072701) (lf 76974940848136))) (node (node (node (lf 4764803079) (lf 103363622961166) (lf 4764803079) (lf 4764803079)) (lf 26941189365801) (lf 6510305311) (lf 3211569)) (node (node (lf 97317584773261) (lf 129755526299716) (lf 97317584773261) (lf 97317584773261)) (lf 864792845361676440) (lf 16846282987) (lf 3506553)) (node (lf 4093878299) (lf 11806208975238779502624) (lf 132507057660081) (lf 125357412778084)) (node (lf 3154452519) (lf 15906480325) (lf 8523735103) (lf 96766150443016))) (node (node (node (lf 9740205152082650513412) (lf 96767358402586) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 97318524493969) (lf 15101206689) (lf 3342661)) (node (node (lf 10403111059) (lf 8781541988576371720240) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 139104127590573) (lf 107213927612460)) (node (lf 2080595983) (lf 565315) (lf 8121131109) (lf 125353990062152)) (node (lf 11879653513) (lf 14027448463) (lf 139654890127584) (lf 7305793433487435923464)))) (node (node (node (node (lf 548871) (lf 108861046964236) (lf 548871) (lf 548871)) (lf 103915728511117) (lf 14430134419) (lf 3326221)) (node (node (lf 95118293082253) (lf 8707655924293503942688) (lf 95118293082253) (lf 95118293082253)) (lf 16376070325) (lf 1099008066820260036) (lf 3375461)) (node (node (lf 18143619768329) (lf 130857722298476) (lf 18143619768329) (lf 18143619768329)) (lf 139100905971869) (lf 132507192058031) (lf 107213658587176)) (node (lf 53328528777241) (lf 1035945575865442498) (lf 8389615675) (lf 783712101901647900))) (node (node (node (lf 73733) (lf 87970459942926) (lf 73733) (lf 73733)) (lf 97318524477583) (lf 15034138836) (lf 3277089)) (node (node (lf 79724190736521) (lf 108863462883376) (lf 79724190736521) (lf 79724190736521)) (lf 4362543145) (lf 131956832239784) (lf 3342703)) (node (lf 85232590957989897477251082) (lf 12953575583) (lf 132507192107217) (lf 107214866546746)) (node (lf 123705863938193) (lf 1794253) (lf 1711436586065690684) (lf 7674485120582419595272))) (node (node (node (lf 10134560903) (lf 8781541969884674048014) (lf 10134560903) (lf 10134560903)) (lf 62126769446959) (lf 8523571287) (lf 3424567)) (node (node (lf 114909770817673) (lf 129755660517446) (lf 114909770817673) (lf 114909770817673)) (lf 105016045559963) (lf 1941613) (lf 3375485)) (node (lf 4093878285) (lf 12953575613) (lf 1007733) (lf 1026906486611935260)) (node (lf 6912598055) (lf 5436465223) (lf 17114718399) (lf 114358336749576))) (node (node (node (lf 84122371432581) (lf 8707755000186771390490) (lf 84122371432581) (lf 84122371432581)) (lf 97318390276241) (lf 6778806307) (lf 3342663)) (node (node (lf 3557007385) (lf 107764756545596) (lf 3557007385) (lf 3557007385)) (lf 35738221912093) (lf 8855504637150434525356) (lf 107215269789760)) (node (lf 105014166282395) (lf 1728707) (lf 8389566549) (lf 138548129792072)) (node (lf 102266259734690) (lf 1712209) (lf 138554573062336) (lf 108860778528776)))) (node (node (node (node (lf 1204357) (lf 130851279847436) (lf 1204357) (lf 1204357)) (lf 1062952877965025420) (lf 14295916741) (lf 3260687)) (node (node (lf 918828892453732493) (lf 7674728328156437577760) (lf 918828892453732493) (lf 918828892453732493)) (lf 1396149973103722518) (lf 16040911075) (lf 3408231)) (node (lf 88520954929289) (lf 9298023808194401632412) (lf 8855513644349823500462) (lf 107213927022636)) (node (lf 10625756950164884652056) (lf 8486466157489704943750) (lf 17114833147) (lf 8855401012569777553438))) (node (node (node (lf 565253) (lf 103363622961166) (lf 565253) (lf 565253)) (lf 131403519221903) (lf 1794139) (lf 3522851)) (node (node (lf 97316511015049) (lf 130853695766576) (lf 97316511015049) (lf 97316511015049)) (lf 8120639529) (lf 16107995304) (lf 3391859)) (node (lf 981871590655615122) (lf 17114325179) (lf 16175194289) (lf 117660831105096)) (node (lf 8264866511433774596240) (lf 1925327) (lf 139105067180221) (lf 6493947543058389352456))) (node (node (node (lf 11208351879) (lf 87971265249306) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 12913288357932333449294) (lf 3522875)) (node (node (lf 7674566190327676371080) (lf 1933420) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16845856923) (lf 62129722662957) (lf 3539325)) (node (lf 103914654638221) (lf 106115557105825) (lf 2007267) (lf 94567664255020)) (node (lf 1384489) (lf 647239) (lf 17114833089) (lf 7231916385199915925512))) (node (node (node (lf 756683911430455428) (lf 130852219371546) (lf 756683911430455428) (lf 756683911430455428)) (lf 132504104607889) (lf 1876069) (lf 3293515)) (node (node (lf 10182836931263069306884) (lf 130854501072956) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 68723570810909) (lf 1957999) (lf 123158389719136)) (node (lf 105014032031887) (lf 11953868501719538221060) (lf 16980549861) (lf 1080981567977685078)) (node (lf 128655344124066) (lf 1513271052884099144) (lf 3252619) (lf 8707800026287440527368)))) (node (node (node (node (lf 1335431) (lf 7305793435686459179020) (lf 1335431) (lf 1335431)) (lf 34637904994319) (lf 1540278906820018198) (lf 3227925)) (node (node (lf 9961593105863866925062) (lf 8707755003485306273824) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1564839) (lf 15503777959) (lf 3178861)) (node (lf 10805780617) (lf 8523358271) (lf 62129856946225) (lf 878304193998700596)) (node (lf 10625756967207516209176) (lf 44535120437257) (lf 17114816747) (lf 1080987063388209224))) (node (node (node (lf 1105927) (lf 1163278) (lf 1105927) (lf 1105927)) (lf 131403384938639) (lf 14698569883) (lf 3359023)) (node (node (lf 114910844559503) (lf 129754989428796) (lf 114910844559503) (lf 114910844559503)) (lf 12416622745) (lf 16040960235) (lf 3408249)) (node (lf 1286173) (lf 1581121) (lf 1974509) (lf 131954482479176)) (node (lf 1368227) (lf 1053962173398220994) (lf 139104664527037) (lf 87970057289736))) (node (node (node (lf 1122313) (lf 114359544709146) (lf 1122313) (lf 1122313)) (lf 11216124835161333661736) (lf 12913288354633530064926) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 107763951239216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738222026797) (lf 13429788193594314407980) (lf 107212585435160)) (node (lf 1302559) (lf 12953526449) (lf 1859795) (lf 94567664648236)) (node (lf 10920724719606218145800) (lf 647183) (lf 16980517089) (lf 8707655911099364409352))) (node (node (node (lf 106507) (lf 107762877497376) (lf 106507) (lf 106507)) (lf 8855301943827497320592) (lf 1603345245797105732) (lf 3244369)) (node (node (lf 5838725143) (lf 129755526299716) (lf 5838725143) (lf 5838725143)) (lf 103916399665325) (lf 62129856897071) (lf 13087408248)) (node (lf 855771900802187406) (lf 954875284410613892) (lf 16443547829) (lf 1080990364070707302)) (node (lf 59926672416781) (lf 1080978823360118928) (lf 3211529) (lf 8781713103371979554824))))) (node (node (node (node (node (lf 155653) (lf 87970325725196) (lf 155653) (lf 155653)) (lf 12684992653) (lf 14430150867) (lf 3244301)) (node (node (lf 1206988890263601156) (lf 130852622024736) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 12617973941) (lf 15906676933) (lf 3162463)) (node (node (lf 14429708439) (lf 8781713137456840015942) (lf 14429708439) (lf 14429708439)) (lf 139101174472885) (lf 110620845065368920025317422) (lf 878296495940796446)) (node (lf 35736342749209) (lf 98530627489893313900199942) (lf 2056315) (lf 774704905868115996))) (node (node (node (lf 873787397950718084) (lf 129751768203276) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 14430150809) (lf 3326235)) (node (node (lf 927837190414786694) (lf 8781713116566119088160) (lf 927837190414786694) (lf 927837190414786694)) (lf 4362543157) (lf 16175128745) (lf 3211631)) (node (lf 32437673631771) (lf 8523341855) (lf 1657386792527724592) (lf 1080971125033140276)) (node (lf 123705863954577) (lf 12175328519692063621130) (lf 1711436586065756268) (lf 5903597689503081414664))) (node (node (node (lf 1543626759) (lf 107761669537806) (lf 1543626759) (lf 1543626759)) (lf 62125695688749) (lf 8523620439) (lf 3309873)) (node (node (lf 114909770817677) (lf 130855037943876) (lf 114909770817677) (lf 114909770817677)) (lf 1531963) (lf 1958123) (lf 3539321)) (node (lf 2214830093) (lf 11806208975238511067168) (lf 1974481) (lf 83572547977240)) (node (lf 6912548903) (lf 13758931085) (lf 1720444884832075838) (lf 103363220307976))) (node (node (node (lf 9740205152083657170950) (lf 8707655920994969059354) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030849705) (lf 1843361) (lf 3162439)) (node (node (lf 14161240211) (lf 8707800048277673082928) (lf 14161240211) (lf 14161240211)) (lf 35738221977645) (lf 130307497500845) (lf 107214061830190)) (node (lf 2080563215) (lf 581699) (lf 8121131093) (lf 126453501706312)) (node (lf 12416524425) (lf 16040714439) (lf 139654890127552) (lf 107761266884616)))) (node (node (node (node (lf 548883) (lf 114358605185036) (lf 548883) (lf 548883)) (lf 130304812916909) (lf 8043744303020015894674) (lf 3162383)) (node (node (lf 774704907479523460) (lf 8781442900588476366880) (lf 774704907479523460) (lf 774704907479523460)) (lf 16376103093) (lf 1892455) (lf 3391845)) (node (lf 2214797321) (lf 139100905906333) (lf 140203907735727) (lf 878300894926897196)) (node (lf 53330676293661) (lf 963883583311200390) (lf 8523833435) (lf 810733699665920028))) (node (node (node (lf 4630585349) (lf 7674566188674247294990) (lf 4630585349) (lf 4630585349)) (lf 131403519221927) (lf 14363033752) (lf 3326241)) (node (node (lf 88520417992845) (lf 114361021104176) (lf 88520417992845) (lf 88520417992845)) (lf 4362543129) (lf 131956832239784) (lf 3441009)) (node (lf 85232590957988797898440714) (lf 17114341567) (lf 132507192107185) (lf 1144021520219095098)) (node (lf 106113677861009) (lf 1925325) (lf 1711436585663037500) (lf 78074452492296))) (node (node (node (lf 11208302727) (lf 114358739402766) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 6107619359) (lf 3473719)) (node (node (lf 114910844559497) (lf 130855172161606) (lf 114910844559497) (lf 114910844559497)) (lf 12685107355) (lf 62129722712165) (lf 3391869)) (node (lf 88521223397517) (lf 12953575601) (lf 1007715) (lf 1026907586123563038)) (node (lf 11745435815) (lf 663631) (lf 140204511707326) (lf 1114120))) (node (node (node (lf 92919001391241) (lf 8781541976481743814682) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833321) (lf 6913024035) (lf 3490121)) (node (node (lf 5704491033) (lf 108864268189756) (lf 5704491033) (lf 5704491033)) (lf 68723839311917) (lf 9298240007368015970476) (lf 13087408200)) (node (lf 88521357582479) (lf 1859779) (lf 8389566517) (lf 139647641436232)) (node (lf 128654538801314) (lf 62128917192777) (lf 3162371) (lf 8707754990291166740488)))) (node (node (node (node (lf 1335429) (lf 96766418878476) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 16443416773) (lf 3293455)) (node (node (lf 918828892453707908) (lf 107762877497376) (lf 918828892453707908) (lf 918828892453707908)) (lf 1564857) (lf 15504007367) (lf 3424615)) (node (lf 10805780631) (lf 4362592315) (lf 9372026984762365821102) (lf 1026927928967725100)) (node (lf 87046201075363972919820312) (lf 44535120453701) (lf 16980599019) (lf 783718698971414568))) (node (node (node (lf 9463472261) (lf 107761669537806) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 745555) (lf 3375401)) (node (node (lf 114908697059465) (lf 107764756545596) (lf 114908697059465) (lf 114908697059465)) (lf 8120639513) (lf 7449976939) (lf 3539315)) (node (lf 981886983952629915) (lf 12819226783) (lf 16175194321) (lf 123158389325896)) (node (lf 8265006124671624773784) (lf 1794243) (lf 16980549869) (lf 7231817306008113594376))) (node (node (node (lf 13355835527) (lf 87971265249306) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681343016) (lf 12913153246644708950046) (lf 3350935)) (node (node (lf 7674638247921714299016) (lf 1949806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1126004373065261210) (lf 68727060930605) (lf 3359103)) (node (lf 87971467575436) (lf 12953559217) (lf 2007251) (lf 1008900884195442732)) (node (lf 26940786663433) (lf 7449731143) (lf 17114734817) (lf 7305703361494888349704))) (node (node (node (lf 756688309476966532) (lf 8781713113267584204826) (lf 756688309476966532) (lf 756688309476966532)) (lf 7084346957107568115856) (lf 59930162520133) (lf 3342667)) (node (node (lf 10182981046451145162756) (lf 7674737355146901635140) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 106115557187765) (lf 69826572574827) (lf 125357412974692)) (node (lf 7010483411371519295630) (lf 11953940559313576148996) (lf 16980549845) (lf 1080987065535823968)) (node (lf 1417261) (lf 1513271053890756686) (lf 3547567) (lf 8781587002582412951560)))) (node (node (node (node (lf 1597575) (lf 7674728317161321299980) (lf 1597575) (lf 1597575)) (lf 61026184060943) (lf 14430134471) (lf 3162395)) (node (node (lf 9961593105864873598986) (lf 8781541979780278698016) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564823) (lf 131407143297191) (lf 3195245)) (node (lf 12416458905) (lf 4228341791) (lf 62129856716849) (lf 878307492533633076)) (node (lf 106113677910173) (lf 1477220814650114056) (lf 17114816731) (lf 8855464099248444571744))) (node (node (node (lf 1006706695) (lf 129751902421006) (lf 1006706695) (lf 1006706695)) (lf 131404458745999) (lf 16846119067) (lf 3408175)) (node (node (lf 88520417976457) (lf 108864805060676) (lf 88520417976457) (lf 88520417976457)) (lf 12953526441) (lf 15906726115) (lf 3424633)) (node (lf 2214830107) (lf 35738221944865) (lf 16175177937) (lf 13087211592)) (node (lf 1859747) (lf 14027432133) (lf 1139548161054703804) (lf 7674566185375712411656))) (node (node (node (lf 40134926082057) (lf 1261594) (lf 40134926082057) (lf 40134926082057)) (lf 97318524526761) (lf 1843297) (lf 3178821)) (node (node (lf 221203) (lf 8707746005082144538672) (lf 221203) (lf 221203)) (lf 35738222026781) (lf 13429788193594314358828) (lf 107212853870620)) (node (lf 18144022454287) (lf 12953526433) (lf 137455329886418) (lf 1135001673762045996)) (node (lf 11879653543) (lf 7449731087) (lf 16980517057) (lf 8781442887394336833544))) (node (node (node (lf 122891) (lf 108862389141536) (lf 122891) (lf 122891)) (lf 8855301943827497287824) (lf 15906676963) (lf 3260753)) (node (node (lf 10671562903) (lf 130855037943876) (lf 10671562903) (lf 10671562903)) (lf 103916399599773) (lf 69826572574767) (lf 138551552508028)) (node (lf 1318945) (lf 1026932878448541828) (lf 16443416757) (lf 6346436651858344083484)) (node (lf 59927477723149) (lf 8855446076609906966672) (lf 3227913) (lf 78074720927756))))) (node (node (node (node (node (lf 90119) (lf 96766418878476) (lf 90119) (lf 90119)) (lf 15906349229) (lf 14698586323) (lf 3260685)) (node (node (lf 1206988891270258698) (lf 7305703374689027883040) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 134153036562613) (lf 16443547845) (lf 3318163)) (node (node (lf 14429642887) (lf 129756331606096) (lf 14429642887) (lf 14429642887)) (lf 106115557073053) (lf 110621361578709332567638062) (lf 107212987498526)) (node (lf 53328528793625) (lf 98531217785703672605851654) (lf 8523849851) (lf 9297933718055750565916))) (node (node (node (lf 1089541) (lf 130851279847436) (lf 1089541) (lf 1089541)) (lf 11879702671) (lf 15101255833) (lf 3178785)) (node (node (lf 927837191354318991) (lf 103365904662576) (lf 927837191354318991) (lf 927837191354318991)) (lf 3825639465) (lf 16175112361) (lf 3285391)) (node (lf 85231410240267290920763402) (lf 12953575611) (lf 16175194349) (lf 107214464286772)) (node (lf 106113677893785) (lf 1695949) (lf 14020088513050675347516) (lf 78074452492296))) (node (node (node (lf 4764852231) (lf 7674737325460087685134) (lf 4764852231) (lf 4764852231)) (lf 35737416622121) (lf 6510272543) (lf 3391797)) (node (node (lf 114910844559501) (lf 114362497499206) (lf 114910844559501) (lf 114910844559501)) (lf 1414197357364871227) (lf 1925347) (lf 3187075)) (node (lf 4093911069) (lf 11806208974138999439392) (lf 1974449) (lf 85771571232796)) (node (lf 3154436131) (lf 15906480269) (lf 17114816751) (lf 107761266884616))) (node (node (node (lf 9740205152083657170948) (lf 103364428267546) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 106114751783057) (lf 15101206689) (lf 3211591)) (node (node (lf 5704458259) (lf 129754184122416) (lf 5704458259) (lf 5704458259)) (lf 35738221977629) (lf 9298240007368016167116) (lf 107214464483380)) (node (lf 88521357615255) (lf 1614019) (lf 8121131061) (lf 131951059927112)) (node (lf 828759099802173576) (lf 13893165199) (lf 139654889996480) (lf 8781532959386884407304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1146892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304007577741) (lf 1744981) (lf 3211535)) (node (node (lf 918820095555379332) (lf 103364830920736) (lf 918820095555379332) (lf 918820095555379332)) (lf 516153) (lf 1612349146651181094) (lf 3457381)) (node (lf 3825410057) (lf 7084401006900703232156) (lf 140203773452463) (lf 878304193461829676)) (node (lf 53330676293657) (lf 1035941177349128326) (lf 8523833403) (lf 1144000075715379228))) (node (node (node (lf 106501) (lf 87970459942926) (lf 106501) (lf 106501)) (lf 105015240155279) (lf 15034138776) (lf 3359011)) (node (node (lf 97316511015053) (lf 1441840) (lf 97316511015053) (lf 97316511015053)) (lf 8120705081) (lf 15436906664) (lf 3457393)) (node (lf 102815008792731) (lf 12819325103) (lf 1974511) (lf 107215269199936)) (node (lf 123708011454617) (lf 1695939) (lf 16980599021) (lf 8781289765007005958152))) (node (node (node (lf 13355786375) (lf 129751902421006) (lf 13355786375) (lf 13355786375)) (lf 62125695672361) (lf 8523571231) (lf 3522871)) (node (node (lf 114910844690577) (lf 1704016) (lf 114910844690577) (lf 114910844690577)) (lf 16845873339) (lf 62129722712109) (lf 3416479)) (node (lf 103914654638235) (lf 12953575585) (lf 1666398940121808978) (lf 1080950781652107294)) (node (lf 15503532199) (lf 7449747535) (lf 17114833137) (lf 129751499767816))) (node (node (node (lf 6198790635083801870468) (lf 114359544709146) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751766673) (lf 15504023779) (lf 3162443)) (node (node (lf 5704687641) (lf 114361826410556) (lf 5704687641) (lf 5704687641)) (lf 68723839311901) (lf 9298226494919463764140) (lf 116561319952468)) (node (lf 105014166282383) (lf 1613893) (lf 7852564565) (lf 1026937272937513044)) (node (lf 128655344124076) (lf 12396716473473078771784) (lf 3195139) (lf 8781541966586139164680)))) (node (node (node (node (lf 1597573) (lf 8707655913298387664908) (lf 1597573) (lf 1597573)) (lf 26941189316623) (lf 134154714497220) (lf 3326223)) (node (node (lf 1171471) (lf 8781532972581023940640) (lf 1171471) (lf 1171471)) (lf 1515687) (lf 16040911047) (lf 3457383)) (node (lf 10268893321) (lf 4362592303) (lf 1974385) (lf 107213927415852)) (node (lf 10625756967207516225564) (lf 40136939708425) (lf 16980599003) (lf 864786790799114286))) (node (node (node (lf 13221568645) (lf 108861181181966) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 1007707) (lf 3408169)) (node (node (lf 97317584773263) (lf 108864268189756) (lf 97317584773263) (lf 97317584773263)) (lf 12953526453) (lf 7315742819) (lf 3252619)) (node (lf 981886983818403986) (lf 17114325167) (lf 16175194289) (lf 125357412614216)) (node (lf 1335331) (lf 1925315) (lf 16980549821) (lf 84671522357256))) (node (node (node (lf 13355901063) (lf 96767358402586) (lf 13355901063) (lf 13355901063)) (lf 11216124826914795126824) (lf 12913288357932333383710) (lf 3440961)) (node (node (lf 7674638256168252850316) (lf 130857722298476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1548349) (lf 68726792429613) (lf 3383707)) (node (lf 103364831715482) (lf 12953559201) (lf 2056419) (lf 1026915282704957484)) (node (lf 31339370061833) (lf 5302181903) (lf 17114734785) (lf 7674638242969750470664))) (node (node (node (lf 756688309946753158) (lf 96767761055776) (lf 756688309946753158) (lf 756688309946753158)) (lf 8855301943827497320616) (lf 64328745918533) (lf 3178833)) (node (node (lf 2080579607) (lf 108864805060676) (lf 2080579607) (lf 2080579607)) (lf 106115557187757) (lf 62129856929839) (lf 126456924602470)) (node (lf 720663361889681550) (lf 11953940565910645915652) (lf 16980549813) (lf 125353990226020)) (node (lf 33538393350157) (lf 1513271053890756680) (lf 3383707) (lf 129751499767816)))) (node (node (node (node (lf 1335443) (lf 107761535320076) (lf 1335443) (lf 1335443)) (lf 11142112670088899641358) (lf 14430036119) (lf 3195163)) (node (node (lf 96217938927759) (lf 114359947362336) (lf 96217938927759) (lf 96217938927759)) (lf 1368215) (lf 1071983720075411622) (lf 3309933)) (node (lf 12416393353) (lf 8523341883) (lf 62129722499121) (lf 107214463893556)) (node (lf 88521357598865) (lf 745551) (lf 17114816699) (lf 1080987063925211232))) (node (node (node (lf 1543577607) (lf 130851414065166) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 137453652033690) (lf 3440943)) (node (node (lf 97316510998665) (lf 114362363281476) (lf 97316510998665) (lf 97316510998665)) (lf 12953526425) (lf 16846266603) (lf 3449251)) (node (lf 18143888236557) (lf 11806208975238779568176) (lf 16175177905) (lf 138551552344136)) (node (lf 1368103) (lf 15906513101) (lf 2089087) (lf 87970057289736))) (node (node (node (lf 9740061028098481635332) (lf 129752707727386) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 106114751783085) (lf 6510223393) (lf 3195205)) (node (node (lf 1812127763) (lf 108863462883376) (lf 1812127763) (lf 1812127763)) (lf 68723839311931) (lf 132507057823917) (lf 107212988088350)) (node (lf 2214846491) (lf 12953460897) (lf 2007157) (lf 1026922979286351930)) (node (lf 11342766217) (lf 14027448519) (lf 16980385985) (lf 7231970428395444469768))) (node (node (node (lf 221195) (lf 114359947362336) (lf 221195) (lf 221195)) (lf 8855301943827363070096) (lf 15369789637) (lf 3293521)) (node (node (lf 14429659287) (lf 114362497499206) (lf 14429659287) (lf 14429659287)) (lf 139100906021021) (lf 69826438324271) (lf 139651064135806)) (node (lf 18144022470681) (lf 1026937276495052932) (lf 25233924212) (lf 756690504137375772)) (node (lf 12685025453) (lf 1080987069898670224) (lf 3326217) (lf 84671790792716))))) (node (node (node (node (node (lf 155655) (lf 107761535320076) (lf 155655) (lf 155655)) (lf 15906218125) (lf 14698602707) (lf 3293453)) (node (node (lf 9887652997285959254020) (lf 96767761055776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 134153036562613) (lf 134706081079493) (lf 3514795)) (node (node (lf 1253401) (lf 130855843250256) (lf 1253401) (lf 1253401)) (lf 139100905971885) (lf 110621361578709332299202606) (lf 1080950779504255006)) (node (lf 53330676293663) (lf 98531217821735768159698950) (lf 8389615707) (lf 9371720694350722990108))) (node (node (node (lf 872488965) (lf 84671925010446) (lf 872488965) (lf 872488965)) (lf 16040468655) (lf 15101239449) (lf 3211553)) (node (node (lf 927837191354310790) (lf 107763951239216) (lf 927837191354310790) (lf 927837191354310790)) (lf 8120639541) (lf 16108011748) (lf 3309935)) (node (lf 85232590831888008332066826) (lf 12953575599) (lf 16175194349) (lf 878307492936286266)) (node (lf 106113677893777) (lf 1679555) (lf 1711436586065756220) (lf 7305550239107557474312))) (node (node (node (lf 9597689991) (lf 108861181181966) (lf 9597689991) (lf 9597689991)) (lf 62125695688745) (lf 8523620383) (lf 3359031)) (node (node (lf 97317584773257) (lf 1622086) (lf 97317584773257) (lf 97317584773257)) (lf 11585104751533025091610) (lf 2056427) (lf 3219847)) (node (lf 33537319477261) (lf 106115691421873) (lf 16174948529) (lf 954848892573876252)) (node (lf 6912532515) (lf 1695823) (lf 17114816703) (lf 108860778528776))) (node (node (node (lf 84122371432583) (lf 108861986488346) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766697) (lf 6913040483) (lf 3227975)) (node (node (lf 5704491027) (lf 130853695766576) (lf 5704491027) (lf 5704491027)) (lf 68723839311925) (lf 9298240007368016167084) (lf 107214867136570)) (node (lf 88521357615247) (lf 1630403) (lf 8389566565) (lf 9664659528)) (node (lf 12550791341) (lf 16040714383) (lf 139654084690112) (lf 7674737322161552801800)))) (node (node (node (node (lf 1106053) (lf 129751768203276) (lf 1106053) (lf 1106053)) (lf 130304812884109) (lf 5704933445) (lf 3244303)) (node (node (lf 918828891648401540) (lf 8707709967489032486944) (lf 918828891648401540) (lf 918828891648401540)) (lf 516135) (lf 1612345298024710182) (lf 3359079)) (node (lf 31338296188937) (lf 9298023808194401697964) (lf 9372026984762366017742) (lf 878307491996762156)) (node (lf 10625612834976808796184) (lf 1035945575395639430) (lf 8255266875) (lf 9371954881531346681884))) (node (node (node (lf 4630618117) (lf 96766553096206) (lf 4630618117) (lf 4630618117)) (lf 131404458762415) (lf 15034122392) (lf 3457315)) (node (node (lf 88520417992841) (lf 129754184122416) (lf 88520417992841) (lf 88520417992841)) (lf 3825541145) (lf 16108011688) (lf 3482023)) (node (lf 837756402579759250) (lf 12819325087) (lf 16175194321) (lf 116561319460936)) (node (lf 123708011454609) (lf 1794255) (lf 16980598973) (lf 84671522357256))) (node (node (node (lf 10134610055) (lf 130851414065166) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 8523538463) (lf 3359035)) (node (node (lf 6493974569610265067656) (lf 130855843250256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819325083) (lf 68727060930661) (lf 3441021)) (node (lf 103914386186381) (lf 12953559225) (lf 2056437) (lf 837764098355052588)) (node (lf 15503581351) (lf 5436465167) (lf 17114833121) (lf 130851011411976))) (node (node (node (lf 684626317392527492) (lf 129752707727386) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751733905) (lf 8634112179769926238370) (lf 3195211)) (node (node (lf 5704687645) (lf 129754989428796) (lf 5704687645) (lf 5704687645)) (lf 68723570810925) (lf 9298240007367613317292) (lf 117660831580246)) (node (lf 87421577519247) (lf 55531042054213) (lf 7852564533) (lf 1135023663994601556)) (node (lf 128655344107682) (lf 1513262256791076936) (lf 3227907) (lf 114358336749576)))) (node (node (node (node (lf 1204359) (lf 103363488743436) (lf 1204359) (lf 1204359)) (lf 61026184060967) (lf 1761367) (lf 3178773)) (node (node (lf 9961593097067773902854) (lf 108862389141536) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1515671) (lf 16040911015) (lf 3539303)) (node (lf 101715631349897) (lf 4362592287) (lf 62129856946257) (lf 107214061240366)) (node (lf 10625756967207516225560) (lf 44535120453641) (lf 16980598971) (lf 8855446060660679245876))) (node (node (node (lf 13221601413) (lf 114358739402766) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 745499) (lf 3457321)) (node (node (lf 114909770817679) (lf 1540156) (lf 114909770817679) (lf 114909770817679)) (lf 12416622761) (lf 8255299691) (lf 3375481)) (node (lf 981886983952621714) (lf 17114325151) (lf 132507191877809) (lf 126456924258376)) (node (lf 159435763007523) (lf 1925339) (lf 16980484285) (lf 8781343808202534502408))) (node (node (node (lf 13356032135) (lf 108861986488346) (lf 13356032135) (lf 13356032135)) (lf 11216124835161333678124) (lf 12913288357932064948254) (lf 3522881)) (node (node (lf 7674638256168252850312) (lf 103365904662576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738222026805) (lf 13429734148749317144620) (lf 3441023)) (node (lf 103364831715468) (lf 106115288670369) (lf 2056403) (lf 1080958478233501740)) (node (lf 1333096279248805926) (lf 909391) (lf 17114603713) (lf 96766150443016))) (node (node (node (lf 756688309946753156) (lf 103364830920736) (lf 756688309946753156) (lf 756688309946753156)) (lf 8855234388183685070992) (lf 1603345246266892386) (lf 3211601)) (node (node (lf 5838675991) (lf 114362363281476) (lf 5838675991) (lf 5838675991)) (lf 106115557187741) (lf 69826572574823) (lf 131954482741360)) (node (lf 855771900802187414) (lf 1026937276964839618) (lf 16443547861) (lf 1135032460087623780)) (node (lf 59927477755949) (lf 1080987069898670284) (lf 3178761) (lf 130851011411976)))) (node (node (node (node (lf 1597587) (lf 108861046964236) (lf 1597587) (lf 1597587)) (lf 11142328850567662002214) (lf 118211594469526) (lf 3244315)) (node (node (lf 783713206245908614) (lf 129753110380576) (lf 783713206245908614) (lf 783713206245908614)) (lf 104465954029718) (lf 16175128805) (lf 3342701)) (node (lf 828750302635278472) (lf 4228243487) (lf 1657386792662171728) (lf 954870335466537012)) (node (lf 106113677910169) (lf 647179) (lf 9372081034554964132026) (lf 76974940848136))) (node (node (node (lf 2617319431) (lf 8707655914397899292686) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 8523620443) (lf 3178801)) (node (node (lf 114908697043081) (lf 1605700) (lf 114908697043081) (lf 114908697043081)) (lf 12416524441) (lf 1941739) (lf 3473785)) (node (lf 1946378253) (lf 11806208975238779568160) (lf 16175177905) (lf 139651063988296)) (node (lf 2751782947) (lf 14027432077) (lf 8523833455) (lf 8781370829800298774536))) (node (node (node (lf 9740205143286557491204) (lf 7305703371390492999706) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 106114751783081) (lf 1843409) (lf 3227973)) (node (node (lf 5570256915) (lf 8707755012281399296048) (lf 5570256915) (lf 5570256915)) (lf 68723570860085) (lf 139104396091565) (lf 107213659177000)) (node (lf 2214846479) (lf 7121298999747529801888) (lf 8389599349) (lf 1080969473349779520)) (node (lf 12416589993) (lf 16040730831) (lf 16175079617) (lf 103363220307976))) (node (node (node (lf 1155085) (lf 1310752) (lf 1155085) (lf 1155085)) (lf 4094107701) (lf 130307497681093) (lf 3342673)) (node (node (lf 14429642899) (lf 129755660517446) (lf 14429642899) (lf 14429642899)) (lf 106115557138605) (lf 69826438291503) (lf 107212584845336)) (node (lf 35736342749213) (lf 1630279) (lf 206716307144760) (lf 6862963500321660567580)) (node (lf 11879686285) (lf 1080987069898653840) (lf 3178765) (lf 87970325725196))))))
set_option maxRecDepth 524288 in
private def p18579 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa424bdc21b126524d60b0868d000e025a490c4b304361412486c0530ca51b561f2805301411b3601d85ff125a24fa365c0db02721a3231ec0270c791b1e02389208d8b01e44bd46b580f226722f8c02f0be11ace016897e8d5f0f2449a46a5879227f20bcc56502f11a8622f89da8d371304352468d80fa261a1b8c36106e10dd61b0837486e70d841b9438786c60e1a092c07d024904ae03e812a825301f4094438586c60e12093c07d024d026e03d809a812f01ec04b438386c60e0a343c3131219020603c8080810b01e4042408780f2021a32cc3e713ad194e1f189a68bdb19642f646518cb21942311c6530c451856329861487471b1c1d1400d8d8e0032335c6870cd506de35781b68d171abc34646838d9a1a6a338c6cd0d9519be366868a8c5b1b5431646398daa18e22f7c6b50bdd199e35a86668c5f1b1431745eb8d8a17aa336c6c50d41192e36286828a9b1acc2a643a38cde0e8a318c671074518be33683a28523192c14841b78c5e06da316c62d036d17b631881b6801b17b400645ef8bde00322f5c5eb001924ce1ea807b1265265e1b2899892230c844cb439186ce0e421c4c3670711102e1b4840a86f30d941bc456f8ade24421c7c367071d0e2e1b3838a88df0dac237437786ca0dda1bec36506f90dee1b2837a84730f9c11c491b86ca246a508c0b5141f014c1f2893c92ff01e409f80db12fe021a506c65d0bf1282e2a285e694130f8c1dc46a784520a7a342c6850d4d281e23e84850ab526c61f389b0940b03ac02f40f7818e27ea04cc04500f60d8c2fc860d0cca017c030809701320e0c07b831f038218f2500c59703dd06c603d85f90c1a017c04b810702b206c235ec0490d7912a60e884a8926b01e450046bd80960a7a324c4b30a0918f64d7805f055e24d226dc5a108e2136a10fc2910c921af431e821e92ab25540eb4a03806602324ffc393005e27fc1f84a01804e28022fec6530bf928064fe89ff8cee180404049fd872e0fc24fdc11900ef078403ac075001e01da4fcc4c3044e07aa4fbc041135d08e60288239014527d62b885ba93e705bc14f49f183c60a7a326c2910cb219324f7c107085d1876363861c93db12c4257846d093927ae2fc86018d8e18024f4c10b00bd14ce232853307f9279e23283fc936b009c4da49e5846a0a7a4f1c32f05a52786314818e93bf0cec12b46938d7a1a4a4eec4c303d91ac6201855a8d371ac42a644a9891612a2032c69b0d8e19da031c0650002018a4edc54307ed1a0629783f68c331ad430c46258d7a1a0230dc61b0d8a18924ecc0470152028a4ebc237138927560238033015201c2315c6530c55274e29685e093a306842f249cf86ca00d41bd45558aa215542dd49cd86d6156a4e4c14b139202324e5c2bd06bd27261d48130930b004409a46098ca618221cfc39f073a2612352c52d0b8a144a314c6a50c51271e261821103d927162618512938702944e0c0a7008e03624dfc047015202824dec047015e02824ddc4c303e126e60138082936f14c428849b5810217fc30086c50d8e186c2fc8127000e01824d9c0b5136308c405149af804e0182310c6a50c4126b601a80728b6b16bc2da855a935701341c649a99352020a1a6c34d06b60a7a4d4c92709b1269e24a838c8a1717a428585e4934b08dc05146438d0a190a4bdc02f12f5268e03c802d028602024d0c16b02da0a7a4cfc1c3121526760168087124e135a34ec6850d39266e1e18092933300d41be49978b0a13ec2e1499585720a1a305c05f0c161b142fb46738ce60e8a4c9c65d0ced2646017898f81060fbc4c6c6090ca619fa4b5c0830c0601842fdc6b50bf51b4e4b586d293171834163c6c70d35048e09182c693131b543694987886e0584093498581b6049a4c1c97901052606306865d8d8e19724bfc12712fb24ac2ff497b81020dc44bcc6090ca619824bbc6670d6a183a32bc6570cb21b42327c6d50c9d25d623d855a92e704640374179854e05e24b8c3350a2124d60eb8291126a18ca4b7c575051125b62ba828692d71b5435b4965856225924b4c96103b118de357863692cf195435dc6bd0d7525960ec89638afe258631b86af0d7d0a06158856502f315fc14086450d7105d60ba829b02f11a560c886278c021b1c31345f38be6195a323c6af0d29191636686448beb17d432382908d1f1b5434746ad8d5e1ab24afc5910ab525762bc828892b7046403949598b3a156a4abc5890589255634786d50c65254e2b985ba92a300dc046494f86b20d2c14f465f8d6a197a48dc03712350e361b3838c929b00dc1e1808e92970954320c6010d8e1902490c0a1014601c4037810306660afc4904949844e14422f8c0830c0617c432f8372928f081c2744945859205a40974943843624fa4a0c3df0a5e0fe2041c079010524fe03d8098927b0894051493b8032004c49cc1e100e1198e3628662926f146426b49358daa191a499c045013124c61ef83f8925f17fc496c6c50c150446088829e92571b1430d49298c3a1b1c30649278d3a1a143034925877e023a1ffc3e101450ff61fe83a507fd248e2b485a69243073414f491f86621674169491d87ce029a48dc3c306f5246618b81870685245e2868915839e1272489c41f01fa10ba488c2a305c60a02487c1df03b60a7a486c2a305ae0cf2485c4670919) (ReplayFast.packedGroup 6 0xf2c5874b5f879e182e01d860b127d24d623e8491152919ee495892d07b224d2310c6210cf52c3e300867707e1149e2938b0e954f00bc5534b5d892a12ba07fc0ff004522e62bd8288914b07ec45248af915e07d445c4b5b879e026a5acc3cf07e12b562b28ad48d571aec3554b578c9e1b224c1c02f13060dc25aac3c907e12d4e01d806096a30edc1d48093002607ba2f8c3610be126064c08932969f11141f74b4d81b62a425a5c92d12652a4652e8a908d7b1af40394b498bfe020a340c3df0d012d1e25983cd0c5d2d1628e83f2948f00ec52385fe968707e428c84d8968300cc05d806e8c7318e43194b3f808a0e12599c601125a2ccc0404101820203ec0374b3d80de01c40e58ac6959b00cc5664b3b86a209e21c1c04507052ce601a86c6966f247c4dd4b35931a0fca31ec0270076285404b89af00be0c7c07a8241038218f2599c001012d2cc61d583a9059604d4597c01d03dd2cb602083828c2f264c1b8439f805e0202079c10b0276036c0798617125a24ac1cf4a3d806628f44ec4acd878a2b322cac3e713b113be2b0857c89cf139c1d584ee80b7016c4b245938b2616541dc4b2b8642170a11dc23b02da0292594c04d0ca52c9e1c983ee964b0d841cc85f09647014c1f280a2964316142e14b1f809a0e2c212806e963b0c6419f4b1b862e0cfa184c3091329278e09689e296330c5c58bc2ad0afe2c564b3833e962714743524b11879e0fc457d893e961f12e42754b0d818a0242585c3bd07ed2bbe03d8161086e2bbc04b4b0981820242582c6030c02197c582837295eb2bd43524b07866e172a582c0410bf2199402f8061070a2aee1578aba8cdf075c337847682d714c40b54b03876e13a2337c66f0c692c062bf8967067927a601489e88237046c089829e95ff291c2fb4a558906295257ec35d04f92bee30a867e95f317f433f4af780822a8e0138aa295eb199c33c4af3804e135c493808295e326340414a5b81b6296a31fc92d0c7d2bbe30a867295db00ac1ea839514462bae4c08372945b15e41424631945a18c2574c59705a52b9e241891a94ef0f1453b4ae1815a2b82572c1d104ed2b860ff8ae095c717f40304ae1844a023c05183ab15bf00640f54add808a0f5404b4adb883a0e2a56cc1d100e926fe4df833313b12b5e10d809a8d8f0f94026838d0d8e0e2a564c0331591250e1ed894295ab0a9c2bf4ad3823a2792568c0a9008e00cc0374acf8ce21692566c0bd041a023a243c43b087211fe23f84870ab50e7e01d839e959700dc1e18ac9817a07fc0474937896624da49ec047127927c60ee89f0958f047408a829e958b011c0378071023a04540ee89e5053e05c404f4a758162089453a46a781421a9c0514ac381b62afa4f2c23313c91a9e19986a6927b02c449e4ac18bf218045154abf82ba10dc0934aa382862a8a55ec23b138501460278051053d27ce0b889f295472a8c0404abb838625544cf461b8c360642504c36714112ae655581910c52184255bc48306ed2ad602b829e956717fc4968aab87b22aaa1cfc15b073e025a558caa50c192abe02283d502b604f4556c097125e0202555c15f012d2aa601d805e954f25e40404aa58c02268a551c6030bf627a2550c1eb03de072c196823c95370f1454d4a9f806e081c4cd4a9d806602ec0464a9b840e024a54cc3c5018208340484a9789320e3a54ac1bb08dd2a2654489329527031c03b4a9187b2058404d4a8f8b2e278a546c0af1517011c4d2c3e7134926ce1f389b292f325e41b94a898c1a18040414a87897a12ec2ad468d81b604fc3464a85870a084c2458510950712f425d8116950308042744a2589720f8c2928a24942f0f6450b4a09897228224bbc38512ee24ca50dc9b913d626ba4d0c4bf040207aa1abc4390ab505ae05a8a1b046208e40b6816b1342243c1ab827a94ff119c0e1848d0ada29f6348866f08ed28fe09f8a3e94f727ac4dc4a798cba17ec502837094ef081c0474a758402078429e827694e70f0424189ce94e324bc4994a6f897e08045264a6d8c02021a525c035149529ae2d9855a94d3118c2f44a6788c629962f485e70b22172a198c3310b3a172a4bac48112e9191e1d283b109d10a46323829094c714e42744a61897214ac2744a5f85a6165c29e84ea94730f6c51c4a5d8c1a18743464a558972295252dc4370ce6188c09341178822104c2ad4111822e044252cc6610c12020252bc5ff0101295629384e894a70cb41694a518cca293e3008080949b0f0429e848309d1292e026806e9493118c2174a47925a025a522c5770829290e06081ff1486004c04541b788e606da521c1ff13f1290624a83888c3f0dec1bc84110aee11f42ad45ef842624fa095c1eb03da06d416185ef0c3e04aa506ca0d06e528fe06d8126947b0e940464a3b818228ea4a8c3c312a128ee0ff894c947300ec4a14a378b96178a51ac463085928ce08c842e94630f940298213014d28be00981ea82c7058c32646b382c21aca516c6850a0528ae01380809453130c513c3e3144b12542884a238076025a510c1f91371287e0fc8986943b084c4e34a1b816a08c41f380a4943300ec50bc161012d285601d893e94270ec40f549fd87ca014c4d249db8cae169a4ebc3e500a6029a4cec601130d266608c842c930f00b4041497f8106000449f41b7836e)) (q (ReplayFast.packedGroup 6 0x275403789bf03ba2b1c1d283e7011e228c0f9851b0ec11d8e4728621101a00cc054804713aa01bc4df81dd078e0e941f38ac7011e07cc56287610a362fb4439476183a20fc43b2867d094a128c32187610ece1d8c12a84ef08ce084c0e486b7013e1a3c19b848d09fe1daa55ec3cd0792240a518c67907dd277e0fb89de9043056451846238cea2e6a0b7c3e7046e270c0238c1d02e205bc10889f1059607c400981b91579188661b86210c4623f41ca87ee8c47188441089bf078e0f9c562890506c2233c42c862310f920863108820983b011c1f38237098624740f5816f02e2004c0dc89f1157b2af4039486b83ba21a624b84ae90bf2d1c33a462187260e6461b87e9186e30e40548033137e0f9c1e3839306c22b1431088df11c2221442f86238966188a310c39310d62264481886908ba146c3108ac290d70e4c28e886b096621ec1b08c1d17362fae611867490d7226c4358beb17352b1601980a9158930e61c98c3710112af608e8ac713e62af261bcc3711992d4603e8c38930b057421b84528c4701f421b86730c462b0a049c2030596053c5988b51130a024a61cc4370c61308e03e8c22986f30d41cc87ca986b0f9440689bf808e02a401989be80cb01945cd4c33845a02941948278986304fc0a18852985f051c446c149111930b605a822d02da027a615c3cd07921fb2614c02f15e32bc41f84a81897e2a02613c3cd0792226a604c3a51811264e4c983ee984b0f2c611c4370c5d03c608381d100c5001e08589e9000e03c2610c43702ba04a260fc4bf044a07b260ec3930d8e215a60dc39307e130661c98b54982f117c1fb435788760d5a529c1ef14a607aa60ac6010cee2e6e22e8b9a97ff12fc5ff4c13803a04ba608cb350101303e081829e981b050c553493d87c224f2605c02f0726264c5aa4bc581f61a9a577c3d915dd2efe1288bc492ff0f3c4bf4b9387b22e4a5b3c39916cd1ace21b86b29633157c58c49218a3224825c5c0c9177d0e0e1ea83828ac315842bf4b3f804e2e2a079c02901e522960fc88a48b2b02ac2ca493587aa2cfa492c0bf124913162628934947b02a451e4b0d877e2c3211dc3e704752de601b8b78952b131454a48b9857222e2184c575061130261d884ea8c4318841f94c0793260fc2602c35104f9264e4c9837298070c9c11e4c018a32140a5ffc2cb165e04ba5fec227171d25c64b8850e977f2a4c2a381e1177e0ff25fdc53909d52fe601a8997084601ca4cdc03713352d8e0208b6297ef0f241cb838487db264c1f64945829a25125facac700e525ce02380af12e52fce0b689f097e300d449c4bef87ba0e2a5f6c3ef17d718845614b7b817e2dea5f4c03303fe02f40454be782620ebc0504be5842628520d8c03b03610fbe1e583ee97c700ec55549cd86d22732561c13b15852f8602089e897bf0f3428b83f095cb084c5724949898614c44a44bdd88420e2a498c53712612f6e1e0848306f52ade1e08ab697b312fc0f54bd7806a0de25eac65b0cc2197c49685fd0cf224fc030824707e10fbe22e83ee87070e541c14bd387b2025a571cae30cc12f4602380b113612ae60af8ab8979f05243ef4bcd8b12169a4cac57b13292f2e0e484f912152f26158857e978f0acc5b549578c9e255a5e2c2a9178715945804bc18abe15fa5dfc1ad04f9291e5238a2a977b19c435c450587b6141258bc55f162d2eee2da85e49583009c01d8ac100c12ee615b895c976f11c45534a8587aa2a1229fc53f176b16dc275463f8de2008a2cac167029627240468017074a0282080c071020227c20e7c1cf0479056e04d863f04ad049611b85948007056c09e809b0c1a180430e8081000604925d9c2550552095a5d8c403083d28661ec8a18975f18fc12a43f588ba0fd25d6c2bf03c92e8e020839717450a7614e81e497472e8c3524bab85720a0a552caa50ced1146029867d08a21a141d085008a0b141449f4ba9809a01c25d3c3ab03dd284e0ff8a1295ff2bfc02f45058c261a1428241e983d2007409a4ba5879e00ec1f88ba395f201825d0c3970d4a2be44fb4165826e00740f440e181c205940984b9f856e0a0a5cec20302a2022a228c3e50cfa19d4342864b08aa11440ac8417014e0e44109848b0a0d2e6e1e583f297330f2c1f84b0387522c0a5cbc31b0c992e560e1848f88ce123a5c9c15f16d126de1f38231136d2e461e6851707e52e3e16581ec95c30f341f84a85808a24b43318a85127d284e056822515c2023c00780131426028a570c225074a0eac5178ae094bf07fc1e284bf011e004c0f581ef0446297a048c3c5041e02425c6c33b04b12496019820312492e2e0a3808680cb019426b4b3d80560e641b849d9808e02a44dfc9d9137e2cf25c4c02f06e10e160208384970f07e40414b8588be0ff22a8c55108292e0e22f842e970303341fe497d92fa02025bfc5b709cd2df6154819696f70efc5014a9780ae2a5a55ac05515692de61e1837896ef01ac15f811e8c4f066431389a2911f05240a1888e96eb244c2144b7380820e5402f496392c6075a5b8c05307ca0e2a520c3e314812dbe1cc83ee96db0f3428d83f08e930f541c14747879e0fba3a2c7450e8e0dbc3a44b6b8ac615fa3a9c75307d61d425b4c03b15fe01825b3c02b141a2d8a5b2c99307dd2d8e1cc802b00bd2d860178082961f) (ReplayFast.packedGroup 6 0x1e541f2838d09161ec41e583f30f9a243444147cd89662d1c21f85008f2b04841c9887b007a00bc3ca87628f6300bc3cacc15170d1d8e01e88810ec32a945cd474388ba227a078c42f01e212c2090c121115917ae3578c0b16aa17ac33c87b1171117ae32d86610cc617f45fb89f715762d8a228c14313fd08ee1e48b04824300f40178763007a04843b0823b08a2146c48688d488a300f4090876104760f9402984510e8622bc46a83cd16da19f433a86850c9616fc24584930716105c20d85eb0a0e140410983a113ae056422c45eb8b7a118c1aa8bba88a3243411dc451157a08ec3e688751191114601784f108a21fd43ca85ff0c06198c2fd865f0bd62e223cac0830486093c457823706aa1e52228c7cd08a2232243ac3f10cee19745c4802f0c02020433c87b18bf61f4a3b0c03d024201fc06c876113fa23543d888808ec321d455e823b0ec2232243ac7cd10ea07cc4d2823709862b7a43ac4f1005e020c4c185ff0c06198c2fd865f0bd70dcc2b685ea8fa703ac5b14743879630a2090c8ad024204640578047007a00bc3a1851d03f22e1c30386010c8619dc1f883c70146084c56c82548e87048408c80af008e1d0c1f2838b0daa01d43b5c41d17e51d0e0908a8d047600f40908a8d157a0464057802f07e219dc300865d01022e2407587428c9b11c42584121915a00f40178763024208ec01e8b990cee18044d188808243243401e81210c9a1f4c3b5888511c2217628b83cd154a0fc23b5c76b10ba145c2688c0d111521761e4807913fe050c43a476b805e020c30086770ed62d523e9c7d311511f662ca80828fa70f2403f87d310ba07cc3ec485d9322215622e88748fb3307442a47d38fa621d4017807906c204f40408aa70bfe132c61247d3879201e44ff813d10e91936017888902861932090c03d005e04843b1c51d161e2e1a090c03d02421d8c44c89030f632a945b6476382422af401e823b0ec301e44ff8659828622020b7c143176e12c2090c121007a01fc261816f10b904861f3803d005e01fc11b89c30242226409e864d81021656300867707dd048609083c90b2a145432c833702ee0454081842b085a103422d8b65171116561e4807913fe04f444042d385a61652318c4b304730f5c611403d919a00f41b0880d04720e641c9864d01561d84007803305a61f4c3ec87b10b7e2434591807d079610dc24587db042618c23b0c9730fad18c628b84b30c6119363268393073202ac1b08761001e00cc16983cb100a14743b187c6900b0e643fa47618c9a0e4c1cc80ab06c216544b983cb0ec214743f480530ec70f94591838d0426122c3b147c18966140a3b1c7f70f6a12cc5a84761873225cc3fa464d87320e4c3264557921a1fa21f6c90d0fd508e601e880d0ec222b4468823906c214742ab82d307960fc41f686748aaf234428e823906c20f2c1f886750b2a0fb646984b31846216a169c00f002202ac0b3814b17cd08ee28d8908847302ac3b180ab0b2a1f0400c82390a2a08dc5ce8b370cb108e61e587c100a6013c00c8595015608e411d8237173a26ec169811b0aae107c215842d081a116c1f68b3c88a311443524761807a1d84406464d8156193411b8b230fd11d863b087ca8f8302ac4d24763801e26923b0c03312e519360558a8a8c430f94029838b083a02bc08c89bd17e601d22e0c2370a2116fe1f2838c8a9b0774607842c807b00f4466440f921a2312084c4b307a60e8a01ec7610c4220141e58109110e04242df87630fae0fbc33b867d0cea19e433f865d0d0a17ec31588e70966145c015837308e611d459e83610216103c3e089e900c6014c1f28005007a00fc22e838d168e122c21a85010a9a17042268b7d0c991d8e0848763121a221c1e584f107de22a4087c02b0cee19741b986790bf619d43318041070a2d8c030899f0386043c4aa47c182162d8c46e476382121f022dfc10911c9114602083c9005619dc33a86790cba198c2fd8b3d06e60e1453f8060821321fc3e588d10ec6014c0848b6d0ca6234a084c02b0cee19741b98473167a15b41b0890d11a612cc1e6867f0c5619d4325867d0d0a190c1f280530a3a0e2c1c6845d1846105c245885b08a2140c04985c10b7e084c10b88b713ae28f452d815903aa0424229864d080215323b1c7cb11a21d8c58988c68ec71f2c3b188c694b70cec4ef8821032d17ae2f588c8947b14740fb8b8c9147010445145eb879201041c2806103a62792072c0e50bd527962338a7d09191d8e0208762900b27944024a3180821d8c1f749e58ffe208c3b086210f3e28c44088b6d0cf217ec4f283e517c220224f2c62110461d843cf8a3110222db433c85fb01b227944088b6d0cfa1a1433c85fb079a12cc28e80a30426140c2458be1071a2022518c7610c421e7c28e80d907ce08dc59180a3101200e445149e5807227a24ecc07d184926fe2fd8a3091471a943b1c6790bf627a23b0c8cd0c4230d440687630ec22b4408e8115024a309c4f280a9008e0d8451e809f02720564562888310a212cc03e8a5a90e70ca4182835e8ecf0b9c0bc4761806602a4023806f022a1d844ec83c707ce2b143b3876b8a2e22c23b3c361116221541fa84b317d51d864ea80330152011c28e89bf078e0e9404789f103e61d823b1c80d186a18843b188990792222401980a9008e))) (q (q (ReplayFast.packedGroup 6 0x20dc41e8b55165220d21fccbc501410e7649984f9126909fe48782768477001c3e5418587ba0e320bec90f0961051e22d83fc800f001c0a3802f0106180c2fd8983081a17c4238862c828f001c0f9814707c202e411283ff003207ac1d5816d8a8e0fe20a3c129107200ec5514129814a21fa087c0830c0219dc2ff892d079e232451181850e8d00fe11389c4800f001c08787ee800f04a4017839d0106180c2fd810f02fa089400381d103b6077c4fb848f13ae2312003c10f005e0e74041817d047e001c467854d081d001e094810f047e00bc1ce80830c0617ec11d88ed0c3217fc2f8847308ea0d84259814700f20f5c317816d08661a0c31a810b1546001c031803f04fe075a11dc17d044a07f411d439d8252043c0be839d03a2076c0ef8225091e275c22c448f80f205644f98859027a10dc4da439d82fa043c0fd88ed03e6089411dc545091d04a60878128830308944eb4129814a2272087c10f005e04a43ec410f821e02943dc410f821e00bc0418595030200bc0878083047e155c11d80a510f506262a284b0825300bc4d186030c02197c33b837309a22e62087c17d044a07ec0be823f0302132c42e810f119604a445a410f87920104087823b0bd62dbc51584d103122d9a094c1f3098627e45fe81ed0032215c161891d027a05645538a2b09a217fc300892b0cee04a41ce83f0899707ec0f980a5047e21ec43b84cb0476220c51584c317fa04fc42844cb808200bc28b8bdf0d5e19dc53c8678891f0d4c13a418182fa0604200c595134506061bf8095014a08fc017807906c21d8c44183cd10be2f7c33b867d0cea19e4300865d0d0a17ec515837306e211d42398401140a00fc0c0816d0d05060628b83cd09661a4431d848f0f821404190821c82fb05f43e487a502fb05f43ca8181014a0f3c4c8845188ba1ee20c0c0a5005e07ec0f987b90f8606043e784c30ec62ff43e38aaf0f5d060628b8aa516b105f6017807906c21e541e7803b02fa2c944dc88b1132217fc30484cb125a1f34339417d8f2a114403f80a501a207ec0f983cf014a00bc2a287b704ee0d4c0e8887715822da40be81810e8d05f61e786770cea19e4300892d0bf628ac511817d15511e56228807f014a03443ca802f0106180433b80a507de20a23cac1f3106215141a982788ebf151413b4451814a084c3af84510f2a1ea43f387bb07aa0114558893e8f2b1efc052882b15ee2112228c75f00fe0294068802f0f2a23843d384510a2e089c3d64451879202943d1807908a11e563af821300fe0294068823f005e1e544d28557010608ec1138848934b1514109879503e620c441a822706a620f44d2827c8ebf1d7c3e4875f0f4b1efc41b475f8a8a01fc05280d1005e269c3af87a4937719342f848e18a8a1d7e3dc875f0aae089c3e7475f842607ec3e1822706a61f3c28b875f16b2238433b817f149d269e03f80a501a2084c3ca85450eca1d8c28b883c8f7f00ec0528aa310f91e5601783cf0f2a1b3404140a58f7e269c2a2846302d60d742f385e90b2202d45328331160e30b40528019076207c24d2c5171349269e11287be92c70ac44b149a583a22e82110c1fd044125f61ec862e92ab01341c7494b89262a52110c22104e525260a488ec920700ec57f483183f620c242fc07910be2f7a31ec5f90c1a18f2470c3cf16b22bec04d48d583fa09ca464c9b913d62aa2458c3cf15e1222e33c8bde8f7f03dc3df48858966145c26c48758966145c26b47bf8f7e1f2a402c11b14691fe61ab81368c2f185c1f847bf8daa1efc1cc88cc8fdb100c20a47eb88da15c425847bf8daa15141ae88390f7e1edc46647cd8882025a3dfc03b005e26e44c18603081a17ec02f846313dd1ede01d81f3005e1e54109827503a22e9403084d114191e5601d802f079e2c4450a84d115d511b625884af08da12220d9c159036508ee017823a8ed7164419a85ca8ec70f8c24a89488dab1514232c46517010fee1d683a707f51b4e029838a8d13150c5c246498a8612c2316c54308be03c22c3cb291161155e28b83cd15e115361e88b04896f16f42f2447788c6179a22ccaf7118910d61ca89f681cb039402f43ed8c5a1a2423b421793e6275a090c13d12fa048201ec03d119905b625b84350c5d048609e8abe807b22b40908393073200f428d851d02da0fb43fc416d82da00f428d851d042e242221fc5710911085e1f28047134d05b60908393007a147447f40af8da6170a01ec03d02420e4c1cc802f06c21d8c057816d042e2e1c30385ff0c021a1433b890d07960f94029838d09160e2c20b83f3087e084c3e087f6887f192c495807913ae05640b38459087e2d1c51f87b688b311641d084370a021eda10bc393015e20120b6c03d02420e4c3b180af07321fac2ab802f170e180433b86070d0a1a742ff81f900f20d8461587ed07e612cc5a3893709b2161c23a8473087e10cc32485010d06085c348848e815f011c057811900ea05b41f2838b0ed61b521e3c94b170d05b60e88119015e011c01788c903f22e1c30386010c8619dc12a82130146027c1e3816d07e6116c0f1854c8ec700f40908399005e01fc3b18b870c0e180434286770f9a03643ca805307ca0e34591890d0916084c3e08b9b0f7d1f061e687c08f9b00f40178763170e180433b86070d0a17fc03c8361008e) (ReplayFast.packedGroup 6 0x19e42fd810b00c607441ff44a9872608ba247c40d16f107a650981e886430c8430144018cee19e4300865d0bf628ac3e98b3c83d302c40f4840110fa1f241fa880a880302c41c984010f3e28c43ff4401816221fc1fa87ca87a701041c986770cea19e432e86630bf60dcc5fb806108e212a20f4c401119a02c43e58397008207a43ff810b0052017c2fd888b091d07a61fe839700820f4c1b184f303e6155c440851710be07ec357843110ee04e409f822503d221422abcab715062932279c02712d62bc42ab81d10a2a13cc44045958a7a13ce24184b0891f17dc3318bf70916208c29e8483094d11ce1bb837d075628ba050c0a704c2028222cc5b50bd1100605887c5117a21e440383fd872e2bda1fac39515ed0fb624581d1095d0ec60fe8b8e84530ac40eb4193806a25ca058c1930162011c5f8419397a2064c11488c284fb080460f4277886e057409e807907ae0484040800b0bfe18043258c250cee11542798b9a84772b1c0374229942603dc058804717e2064c40e80b1008e2fc449e819311ee011c05881e100ea01c4008823b0a8a011c058811d022a1a9c1d7827d158e08a404f827704f605dc18282f5026908ee11d8517096615140c980b1008e2fc414181e1096211c435a814311190a0e0fd88b2847702c40238bf1032629d447c419384760ec40c98bd11426204211dc23b03c2275211dc93d032602c41418b23047601da1d8c0f7127a284c0c9880b07620fb4058804712710fb60c980250ffe145c1fa86770cba11641b943b194ea064c4074371844a2682194c3a108a90c8632f8374854b055c098428390160e4c404427d808e02c4116809f065209ea10ec13f10c9076611288d4838b0b04145854f0aea28da0dec95d061d064e07b8225032608bc058804701460ec404f81e100ea045408e893b17a2016411f809514ea07140f88283111e0cc4197829f02ee06f4096878b0f1a1e243be82a50642087431c81d8832724f40c9426b8ea61d5a0c9c2250162064c023893b01460ec40e2c1fd03d5064e0588a0f032506fe59a8082832729d405880f7008e2f4411280a3013e0ec42a281bf02b2078403a8107127600bc1b6827704f607cc19c81f109620cc423887eb0bc2116c04386070c0a1a743148193113a0e4c44c8875113506fe4a48c2f072623aa0b7c04d17dd043606583fc81cf039c0e2810d03c214f40b7887e83670f24593410d81ee039e07381c50a7a06cc0df859508e22a9c09c8143179e04fc3de820b021a1ed20dfc1c50a7a08bc017823f00762a8c1f681f304d606fc0a4847106e619842fe8b5303a222dc247887e837f16540e241b3838a039c29e859508e22a9c0a1846510590436247835105962ee418640e783661fbc0df802f01ce020c301865f06e6260c1178361047e04320dfc84b036700bc07380830c06197c1b984710c0219dc4c1840d038a14f4117823f036610cc3a3845b07da1fa421484b1094e106c20e81db121e124c4a782230bd2179c25f820103da16cc4ac41b381ce071429e87ab0366116c1e58990836700bc04186030cbe0dcc23885fb13061034078410d8ada020c30185fb021a17fa073c839045e08fc07381b311da052413587ee8367039c0e288390a7a08fc11787ef04d604fc436813903e600bc25f8b3117fa13a4483847107b606fc1b940e7907208bc11f81b301ce1f2c01d826b15462232073c1c50f960d74073426b805e0d8431d41b3838a20e40f9807f04d603440d981f304d614f41e7822f005e0d8411f847306e60dc42388635150204e45988c3084d707cc1a880e7036714f413584bf027204fc20087b481cf07cc29e802f06c201e401d827d027206cc1b880eb01ce2aa45af85f9042600340da8bd884d709ac553440196622ed2135c47104d509f61e78ac1145607442ff8275125a2f920e2c1c503c210042a389bb0a8e078406581f304fa01d419c83fd08b6041c117860b0286189a305cb8b113d100611789050c1608bc200889e83d30b2c0f4460b81ee0712234c2cb026d071611787f5038a18b4117803b1546227a0e2c6d503890fb601780831306180c32f83730ada17ec2ff8361021b01e4464803b021a2d4a0e2c62d045e1fd4482822f005e0d8411f863b045e07141a8814911dd071609c83cf005e0d8403c803b03660dcc1b8856d01d6039c554860b0bf2003423481c507d918ee55386c50c6b020430185fb0bfe15b403c803b15822aa4086c10d01c906fe32e863c821b04340df41b38076196c330865f125a17f433c81b28c5b08bc42646199402294a2f5c3dd07ed165629e83bd150109ae1058b7e84c709ac13181ea886700bc04186010cee17fc331892d08661d1a0dfc1bf08d219ba2a6c1b903e1132e2388648891f033460244758b5a156a239c65b0cc224b42fe847283672aa41e78747012e041c22d81b288e72d4c5728a1488671d242228adc84570a7c115827b0656144a1ffc5450c9a0dca11dc229045a2b1a117c3ff0be211c4219823a845708ac11743ff847607840f983ff016208943af445988e210ce0f08188868f088c1a3827287ff08ec1ff80cb09920db42a381e10fd61d942698768845f08bc14f43ff825208ec1ff8143086623321ffc8370286268c553860109a219dc57083fe886700bc0408aa70c02134433b8b58881f14c4113827687ff)) (q (ReplayFast.packedGroup 6 0x2c443b78ba50cea0704157892d0b56025c3198553863e03d42fa44d586ca0dac1da84890a720ae21a9c36906ca1052181c59f13990ae61b283a709d61222138c7cf056225a20cfcbbd0681019e15c895d00cd04be26a881c823f30c43fe813b1005019e45c806680d30f3c1cc890280cf1ddc5d5830105fe019c15c811f025e2034019808a80cf0ae40d5811f00ce01a45bb8bab0962177c21484ad06922fd424c82890aa6244a097c77f17560bfc18082f306060b5415c812f0356067c5bb811f10ee12c4138835289ab050c4494353867212c42ea85690a2a01fc0a18893110e0d4c4c3852f0166181c450882d0c861a0a1a9c0d90c4603520cfc12f03561dfc5bb807f096209c40cb412f97560bfc179830305aa04bc3a741978ea622b2097cbab05e60bfc3bf812f032e07e415c819f06a61b4a0cfc87706a222b20cbc8f906fa0ddc0098ba6825f1dfc5d5830105e60c0c16a87450ed204bc0cf865909aa1dd43b6875d0abe162438086cf0d921aec327819716d519663bf8658825f0bfc18082f305aa1d2c26a8755026604bc1db8b2e8eab21bc09e8355113d1d2e3ba875d0e96157c2c4812316ae1c023a7c7550eb61d643a785670d9e1aec2be478180b2047a3bbc35517551dbe1e787ac8ea71d4c406474f8eb61d3c3ac855f17991da63b7877706de1da23bfcbab06060bfc273c53909cd1dee1cc8c2886371bdc37182470dbd048e18d81228e030b845e640238e02008a27dc4fb165515a63c287810f0e1dfc3c1877b0ad21f4c35b8bc891070ac42d5466b803a07c21cdc66b07352206449845d11ed21d62a185ea843b21d410e8875102d21ee0e0896290ef265c08f4875829205043fe48738452157c4b0857c8e8f072c04e8746853b0afc5bb806b0539219608c804d168101d64f8807490bf0eec350485d87c21a8242cc04510af2acc4d14851877e1a823e6c3d90f992126015897913711eee02283d50f75211601980a9011d20f60af8788906f0f3c32d865f125a198c33c8add169e1d2241ac22713b914a62948b0a88eb14e423a45658aca2b5456786b889d312fc0f6447588ea2a1c2d9848109cd11d627484eb090211ec23a483189e22452415c299052607920d9cadd15f606ca414c02714a224d2363c0a90d8d09de22e802f04ed208602287ee8fa7193c3e9468d8d1a24a450c4811803a04da03ac07500e2012c56347a987561ea2360c43b0872281a2d5c1c10482075a2d4c2b712d915260e586c0868316a42a485aa851b0d141468340901306bc1af47ff809a00d45258071084612844aa47ef87de2bec55540df81be2aaa30dc03505570134039415d82ba186a116c2df0459060e1558182868f07f41a3419b833621ca3f3c20517fd1f661ed89208b1f02ec2c74673877e19ca3e9c31d0c79149e1e285268efb130c3be47cf85622f0204cc3d5013104ae03e812a8f9b057c08589028f8b171428747c1818e2fc23dfc11714911eee289850f0426122c4bb47b9842628a23dbc0c50d11186e561845d0276042c30d47af8a2e1f021ebc4b307ae3002219c39308651eb61f88af915511ea6260861e84ff0d742a28a68809f26c402782310a6230cc13f410f804e043a3d3c653001e2f6a30cc937131625ea0dac1b50c311e962598b428f470e5454244cb83a2132a3cfc41708591e561ef86a08f1b0f74350478b9532052c52f478987b62b5a308c9e10c211df60fe8bfc819303242a189e68ebf2294457475383f22342369c6d311f10cb619681ee8e8f0ccc11e46c18666303a335c66b0d810c860178321010d1b4e0fc88a686eb00bc52c83748d8b2ebc49f46b58406266a34ac1430d2a268a348c14b1539039601480e48d07086c12b467f809a0e34250807082b714640ad4527841e16dc2934673818a24c2330c51b079a0fca25dc0bb12a1060e0c18b1a88df12ec237464d846e289231ec58d058918ee01d8bd28c732bd45fb45bf80a616fa31ac3cf142902460a880908c5b0e645b68afb147118ae22d840d1465189e206862582322922311c0b10079163e1e1814b140513ce24184aa88ab19dc33a8601125a25fa20cc5cb0bc10ffe48b84ae87a700ac1e942c18782120c2724239872e228a117c20703dd0656497839e824319dc599867481bf24b431140dd8732039a005c43702ba11741e5802704ee048409e800b01be037451585ff0c0a1804495864b184618a433b8c21130a11542c7819507de0c4c2e183970dae189420c422d8ad62f320cbc28d0589018e09e8062800b00140048b4683230e641174063925608e40058abe800f001c0f488cd00c6207a003c00709e62332003c007119a0ffc085805307ca145c1e684b3071a122c22e8b91032219f433f813b0d0a18ac3e085010426275c0ac819706720f9436981030b7a13c43fe8171121e08b20c8c517172219f433f862b0d0a064441087c0851715e42ad422d8a8a014c1f2838d09261264369841d08360a2c212822c85170a7c25885e3058212142da828a845b253c53285e7045a182e19b89d6800f233400384f381621e84031c5170ec1001e46681e900c623d40588399000e207a031c063103a0ffe085805307ca145c1e684b31346050c30386050c021a14314867707e6116c1c6848b0f82140410985bd13ae05640c783391415018e01583990a2e0f341f886770cba) (ReplayFast.packedGroup 6 0x133c37b411f823e1b6a131c31d039b1634057c0af15a906b60ed83ad076a073428982c500b61bec37e86e30dee1bd448886d70d261aec5e586f30bc6178437c855f0afe2b5415986e50db215e40d684d50606233a0e6c1db04c60cac0e686fa84c7076c37d82630bae006c0108015003e1b8c37b863f0df20be42af86f7076a0eb42788511094215f437586f30d7e0fac26786ad0a3d0be62af836b06ca172c2a782c50dea13e42be86b70d7e1a3c3568bcb0de6122426486eb07d6147a162c36b06ce1c9a131c6fb03b6073637486e30dee092418a83b5075a1be42af82ad058a14440e684a10afe1aac13142c5855a157c19886e705ba2c0215cc2b30afd0a8e2b5855f0e490a3e1d38015011a24a40d2428589fe2caa0edc4a503b60aec2ef85d50dfa128c01080150036007c37a86f90de618fc27786b70d1e226422386e308861b742a486ee83b7016c1d380150a8614e429681db011e1b841da836500421b4c01e8aa084f7162418982dd0589097637c86e7055a15fc18982dd120d040e1b483670205076e37486fb0a72016c37c8741094a128c1da801500360ab43b3857f0d7e1a2c37a86f30dca119c15b847906de15ec45c828500de0be40f281cb0a99016e02d823f06d60d9437d825d0dee076c37c855f0afa1afc36186ad0be6098c13d84c909a61224370857904ce096c37286e90dc60a8c17388d484f7016c11f86fb04ba076c37c855f0afa1afc356826309421bd437b83b506d6148427884f709f21b8c12d83350b96153c15c42638dee0dac1b386f3094e133c24e84f10a4109761da802104c505b61b58367051e07040e182bd0dc61bd437e891509e22c8202dc6fb0dbe08fc1b583670a8a1bdc37c87cf0d6e1afc4c486ad00b605b42f186fd12221b8c12e86e109a61484278891509ed05b62a2836b06ce175c1ff827a80b71bec2a286f90abe17840b686d900b61baa15ec36b06ce07040e186e3122e1bd202dc6f90dbe08fc02d894903821b8a0b6c6fb0a8a17842f4835d0042007c00a801b0c7e1b7c37b86f9074e0eb40b682bd0dd625241f586e303821f3c35f86ad047e157c4b2836506ce148c267884b113a23dc47e815f15d91d061b583650aba159c2af84890e811c6617382dd0e31195e154831305ba195a4b5c31305ba0cf24b4c45f07f50fe603c83f886070cac18148bd80562dca25ec4bd1179075e15481d68a7f082c29f4963805e0dca091c2e1024514a61ef85288e8f09843a349618782295224dc3e30935255e0098a76838b0a4c0e24099804e02621fcc3c913fd001e0bd800682130d8c084426d876a008413642bd80360eb415e83f884db09b40f5494986d60d9c1ff436f8de61bac1b786ec9283058442941c983921b8a181c3b507660c94181493d8e6e128c38442fd8616008417e48078af21222369c6d3100d087610e86da882b15cc20a450986d60d9c28489149277028c0d080a6927316444e6493185221232497c51b15e10e76496866307391c9e0e6849c89ef1bd427b86fc85fb0bf40f7471b8e360b7c393492b85b20b5c3854929874e005404783050119249e37282d70dcd058e0e981d50056222c1b98045079e14745898639162219d44cf8219125a1a5c0b18a22902f146c60d481182322d023f3c04d07151eb625f82cb040a20440f74683829a059c3f3440b902e05143d643af801e004420d840b075e0e2a335c66b02690f1e28c81f90d06086c00083c692430ab42b0896711a9242e1938265111b06ac4e54817911a200a400c5970b751eb63d68143102d1eb6446880084bf097c3d6465784a20cf21a2c4d3049e0d1432b8340920f255c35b490389c227d2470c2ad0b011d3e096832f0e9d0c1e18385a8834b06944e548d5862a0cf2467c2b505fe0d7a465c9cb05aa05e2464c2ad0686259c2b0405180a2029a462c6bb15a903d607a8b968a1f12e4292850e917b14e42d684e4916b081427548b3805e2e1a0dfc3cf037d040e081841e915f2e1c4c68b44801324b4259862f0012250a452c53b07ba2c2a09fc13f10b5228e24585be89cf16dc27342bf857e10b244dc3b5074e083c44d84ea8b6716b42d989cc913716c42dc89cc846706e41198bd8812302ac0484209829e08244cd42298382091c1144899839213fc48541d7838209140eb469f862a2c5a1bbc3bb06ed1a660f081ff081d18260fc89370d321a7c4968609128600045c3488b80760f3c015839917a910f6203843c90ef12fc1e283b88247162409147ad8576072c0f2478d94ba28623c3c1eb03da06ec16681168edf00bc3b74785805628345a94783852608f224dc05709360e323bfc20717b11dde5b689e517ed033e06786888eeb0ef43c6476f950a2d223b6c3c5040e21123b4c0bf077e25023aec3bb0f29013e1f3804e843f0abc10f475b80f625f20bfc17f16351d660c589db16391d56156818b162a2daa082c2ff175503fe08280fe8e9f0bf4574474b83c22ea23a2c395070918ee0658930891f24bc31d40f3891e03ca380c0c112991b3e056894c8d9b1b344dc46c99372249c49b468384360f6c362466d930e27ac21a465980520e645d24005879a1a64336892d04361f644a1809b089a00122fac9d703422c8a2d5c33f0ad3195435d85808983194c0078a41075613041bc837b0806281a04bc399005600ec1e784d107e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1424256408f8e76074449e80030bbe17642e9872d0e7a1cfc156855f0b0a0c642bf86b70d8626242f985c3050a13c438b87470e0a113c398842508421bfc397818301da0b545cf871c811b176439e85df0e5a092c38884dd020a1d9c38e405b867a0bac17387110e3a13740824003811a000c1b583690bb2173c08f805b09161be4156808f0aea1bdc37e84f7063216cc2ad85830b861b5c35d85610439023e04680030b9e1bf437c805b0916047c04680030b9e176418c808f033e04d42c686f70dca13dc057408f8df2023c37280ef118a1b5a077c11f06321be4156805b0916023400185cf0bb21bdc27b86e70b862b545e1854b0d6e0b8c34786e1091a079c0e4408f823e0c6437c86e5055a0b5c5e1405b8df2016c001808d0bb21bda02dc6f5011e016c08f808d0006173c37e86e50dbe0c6456a8bbf0d7e0b8c49386370dc2079c11486e280b7023c02d811f011a000c2e785d9076a0dac1b483ad058a144c2da80ef0dca1b84171817881df047c0f3825b124e235a02dc11f011a000c2e785d900b604040cf82c5026a1bf437284f106260732047c08d0006173c08f857506d60da42ad8597035a160c1b3808f0d6e262437e84fb0b8620c4371408f91c2047a046c0ef034a008400f8015003618fc02d800307f6023437285751272179a046c05b0dd21bdc07a8003002a0e9c047808d061604d416b816d11d903be0cd80ee843b0414379419b8042007c00a801b0c7e016c11f800301ea1b942ba8939141503d602d86e90df20ab40018ad50d8617cc48c86870dba1b9c3a786db03160b9414640ef80b61ba40d283fb01de000c0cd830b01ea235c47686f702db14742d988ee81eb03bc0cd81a502da05ec07a813500060c2c37385970e9e240c36e86f3062e232437c41358dce1bdc0f382490dc503d600182d7026a16cc00180ef03360c2c2dd859101e9066e0d2800306d60da40cf85b50b6608742ba8801033508760d2816d02f603bc0cf836900b6000c1b585b511ae24ac2d985e7127215c410e823b0e2608b418b88c884770b8c177872309a21c82116c70d0e9e1c0a10ec72505c61c520edc06d15aa15fc2b1871e835b0c64189872a834b000c2e680f4833f1b8412786f68337235c37082d90dcd05b6077800302ae0ed417e4135800615d437240f581ea1bc208fc05b0dd103be00186db026a1b9408f857301de1bb208fc021003e005400d863f023e000a09ac021003e005400d863f000615d408fc93901e901b62b9835280b7000c01080150036007c2e885dd00d9000e00186df023e016c37d816d0dc604d4374824b0dc2079c37c855f033d04d602d8021002a006c00f813482db008400a801b003e091437481358baa177c036c6fd00da18fa08fc6fb00061b7c37c82b102da160207ac6fd00db111c36e844302061bba02dc00306d60da40d6806d00b61b7c37d86f70dd20aa42f186f90b021afc36186ad0be6195c3738959066215e4278811f0a41016e1d383b5035a03d417f84eb05e6007c1d98301026a24a4036805b06aa1bec10e86db1112205409e886281eb06b40cd82b500da0a1c07a855d0dc621ec37c419b835a0ad402d832706be01b400186df0df6118c2f086f9057a21ca07ac0030dbd01b600186df0df606b40018101056a016c1da83a7002a006c37b831b049a0c9c37082ff145a139417c86f303ce23bc2b386e705c2162436d819b034a1b7403686d9055e1fd42d181d301ea1b420d6c1ad0df60a8c00181010dbe1bdc37c86e51792093435c86e10ce2076c17a822d0dcd076e00186df0df206b437d86e503b61bdc12686e1063604040f386e70b12159428c851d04c623b437e85d707f5076e0d680030dbe1bdc12686e106361b9437d82df03ce1b9a0d6c0030dbe1bec37c86e515aa05b635b898902da21ca08fc2f90df5040636f86f704a21ba2001c00309921bec0d683a7002a047c12f874102020c54047410183b61bec02d81010006132411d411f8202000c26486fb03b6016c08f823b8422087208fc00309921bec0d6805b074e005400d808f03ce1d04037819f064e0a3a080c23b035a097c4948355064e0ecc00a801b003e04042348153023d08ee11d86fb000613243a0819e847706b40ed86fb0006079c10ec6f709a61b82082c36b06ca201a001c1db076a0e9c00184e5043a041415b8a2c820b06b41d381db076a000c27581e70df60a8c082819e843b076c1da83a7116a000a0f2c36b06d20a2a001c1e505aa0c0c0ed86fb020a06b4109805b076a0e9c1b28021002a0d9c10e808f0dee1ba4370824f03de0b2c46f88db102a238c43182c3007a0f2441f86f900060ab41a2421d83ca0b5408286fb035a079c37486e70b1209ec32886d10e8216920f2c1e511de041437d81ad00b60e9c00a82b7043a079c04782ef0e1e0b9c385421d8e321c6a0f2c01b035a072c02d81e503b6041400a85e3066a08ea0cfc25d0dd104160d6805b04be1bec0ed83b5074e005400d819f09d61be403781050dca087416a82f50aca1624373421d864e005400d806f051e0ecc00f81a503ce04d410e419f8576097c193801b033e24a4408835e833f067c10882d505fe0bd437286e70b12159437c419f876a008437081ef05de0bcc372819f0df10bbe3af880e833f0bbc0cf8ad4862b1ba40f3825c8607076c4b442f98de6) (ReplayFast.packedGroup 6 0x227a081c3cf0205048e25f839307920d8c60c8c070cee11c400681b509d9047e10d8b10820b086c5a6410392f62bec40b40ad846e255c3bf404f815a013a080c3c9072e301c30b8c190c722e8c233856d0cf2070c2fd866f055e22f207acc070c2e15b44f240ef83a61dda076c42f015e10b2074c50d0ed502be2bb86b0813b080c4a6408f85a2187a046cafb107902260a1845d182101ce4e080d480db0b2c0a68c1303e101ae259800509ad000e0018365117d019e176875880b7058c5d14023843600560178a888007000c2a183ad00060e9c60b400380060d9c00a402193e212c200fc06b1759006e14a82b713d900564668393118d000e02d873300ce1cb403980890e760ab4036808d0b9a1cf400185690042005400d801f12d60a3448c872905aa0bb4382859d13c6008a001c73d0e5a1cec1568003076a008400a801b003e05ec0c5818700461c1419b80fb0b021b0c2f9896b0e52167409689e302e60bec04e81ea80db1cb4399873b055a008400a801b003e1794036818b030e063401187050dfe0c243a7871d03b61ca44b3868680db1cfc18c873b055a0d0c32a86bb16d601b4397408980b6019c03980890e5a1ccc39d82ad0b9a1cf4046808f0b021adc361864f0be603a4057870516360b5417389950e3902be02d80670e5a01cc044873b0b9a1cf404682ad0b021adc32780fb0006067405740e9800605ec0c3870501f602be5bb870904960914388871703ce09ec394408f86d20d9c5ba408d885e1cb42e6873d06d60da404682e705ba1c74394857b12b10236399873b0e5a173439e855f0dfe0ae436185f30d7e18dc0c682ad00060dac1b48b190d3e0cfc38287170626142c394874712b2079c2bb80ae81131cb4399873f06321cec2f282ad011a022437f818d0b550226399873f011e1cbc2118088811f0ab418c8021002a006c00f8b6b0eaa1adc36180230be62c740c387050e9e1f4c394408d8e7e0da41b3808d00da023c184871d05ae1ca43a787051226113c398408f85aa008400a801b003e008c17282e905b61c7438887290aea137c400408d80da10ba039c06700b6179c039806700b617a2039c0670e5a016c39987390e760ab401080150036007c49c85710aea1cd438e8ad50d721b0c32285f30ade1c44039872903ce1c5c124892112320b94382874f004501ce16b817880cf019c2e880670bb6019c39f805b0e660eb41d383f7011a000c1b5801506d2006c04780ed0b6616d401e890b01d201cc1ad80d681db0aec1b583690b6a03a6193800306be06842238704811f019c1d6808d076a0dac1b283690e2e144c2d985b5011e0b1421f84a6811f1cec39c800306ce1c244f681c105620a5414c835f111a08a40d086ff0c66154c382408d811a000a033c00300ce023613280ee80cf023c39e808d0e76157c195800300ce223437f82b90d6e193c07680e906bd03b600183b30042005400d801f0342069c38280230262048c48f872881d30da41b38297083d019e39e808d0e76157c2ea873906560b541aa80670dfe0ae407486b90e2219c4269834080cf023c046873b065603f403388cb0e39023e39e808d0e76175439c83ad00b60e9c1fb832b00060dac1b3808f0e6e245c38b842d035603b43848247038209c402c80ef01b2035c4e5889b007903be1368002811f023402d85d5075a0e9c1fb832b011e03b421640e98042005400d801f119e0c1438e80e9004503b6001826f076a0e9c03581ab1396035c06c803d041e13aa047c48b011a1754257408d80b61ccc39f80890e7e1ccc22381030e090226221873080b7016c044873b011a1cfc04782ad05660a9c39686ff0e3a019c07e80fb0e62113c382408f8e761ce439f8003011e1cb413781af0bba0aec39e855f0b0a15fc35b86b9131219c44888717064e0d7c16a85a6811f1cec39c873f0672178c2c086b70d861a3c32785f3011e0b5407685a90e3903b607687290b2e0b5439f83b5075a0b8c38881e71206144c38b8735058a226439b40ed85ae0b6438e83070e21023e18c833d0492093c38b871103ce18f4394408d81121cec2e785d70e7a1cb42af82ad0afe1b0c2f9808f011a000c01080150036007c0d481a300461c14176817e811f000c11f826904c21c4438b82eb11a902360468089053a000a046c73b00b61ce404485d70e5a0ab42e7873d0abe023c397857f0d7e1ab4046873b0b9e1cf42af85d70e5a0ab42bf86b90ce20dac1b4857712b21ca416e8bcc811f1bfc396873d0e761ce45e386bf0d5a03b438e8bb9011b1cd4267873906d60d9c2538917058a1c5c27882490a41022639d805b0962016c39c8709011a1cb42ee85d70e7a1cfc2af87cf0b0a1adc35c89890ce2244438b845f064e000c132873d00b602242d284c9011e15dc491872e811f0d9423640898e7a000c0d7805b076a0e9c01080150036007c16a888d101201cc15a80d701b21c7401e82f109d60224011408d8e120ac402d873904a2023439e85cf0e7e0c642c086c30be60cf42d9808f020a1c72047c2d50ae20b5c17187290e221384400408d86721ce42d087cf0bc61b0c2f986570e5216740f2871d05ce0a0202dc08f0e121cec15885df0bb2174c396873d0e7e0c642af857f0d7e1b0c31b85f301de1cd4046805a81df1c2423884ad0a12075c38b40af8e761c2438888830e2e)) (q (ReplayFast.packedGroup 6 0x146c00683c9072e1abc49781f5027e065c34188b680eb146c03a806980d21f2a03ac08b1071019e1e480ab00ce064c03a4067907212cc0fc851b00f20f24022897b0436186430686130a0a115430082c70212190c5a28085110a162c12b8bb30ace019a070c02d115d017e02f88be80fb11c4010406994e6234202fc05f00b601f446888390972149455b83c109060b041f3806880fb22b403a83c900fa02ae43f8091805a117445740758f960f241cb8027009d01a60bc837b022e004c0d1405f80be22fc456800d008a0f241bf8a730ea6234428e80df10fe0464262803514e6118c51a8a490806107c2098117052e0a6c2e286bd13a607442da8801143a1b1202fc7cb008a13c41e4839700b6009c034813914562b0441486af155a17fc30181c3125a198c2fd893f165a017c18f824701f2087a034c05b004e0e5c03483e9001a025406983c90122239446c896103e601d2048c397008a022c46888bf12c207cc50d89b9048e29c2045c027072e0f245d086a515e219d41208b4a80eb26e4087898f0c0206c443f40698f960e5c1e4802900b6013c456405b801a2032027c1f902d901260da884c801b0124006839306fe01fc0278397004a1f8a024c07f009e012425d81390b1e064c42d81631071012600683970f9500964088119009229245d88a34801b0094006807f10720b4c027402580fe013c006814b004a016c5f487ca80b700940068029008a0f240a580c103fe2c2404583a907560044009813103d605641098b69162207440554025915a016c0128b130cea198c3a4892d15ba03e428e8639008a2c4410c82150cf217ec08f836300522d4c225875b03aa024202dc8ad00b6011408f88d280b7003402d858f0f95016e1e480250a3a0fc433a892d15ba056400681c1006602ec09a89c8804b0094006814b00ea016c54f88e480b7016c022806880eb22b403a8103117d01d601288d280d3047c484405b801a052c54f4025801a052c012803715362342012c07500b213c4006814b00b62a6c012852500d222fa03ac00d00ea163c01b814b15361fd203ac127074a0ea41d583c50fea02ec019800d029603841e4807507e219d44968add02b204c409ac017102101d628a87bb0b9201d2093c00d02961a443f180310fea1494034ca9b034a004c238877f06e6084c4c0400d80fe013c42d8069001a036c25d8139026a01f60c98838801b01a451d885b024e1f2c45680290082036c03e83630019049e4688ae700d10036589851d0cee19d431c800d08d6071c1b185ed0d2e18c4246406980d222fa056c1510d69024625a893080d301fc027885b01220d8c03480ad09662f7c4ec8674815b02b4091c83902d6234a034c069012202b4075c0f70f9502b626483e9007a20e402288ad0a3a306433a892d142d02ae28a8afc8123216c048812700d206aa048c85b024e0fa4048803d00d22132048c12700d2036c03e8041005620e40558091078a02b4103819d024501a606d802b026a20dc0b08b3d01d601a2093c12701ee1ed406d87f5153204e409a8a130f5504d60228134824f049c3eb80bb006629dc472412787d2049c01e876d0f95049e41c8103008a05040b08a17024e06cc30783c508b6199c3fa874902321e7a0a0c7b5006602ec53b886e824f01140b08a17086e183430e81270d962a72093c7f50fee036c293812702821f7a0e0c4f10992016e02d88be8363116c0d841af835e18e20dac03d11f106be015839707922e8c0e180f4835b02c43fb4165817a280a037c1fd05960592027c04f00de2032092c8330162229a054c83b0c462302037c1ad10fe01bc468812501522b2c456412591a202a40228033117e22b41c980bd03c22b240ff83ab081e234c28b8b11042607b40f58273064a00640dc8bf4815301140da406f835a21fc092803307d220e405480b1008e188c45688bf0a3a0f0c4e78b7913aa01bc25084a508461de43b283810ee1049601983e9109a02a405880470c46239447c83c3139e04945bc89d500de242425284270a3611743b9414f8412053c06b8950835b21fc0d781ac836b147406f41af808a1f2c1cb87ee835b21fc3e5883911a2284c456851d047106ae509883880b70fa401e83930f9622b441c88d10056147402d417f85f609d2027c17f009e06a6566880c809f05fc406887f041a0f140d48a6108e2013c0cf839310420e4c3d5802b1325013e106804e8353083443f83e9035206ac57387e310860e5c02087ee835707a436788fa835321fc5098393047e14f41f781a907a61eaa0d4c4c90cea0e4c46987cb073a00ac08041a5878a12fc4a341a3892211ba0bfc17f034503fe1f380fe834720340cfcae7117d06362db8bfa82ff21fc0bf818d101a0e4c09288211071063643f8393137e06320bfc87f033e05fa0d0c5390ec9067e1e4880d11a622b40ce83c50206205c41c867d108a275432181f3041e07445c688b682ff00c40bf887e831711c41e284bf040e298a0bfc18b033e06841c98be10bf219741b98471040e1454581864702fd06863fb851b0fad067e409851b10490676469819b8a3622b20c6c7cb021622f20c5cc190cf217ec1c98be10f95060e16681ee81ff12842e04003800603fa0bfc00310ed05e6001859282e7000c1dc416d8a3a2bc208fc51b023d058e02280db026b297450b412d94e6) (ReplayFast.packedGroup 6 0x231c41c887f173619d4496883d1652234a012c8650049053609d8a9081a717a419585e08177003447a40b5919a06ac40680b5007a02ec4668b29030502ee46680b5101a14741e581f90ef61f2a05ac073117d002605a800880fb07d44dc407391a2040c03983c300fa05b405d8037119a14740d68bd7139e0dfc02c836d02f2067203ec8cd00fa06aa05ac7d9089a1e2203ec073119a147403e814d01ae246c069814f02ea1d3405a882d0f560574413414d80fa01cc46680ad1236034e23881630a3a20e446988b7015f07dc035407d815e01ce46681b5036606d40b380d3119a147403980d5029a292a039c0d3036a059c46683cb16e2105c0d8880316722d1433a864b130a1ff433e86430ea60f9428e841d02d201cc0ac817108a60e8403e806482d32dc420e821304aa0744569861a829b035401a81b102d205320d1c1a30ffe06ba0dac8cd02ce07e44ce851d0cee2e6c43f41af884606bc4e7416781a6059c46641b3801a207a0cec799073606720d7c3a50715060e41c818311a5059e0b381aa81a7233406981af001a036440f87a1079606c45a2867d0cea1a14496880317c6058c3fd85bf1646122c10983d7104906c622e8802835f233406987cb0796009c45781ad88ba21fa069c8cd01a606ae00688c681a7233440684630a3a07e44c386070d3a190c0d5833906aa095c108821304d617d406941ab88c629a426d84b1094e20ac24a8a6481d317a407485e682cf04640b34169884e2c7c1d28bd6824f05a4164812682db0f0c0b641a397ae0e9401a867f06f9059e51a84630c4a00d408881dd009a1074055834d14d2068c30f8953074a059a0d1c5c70bcd000e00e8002833b1e74277858115aa1e6c150895d0f2d048e24a8b5d094e07442388122832f044c20e8a3483270d34534847714ca03a43054183878e074410d81f90c1211c4255848b0f5e1a8c35486010c2a25fa0bcc04d0842109c1c784a10555047e01986c6815f0f0c1f28b791236014c1c6849316e202bc211848502f210842f08599023e05ca0b6c9cf0ffe2f5a0b3c7e71356106c24c84930b6a17a41a4834f0131058e3298a41092a0f8c007841b094e1ea43e28a06808707e428c84b304360f6c30483c712861f644bd87891766140c0e18b9500860c8c148415380560e646034151882e122c1c7414d81aa1dca0a0c48f137104d621787ed133104ce20d8388824f053409940038022000a091c3990f0903fe26380fe801301ec004411f8b36156c20384050855000e2048003083d0446026895a8213054c17b87f881332ad456d829e80bf017c53585e2807f15cc4af4019820600fc293803f01320f1450483e309721254084850f0032247c1174099878a282421c843b0a4a0262084c3e3092a143c1c8859b087900fe01f88cc81bb052453640a980a626ca01fc1090f9602a4463880d004e044441c803f115a28943d38213117e18d41cc860d0c1e24b430085fb0cea26e45a9824d16b100fe05488c701ba00fc45f411181521934463407980260de202ac65300aa044201fc3c107c612e429f83c1097214ac01f8201106a2a0403c891e8223243c5ae410f83a20172084cb29020702a446341018162237207fc205030503d6168897481df044454940b582be2502055c9f117e902a600688cc813325d40d2408b82a22a6203cc48702e501a60158ae306e5016e25f8205171d006e0d6884e801b003400d880c809f14f410080688037006c02d83f5009e006c1c980e710fe08fc254805b00f22d840f9802f02021454034804f003612a4468407987260f242ff86030cc617ec32f8385086a2d8c5c4896303860abc233856d0cdd016e027801b0726016c073401b80360ff4027801b10b220e402dc0b10f95006e45f808b10fe013c0758027072e0f2400d80ab03e626e4458851500f2234200dc04f047e02640fd81f3008a0dfc43f8363116e006c42d805b099a2bba04cc3971372180404c408b917e013c43f80a903e6022c055c55711a1022e43f80a903f607cc0758839016a022c45b40a981d6009c1cb83c913722bc430085150cee048c03c8bdf11a1028e1058b3a80370d443be814d05960c44186896f0a8a006a04fc4171009022e1a8822503b209e40e88515174101e602085ff0c06198c2fd8385135e122c0e884f280eb0d745334069816a09f41b88225003209e4051809f06a230240b38a8e80b704fc357404f915a0034406805b00d2013c03c8432809f016c034807507d20f241c9802f009e02a405581f503e620e43e588d3011614b40d784b9046e03fc121824d0f2502ae3e58b610c0219dc30185fb0bfe198c1c989830be215b41e4802f009e03bc21a40a9807a20ea03ac0690792016c1c9802f009e0db41f4807503e607d403c80a901ea21fc4698839116e12e411b8b8f10b604f40558aa680f307d40f983c9072600bc027800d00f2090c499860d0cba258c238808b0ea503d603488d3151a20e2055c4710117139c45b407580b60e4c5b086010cee01d41c98983079218ac4c8407987260f2460c8675125a198c4998935042a03d203ac3ef10fd01a61e4805b102e01a420087ca80d30f2402d8393005e146c30b83f90c4e050c43f405b80b622b2033c1431821017e2d685e280b722fc02d805f11a6019c03a887f00d2146c0a186ae80eb01d40c9802d0f96))) (q (q (ReplayFast.packedGroup 6 0xde0d580370fea00dc02480110fc500de46880370022067a01bc011000e00dc4688049007a20741f48019047e025400e88fb00ab009c01d89430c1a180409f8080807b20741f4801911f6009c01d89430c1a180401e4037806e23440278bdb09062adc009894b01fe045a027c011117d00de1f4803700322434426403791a200dc024c539024d00de008881d0022009c01b803d82ba020201bc0110c0219dc47d8011000e1984421801108b60fa42df808b110100460088055006e0fa4027823f01a61fda008c011007a00dc0068055118e0e64024865903a200ac445837311a611c424a84ac807b004401b83e9047e00f402a80d3109d02861f48097847e034a024c23f07d2145402440558f9600dc1f48011047e00f402a408f81261ed201bc0370f95022e5b8841d093214e40c940558c5a20e201bc3e90032234c0088037079a146c0c58152806f0fa4008823f006e03641cc851b034100de1cc802b00220f3428d8b6d02a6185c01b8678809f1f2c008c011115900de2fd840d08e214e407840118022284c01b800d0ec6231a01bc839000e0e6401d8011006e1fbc43f4037806e030404588d0806f030401b839911a6145c0a9809703fe1d4201bc3cf079a213a008c007002200dc006839907d20064073819111fe02a41e580a0806f00443b181b28023004401b800700aa023c0d5804f0a7a0f940c0827d040208cc197809916e20a5c0ef84b1083603d40bb408f92120f3404780a1913e1d0c5b786770c02050c1cf408f801a284447f4055802200dc00388230a7a0154401800d103e0f94029802b073216fc24c849316e2264c20e841b08e206244a7811302fa02842e38b0680ab0034508881e8023001c1cc80e7006e001c1cc87fb104600ec00887ef100500de00381911019005e2df849f0241001e00388ac8003037c00081be801700343f440078f96001c0058017017601540068037078607fc41a870110fe03cc047886680ab00345098846802f1d8c005c0071426001c45f800b15ce2342005c8391476234c28b803b02c1001e003800d00aa002c48688f48017001c0b48055121a002c0b5887f08ba08c4013810b13461a5430181590bf6247401c8016801700340b5887f0016219a02ac00700aa00343b188f480ab05a400380ed001a0154423812310fd05a6003816900aa06ca088c03b10ae224a003c007117d004629e8110800f06ac008800707ca014c5b8817902fe165420e855704d21a9a0bcc1791422227c005886f0a8a16fc24c8b71044a060410b817103be0d645328275084a07f40e2417f83be16520bcca6f1045001e46983e9000e284443f41378c0e1a1445187ae802304dc0088838821f145c04440118022034628b88d2802300ec068810f0022058606f887e80230044346885a821f1fec01d88250a2e037c401835109661514008827f08ee1ff42d78b0702c21c1c57740d18992203401380d10a2e05fc42789b9007617fc301892d0bf62f8c08788a081a3203401380d11082213c0fd84b3137226a430085a10cee09fc5cd882c81a3203401383e9007605e4068854502fe06fc3ab845b030612cc06f88a08307151401389a915e6168423885e904ce06220bfc1fb116d05e601d8027099205e4478810f03f629ea0bcc35d004e1324259827f0a8a11dc2d085550b221dac4d481170b7607cc242847282eb215c44f413794de2342093c483156e0f0425e84a70926045a089c53900bd042600c80d280eb0fa428a81208023151413f801100e9005e02e81d10a620f9c11880a7001e1ea42888491002e1a6c0c481170d820a9411883e7014e005c007837906fa1ea41d4848508fa26dc09b8131021212840bf40118b5e0042087c27f0a8a0d7423b859112a616ec5248485020e043c0c44011824e25141d4801081db118c29a835d08ee17242e2817508fa03b4089811b121e21a20bac53506ba11dc2e285c902fa129c08984910f7d0046008861e80ab0f8c2988495098225c402a408b81161e2a0a5c14b148505a60068763103104461ae827f08ee1dac198820109d1040e10284bf0319007610284bf00b60b2c0f7801d037206ec11e8c0305260ccc3d687f9075216e40de84ec81a714b409040358206009401a80d30222058e25184a513560e944e74025804a22b208cc1f503f223ba012c025119a04640b1800d0c4223d20b1c0d3023214e401e411981a6046440e884302c614e447d88f902cf010c50f4163919a04640068b2911e9046640680d30a72058c46680d30a2a20e43a98b610c0e1a14321802f079e06fc22d81190c4a28d42018415148a059c12a825703a20ce425685e5091616f428388d2810707e4021808282cf086c46940438c0e010c2ff41638a5a034e0908a7301a505760a488e8826b190412940d3824200642318119149204d42a7857301a610620a7ca4b009a068a091c03b10ad048602488ac816b003446e40438c861a144968042811b050c090407388ba0232024c073016a23e405a80730092241400688ff029e1fd431681231211053e00688ff029e1d0c44f808d165224220a7c00d029e23fa046c08d0cc1053e08c8463146a065c312841b082a034c5228020816b01cc05a88be81e3118c07840b5807a233405a800d0a3a231c3e58839073200ec3168b110f72234a05ac03d119a02d428e800d004a) (ReplayFast.packedGroup 6 0x6c041800080130f6c004404981ba1832023c48306ed000600087f080870004482403d800223ca01cc00111ed00de0008890806700043f94025800221b2010c00111f9006e00087d4802f0004455401380021f22008c00110f9003600088cc800f00044054005903600060388011002e000428d8760800300040038005004a004400d827701622182000c005000e0034000853916e210742df8499002612c401081e3046a085a009c001097e0014003800d16e2107420d85bf0932124c1f28047090225d41ab85ad05a205cc2cf84e30b8e07bc00980aa801b00340028101000d009600283e9000e02c4027401b800a001c0588084800f001c41c4011901a004400283e900022b3401a8539003500460028001101a1db40068847000f01c4003819b0021006e00083c5000a00cc0268207153606940818475090211ec20d8a97071e12845fa8155059e038c27483330ff1001e00b8007002200dc0d5851502f6006a008c0710072005c1e78011005a01cc0bd885500cd004600b8073002e00f41b0803902f60f3c03d8001000a21541f986770cfa19d4342892d0c9602d4026881300660f140af80250136004410984fd040e2a6c27483a30a72040c23a89e30892106c3c8403d8072005c03980848073001c00b83cf006e00bc0444037800a06a40004007800e22fa012c32900c9006e00281e1095e1264000818908f611c4026807f07d2006425f820100362fd4563801300ee26840f782650662017c2f183af0b6e1034205837480370d2c1118274802f00dc43f400191a200e400b8025000214743d84001800200f403a800516520f2c0008059003600e40128017005e043a01ec00d002e00141f486230002211a012c039002e21fc003800507d202940124017808600e401e80168087001c1f48005002e08fc01a8878807b0f2c04840178002001c0928004800300e40008017079e00bc457845d000a00f459480390002005c45985ff0c0e1a141e7823f07d200d400488a0807b00e4000851d03f20f3c00b802f115e22cc30386430bfe24b41f48005047e00d443f803d001a012a01ec21b0f12061c12b401780020f3c01c802d115e117401c8007005a01240008b8707d2001411f803500862ca444a40018072000400b8005079e01ac017800d021e00f2035c3e9009e001200bc0850003005c00281ab0072000459480d1005e0f3c0444017807204a4000c039002e022c006806b08ba145c000408b800a001c07b8878802f001401c800d079e001c141806b002e145c43c815f011a2e6a01cc80d0072022c00283e90c4620e2045c0050116047c024408b800e210a042c00711b101d6003800507d20494311882e80e3003400288d31652231a035c007000a22ec59488c2807b161c45440398072001401e8b2900d6234c03988ac80d70fa4002803510fd013e01a8886807b00e403a83cf07d2001401a887f08ba0fcc006803d0097034c480403d801a0f3c02788dc807300e400280b1107100e6002880d017a00cc3a581e100d600f443f845d001a01dc08a811d00e2041c01c804b1572037c09c851502ca0e941d5822b120101ae00280bd0066078428b803d10fe037c01c807080cb14040a88456802f0d440f080c7002d012600380ba807b03dc0024037800a001c1f48025018e001400383e913f6009200bc347044203ba003c007035500464968b5b04262a6c10384e902720b4433d8860801703fc16687870372300c1874007800a29cc00883e9000e00dc00883e9001500460028037002204b40028a73002e00dc0088005016221340af8743009a07844d681070d2900de002804d07d21f0401a4011802213241f48037001700f400580d4807b053c002403790fe005c0088005009a07844d68107107211740af8694802f001440680bd02d90046264800507d202c4003400b824200145bc891b009a058c24f89ad08462552003c121000a16fc5b8804d0946127c5fc4005802200143f1803d00ca002c0088007002e001401b81670f55002e00583cd00c9002e005806b0b7e122c5b8841b083a00440038065002e022c01b84b30092116c0fc80050a3a12642498bcf069a16d42f285bd0a022674351406b8b7e122c1f28053011600dc03284b30092116c0088007002e07e428e808500d6181c109869d0d0a24ec26c85010b4212da045c049000a1142035c011000e00dc0fc81370109019600287f680930f2c0088007006e038400bc017001700140054017802e012400287a0809f19f433a8685001324b40044049807a001401b8011000e147411f83e9123611c402780490fee02bc3ef4049815a0122027c0050f55005e00280170f41012606b809c800b0014024880c800b013c01e891b08e2022c00288d30022001c01b851d107201ac0fb80ad116d001648d84710022001c01b851d047e0fa406b894d12a207cc09c80a1096624dc032800510590286450884f0216117401d8ab88117013c0d58017923600dc0088007047e13241f48016809301fc02481aa807b0044003803d006d012601b8011000e012401e88d2809301240088007006e28842ff892d147220e2024c049121a234a024c5bf091600dc00880071442180433b86070d0a1a7428e823f07d20f3425980490f4a198428082130b42116c2de8b2313ae274406c4049826e288201ec4c90141)) (q (ReplayFast.packedGroup 6 0x6a003c0130052057c000800d077e0f64474800708be008c43a88ea801f00340078000802705ec0068001002a00b4049887100e2036c3c680130fed00b600a88e7001a00044788145067600b400787f6805b057c085861117c500a600a88d300020034007802902be0f64016800780061f5c3ef81f7000d00b65f186130c8622b400185190436277c45b402980020094079809310b5009601480010fae086c012808e805300344928000800f0cec003402581b60532000c001101900762a185e6800f000c10d815a800b236401188dc80070034000880d003a2344573868907b2000c46988bf018602fc43f87cb000e00ac30786670a761dd446380050e8a0fb45c9401d803a2342011c031072a1f3200ec01d0daa21fa00ec073027203142a08acd0f9600ec08581471571006e085802900ba0744005401380de2dea007c0bf0d11002e2a184ae8013015c24c81848003000400487ca8003005401d88570001002600a88d30002268c2ff892d001a002c0038547019600240864007907a22b2000c00d00160f7442f80011142003c006800b07ba0004016807f000e04e409f840b009a07f459886a0801305bc2128076800f003c000889f005a02042ff86070d0a00040048013112600b404085ff09660f6c006807b06c218bc22f8431001a151c000802d010217fc33d8853125a002c03f810d0bd61ef41d5803b148e28540038441089a084c0ab878f066219aa009c001110d003e00687750017002c000887e801721644634007873e2ab42ff8159125a17bc0274001801a001c000801511a5001e36a88ac8003000402a80010076001c4a1860d0c0201fc3a989b8800f001c11f8015012a0072003c0010076250c306860100fa22da000c02301920004011801b004a002c00387c3005a05243eb81f5010e17fc496897b0f8d001e0118001001e002c0008023000e000c3f286d50fa21dd4024400b80461b540098213000e002c0018001012a007409f8b4d0f65004e00080070016000c3f2802300b6004c09f87b3020a1f42009c0cd0a82028a005c0010046011c0008023002a006c04a8205097e1044009800b022e11fc54a81bb00cd002e10284bf082616c407f800b03721e0c1444013840a12fc1e08bd90f0e01e2000c02f006600b4278800101ee004a019c02f005a005400080f7006500be01680c90daa012c012c0150fed006e2a08464800f03ac003801b0fad008e00380128037001c012800700261184003801b114a00bc01187e8805f0db4001809503ea1f0c3e3801d005d001e07b8006805f04fc0ca897a803700bc01a80f70192006a01ac02f06da000c01986d50fb500be1b68003047e00bc06487f6805f00d40194025802a1fdc016804a800300d40008032804307d459f401984a613d412c401580061d740064007819200d2002c8c7072a1f2a001c00300be000c22f80188007000c47c8007000a000c00a803907be14bc23083f707561b5401483d90076236403a8b8703f223d42ff86cd0cc6084c28985110b92122c24b803c802b00140018111000f000c01c83df10a22072001c00707be14bc00280030106005401084610d020eac36a88e5005e23fc1ca87530edd008601d8174802b000c41140078086000e002800707b2008401d88570d1a009443f852f00fe0f7c299846107ee0ea41d588ad03f200540a086cd02b2084c2888a27092e219c03689c7059e0b4408d8b83146a254c0018a69034e04c2012c095014a039c1ca8763112d0086002800700420094045852f07be00ac2308681075600bc40f83950f4617dc32d8b5309960dca017c4610d020eac29783df092a126c09989710236129c522842e804b01640418095019d008636a86730056200c3b187cd072a207a003c00700420294069400780420014069802b007600bc1b08007004a036c21b84c3044e07fc5218139025500be0a580068043001404b802f072a00843b18016805f00ac3e68010802b00ac5c386030bf617fc331892d03f200ec03d801515ba0e0c10c821501f20d840fc83950cda21244c180e503aa06da002c0050fc600bc00287f4805f00dc002808501121fa404b808d07be14bc0fc8015042600bc5c385ff125a2b740ac804507aa198c11f807f0d66130c288848b092e0e1c20b87b50f7a01b44e382cf1009023611f807f012a05ec0674089806e001404287e90fae029402288570f7900de01b80830111022e0618532811300143d0403d813e0e1a01bc013000b02140458037000a03244494037806e216447a4037800a1da440e4005821200f4044803710b2001201bc0f7006d022e048808b010a026c04680c9112d023604680c9113d023604680c9110e22cc2ff866303f20054109804507aa0f7c297845f0f2a0eac43585130a2217242458387082e2b1c216409b810a231c42c808a811b14dc065863b07560f7c0464091811602140698043014a004442c80208117022c3b4880c811b078403b811d022a21ac115408b81a6001c044c0bd0d31021659487ca81070efc3ca400f97b6003c02383dd17ba229200dc035003501d646c81f907b21ee43664073841a2c32038c13b10e101be492815480d71f5c05f801680cf0cb40e740498fc21f74016897b03ea0122032c4b31801017e2948018809f0ec41db806e809b227c041888680971f5c04187f48003) (q (ReplayFast.packedGroup 5 0x6c3a98a210c0e190c00388d28007231c00183d100120e5402080110e8a122c00584a703a211c4002400386fe005c02080010012006c0138a2103f2181c2ff86050c86198c314802f003e000c01280078a320054009847103a200aa001c02107560024017800707a2000c1c3848b001600640114003882e10b4083800f003a1114001401984260062000c0010052008200cc1d100310036019800c8017002c006400f801e04ba017c02f001900b6344800c80571924006402180420032014c3bd0019009e007881c804b003c47d401f801e224a001c003031d007600181988033000c129401380060962004c5430019001e22f800c8003003401480010056014c1fa889e800323fc023802d121200340078003001223bc014802b00a6223c0268025004e01fc01d889f02320e7c22f85430d12181c30286430c52001c5c1840d003a11c425881d10032007c009821310de0124000804505762992003c003000e041c0c781590086242c074402d801a002401b8349069e00b2015c00f11f100a6411801b80a20032008c00d00561994334865d0bfa0dcc2658060801f003c006400780520032001c00d002200d419c800708be150c2f4800f02f600e4001803f080610b400d8a6505360a4c3c0401b88be00e400780030672001c2a185e9007e100c2168689005200440bd85c9007a2ddc15f801b01f6013a01ec00f0672117c2a185e900420ef43f5403980220ce4344802108be150c2f483bd001e05ec5c1842901fa2ddc3f540118022014c00640378096106c22f8543006e116201ac0330d11004601a8010806f124c026403580a621fa00dc1cb003500ce01987ca803f0b5400f402d805a0262017c02f13cd008e01e8510802f00d400b805300aa008c01b83f5007101560288016806f00dc007801680a700bc3444051877e008601486a0803f0cec08c81350041000610b80008037006c00f404f80a20002026c5bf0001012e5b880008093275c0004047921a0002022c1710001010e0538000807b0f9c000403b8036239200bc01b002d00e600d8886806f006c46c403580362372019c0b3000100c600d88ac805f02dc000402d87ca0002014c3e10001009602980008047006c409400f801e0002009c13d0025006e00685470035007647c83211045006e00080b9170900560fc86c88027018c52b400f87762172002c3950009001e22f801c800b010403440038ab21542000c839000600040068689018621fa001c001001a1edc0018029000200341df845f0d12150c2f5800500d5000e009800d07b2000c28c883d0436184c30786430d0a17ec4ef80650916003c00380250076) (ReplayFast.packedGroup 0 0x5a0034018801b101a000c02380010992))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18579 : (runProg 6 (evenMask 217) (s18579,get4 s18579 0) p18579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h74 h82 h85 h100 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6377 u18 18) u46 46) u82 82) u110 110)
  have u89 := (R (R (R (R Z6378 u18 18) u46 46) u82 82) u110 110)
  have u59 := (R (R (R (R Z6379 u18 18) u46 46) u82 82) u110 110)
  have u123 := (R (R (R (R Z6380 u18 18) u46 46) u82 82) u110 110)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s18579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6935,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1125 85),(R u57 Z2070 57),Z3373⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z7408 u18 18) u82 82),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R (R Z1329 u18 18) u25 25),(R u116 Z2578 116),Z3719⟩,⟨⟨(R u91 Z555 91),(R (R Z7785 u46 46) u110 110),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1538,Z2827,(R Z4152 u100 100)⟩,⟨Z781,Z1773,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z5093⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z7010 u46 46) u110 110),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u85 Z1175 85),(R u108 Z2250 108),Z3446⟩,⟨⟨(R Z348 u69 69),(R (R Z7477 u46 46) u110 110),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1394,(R u116 Z2677 116),Z3818⟩,⟨Z618,(R u27 Z1571 27),(R (R Z2881 u52 52) u64 64),Z4448⟩,⟨Z811,(R u37 Z1885 37),Z3158,(R (R Z6725 u46 46) u110 110)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7122 u46 46) u110 110),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1202,(R u47 Z2386 47),Z3546⟩,⟨⟨Z393,(R (R Z7528 u18 18) u82 82),Z393,Z393⟩,(R Z1446 u124 124),(R u101 Z2740 101),Z3863⟩,⟨(R u10 Z677 10),(R Z1630 u64 64),Z2901,(R Z4684 u124 124)⟩,⟨(R u27 Z941 27),(R u101 Z1937 101),(R u47 Z3231 47),(R (R Z6794 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7337 u46 46) u110 110),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1233,(R u108 Z2479 108),Z3641⟩,⟨⟨(R u65 Z443 65),Z7658,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1510,Z2797,(R Z3992 u8 8)⟩,⟨(R u47 Z739 47),(R u37 (R u1 Z1666 1) 37),(R u57 Z2948 57),(R (R Z4862 u8 8) u100 100)⟩,⟨(R u116 Z1034 116),(R u101 Z1988 101),(R u128 (R Z3311 u124 124) 128),Z6839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6950 u18 18) u82 82),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1135,(R u121 Z2106 121),Z3380⟩,⟨⟨Z287,Z7431,Z287,Z287⟩,(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z2592 u82 82),Z3775⟩,⟨⟨Z570,(R (R Z7840 u46 46) u110 110),Z570,Z570⟩,Z1545,Z2839,(R Z4276 u100 100)⟩,⟨Z790,(R Z1812 u100 100),(R u57 Z3112 57),(R Z5105 u100 100)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z7068 u18 18) u82 82),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1180,(R (R u108 (R Z2270 u100 100) 108) u124 124),Z3472⟩,⟨⟨Z380,(R (R Z7503 u18 18) u82 82),Z380,Z380⟩,(R u27 Z1399 27),(R (R u116 Z2695 116) u124 124),Z3825⟩,⟨Z642,(R u91 Z1585 91),Z2888,(R Z4476 u100 100)⟩,⟨Z818,(R u101 Z1891 101),(R (R Z3182 u46 46) u64 64),Z6740⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7143,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1210,(R u47 Z2394 47),Z3575⟩,⟨⟨Z397,(R (R Z7536 u18 18) u82 82),Z397,Z397⟩,Z1476,Z2753,Z3873⟩,⟨(R u10 Z688 10),(R u128 Z1636 128),(R u57 Z2915 57),(R Z4762 u8 8)⟩,⟨(R u27 Z954 27),(R u37 Z1959 37),(R u128 Z3246 128),(R (R Z6798 u18 18) u82 82)⟩⟩,⟨⟨⟨Z178,Z7367,Z178,Z178⟩,Z1239,(R u57 Z2497 57),Z3651⟩,⟨⟨(R u10 Z471 10),(R (R Z7691 u46 46) u110 110),(R u10 Z471 10),(R u10 Z471 10)⟩,Z1514,Z2802,(R Z4008 u8 8)⟩,⟨Z753,(R u101 (R u65 Z1703 65) 101),(R u57 Z2952 57),(R (R Z4866 u8 8) u100 100)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2011,(R u128 (R Z3316 u124 124) 128),(R (R Z6850 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6957 u18 18) u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1147 u82 82),(R u108 Z2145 108),Z3386⟩,⟨⟨(R Z297 u69 69),Z7445,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u116 Z2621 116),Z3786⟩,⟨Z596,Z1550,Z2855,(R Z4332 u100 100)⟩,⟨(R Z799 u8 8),Z1817,(R u121 Z3132 121),Z5288⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z7084 u18 18) u82 82),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1184,Z2276,Z3486⟩,⟨⟨Z385,(R (R Z7510 u18 18) u82 82),Z385,Z385⟩,(R u27 Z1403 27),(R (R u116 (R Z2699 u100 100) 116) u124 124),Z3835⟩,⟨(R Z666 u69 69),(R u91 Z1592 91),(R u116 Z2892 116),(R Z4560 u100 100)⟩,⟨Z825,(R u101 Z1896 101),Z3193,Z6767⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7293 u18 18) u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1219,(R u47 Z2403 47),Z3596⟩,⟨⟨Z401,(R (R (R (R Z7554 u18 18) u46 46) u82 82) u110 110),Z401,Z401⟩,(R u85 Z1493 85),Z2766,Z3879⟩,⟨Z711,Z1646,(R u121 Z2932 121),(R (R Z4803 u8 8) u100 100)⟩,⟨Z989,(R u47 (R u37 Z1969 37) 47),(R u128 Z3294 128),Z6819⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z7386 u46 46) u110 110),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1247,Z2541,Z3668⟩,⟨⟨(R u10 Z480 10),(R (R Z7721 u46 46) u110 110),(R u10 Z480 10),(R u10 Z480 10)⟩,Z1519,Z2806,(R Z4024 u8 8)⟩,⟨Z764,(R Z1734 u38 38),(R u121 Z2977 121),(R Z4879 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z2034 u8 8) u38 38),Z3322,Z6860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6992,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,(R (R Z2194 u44 44) u59 59),Z3415⟩,⟨⟨(R Z323 u8 8),Z7458,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1387 91),(R u116 Z2630 116),Z3810⟩,⟨(R u108 Z609 108),(R u27 Z1560 27),Z2863,Z4424⟩,⟨(R Z803 u8 8),Z1831,(R u121 Z3142 121),(R Z5770 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z7089 u18 18) u46 46) u82 82) u110 110),Z88,Z88⟩,Z1193,(R u101 Z2320 101),Z3536⟩,⟨⟨Z389,(R (R Z7519 u18 18) u82 82),Z389,Z389⟩,(R u91 Z1423 91),(R u101 Z2729 101),Z3859⟩,⟨Z671,Z1606,(R u128 (R u116 Z2896 116) 128),(R Z4576 u100 100)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z3202,(R (R Z6779 u18 18) u82 82)⟩⟩,⟨⟨⟨Z141,(R (R Z7312 u18 18) u82 82),Z141,Z141⟩,(R Z1227 u8 8),(R u47 Z2408 47),Z3620⟩,⟨⟨Z405,(R (R Z7646 u46 46) u110 110),Z405,Z405⟩,Z1502,(R Z2777 u38 38),(R Z3976 u8 8)⟩,⟨Z724,(R u128 Z1650 128),(R u121 Z2942 121),(R (R Z4810 u8 8) u124 124)⟩,⟨(R Z1014 u52 52),(R u47 (R u37 Z1973 37) 47),(R u128 Z3304 128),Z6826⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7401 u18 18) u82 82),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1251,(R (R Z2565 u18 18) u52 52),Z3691⟩,⟨⟨(R u27 Z531 27),(R (R Z7756 u46 46) u110 110),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1531,Z2813,(R (R Z4040 u8 8) u124 124)⟩,⟨(R Z774 u111 111),(R Z1760 u100 100),(R u121 Z2981 121),(R Z4894 u8 8)⟩,⟨Z1111,(R Z2060 u100 100),Z3352,Z6881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6940 u46 46) u110 110),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1129 85),(R u121 Z2093 121),Z3375⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7409 u18 18) u82 82),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R (R (R Z1354 u74 74) u82 82) u89 89),(R u116 Z2579 116),Z3750⟩,⟨⟨(R u91 Z557 91),Z7794,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1539,Z2829,Z4196⟩,⟨Z783,Z1787,Z3105,(R Z5099 u124 124)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z7024 u46 46) u110 110),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1176 85),(R u108 Z2253 108),Z3449⟩,⟨⟨(R Z349 u69 69),Z7486,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u27 Z1395 27),(R u116 Z2680 116),Z3820⟩,⟨Z621,(R u27 Z1572 27),(R (R Z2885 u52 52) u64 64),Z4456⟩,⟨Z812,(R (R u37 Z1888 37) u38 38),(R (R Z3179 u46 46) u64 64),Z6733⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7131 u46 46) u110 110),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1205,(R u47 Z2388 47),Z3550⟩,⟨⟨Z394,(R (R Z7529 u18 18) u82 82),Z394,Z394⟩,Z1447,(R u101 (R u85 Z2742 85) 101),Z3864⟩,⟨(R u10 Z682 10),(R Z1631 u64 64),(R u128 (R u116 Z2902 116) 128),(R (R Z4741 u8 8) u100 100)⟩,⟨(R u27 Z945 27),(R u101 Z1938 101),(R (R Z3233 u59 59) u64 64),(R (R Z6795 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z7340,(R Z166 u8 8),(R Z166 u8 8)⟩,Z1234,(R u128 (R u108 Z2480 108) 128),Z3642⟩,⟨⟨(R u65 Z450 65),Z7664,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1511,Z2798,(R Z3996 u8 8)⟩,⟨(R u47 Z742 47),(R u37 (R u1 Z1672 1) 37),(R u57 Z2949 57),(R (R Z4863 u8 8) u100 100)⟩,⟨(R u116 Z1035 116),(R u101 Z1996 101),(R u128 (R Z3312 u124 124) 128),(R (R Z6842 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6951 u18 18) u82 82),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1136,Z2112,Z3382⟩,⟨⟨(R Z294 u69 69),Z7432,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1358 u74 74) u82 82) u89 89),Z2594,Z3776⟩,⟨(R u10 Z576 10),Z1546,Z2841,Z4320⟩,⟨Z793,(R Z1813 u100 100),(R u57 Z3117 57),(R Z5117 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7074,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1181,(R (R u108 (R Z2273 u100 100) 108) u124 124),Z3475⟩,⟨⟨Z381,(R (R Z7504 u18 18) u82 82),Z381,Z381⟩,(R u27 Z1400 27),(R u116 (R Z2696 u100 100) 116),Z3828⟩,⟨Z643,(R u91 Z1586 91),Z2889,Z4512⟩,⟨Z820,(R u101 Z1892 101),(R (R Z3184 u46 46) u64 64),(R (R Z6742 u46 46) u110 110)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7146 u46 46) u110 110),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1212,(R u47 Z2395 47),Z3577⟩,⟨⟨Z398,(R (R Z7537 u18 18) u82 82),Z398,Z398⟩,(R u85 Z1481 85),Z2754,Z3874⟩,⟨Z699,(R u128 Z1641 128),(R u57 Z2923 57),(R Z4778 u8 8)⟩,⟨(R u91 Z967 91),(R u47 (R u37 Z1960 37) 47),(R (R Z3263 u111 111) u123 123),(R (R (R (R Z6800 u18 18) u46 46) u82 82) u110 110)⟩⟩,⟨⟨⟨Z184,Z7368,Z184,Z184⟩,Z1240,(R u57 Z2503 57),Z3658⟩,⟨⟨(R u10 Z472 10),(R (R Z7699 u46 46) u110 110),(R u10 Z472 10),(R u10 Z472 10)⟩,Z1515,Z2803,(R (R Z4012 u8 8) u100 100)⟩,⟨Z755,(R u101 (R u65 Z1704 65) 101),(R u57 Z2953 57),(R (R Z4867 u8 8) u100 100)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z2028,Z3317,Z6853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6976 u46 46) u110 110),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1148,(R u108 Z2157 108),Z3388⟩,⟨⟨(R Z298 u69 69),(R (R Z7447 u46 46) u110 110),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1379 91),(R u116 Z2623 116),Z3787⟩,⟨(R u108 Z598 108),(R u27 Z1554 27),Z2856,Z4348⟩,⟨Z800,Z1819,(R u121 Z3136 121),(R Z5330 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7085 u18 18) u82 82),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1186 85),(R u47 (R u37 Z2287 37) 47),Z3508⟩,⟨⟨Z386,(R (R Z7512 u18 18) u82 82),Z386,Z386⟩,(R u27 Z1404 27),(R u37 Z2703 37),Z3841⟩,⟨(R Z668 u69 69),(R u91 Z1596 91),(R u128 Z2893 128),(R Z4564 u100 100)⟩,⟨Z826,(R u101 Z1898 101),(R u128 Z3195 128),Z6769⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7301 u46 46) u110 110),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1222 u8 8),(R u47 Z2404 47),Z3613⟩,⟨⟨Z402,(R (R (R (R Z7555 u18 18) u46 46) u82 82) u110 110),Z402,Z402⟩,(R Z1496 u89 89),Z2768,Z3880⟩,⟨(R (R Z719 u74 74) u110 110),(R u128 Z1647 128),(R u121 Z2933 121),(R Z4806 u8 8)⟩,⟨Z995,(R u37 Z1970 37),(R u128 Z3298 128),Z6820⟩⟩,⟨⟨⟨(R Z191 u100 100),Z7395,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1248,Z2547,Z3670⟩,⟨⟨(R u10 Z481 10),Z7733,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1527,Z2808,(R Z4028 u8 8)⟩,⟨Z771,(R Z1735 u38 38),(R u121 Z2978 121),(R Z4885 u8 8)⟩,⟨Z1095,(R (R Z2035 u8 8) u38 38),Z3339,Z6861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6993,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,(R u108 Z2198 108),Z3441⟩,⟨⟨(R Z324 u8 8),Z7459,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1388 91),Z2639,Z3811⟩,⟨(R u108 Z610 108),(R u27 Z1565 27),Z2869,Z4428⟩,⟨Z806,(R (R Z1842 u44 44) u52 52),(R u121 Z3143 121),Z5839⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7092 u18 18) u82 82),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1194,(R u101 Z2322 101),Z3538⟩,⟨⟨Z390,(R (R Z7522 u18 18) u82 82),Z390,Z390⟩,(R u91 Z1425 91),(R u101 Z2732 101),Z3860⟩,⟨(R u10 Z672 10),Z1620,(R u116 Z2897 116),(R (R Z4580 u100 100) u124 124)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1932 101),(R Z3209 u110 110),Z6785⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z7314 u18 18) u46 46) u82 82) u110 110),Z161,Z161⟩,Z1228,Z2435,Z3632⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z7649,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1503,(R Z2779 u38 38),(R Z3980 u8 8)⟩,⟨Z726,(R u128 Z1651 128),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R Z4811 u8 8)⟩,⟨(R u116 Z1022 116),(R u37 Z1974 37),(R u128 Z3305 128),Z6827⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7402 u18 18) u82 82),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1252,(R u116 Z2568 116),Z3692⟩,⟨⟨(R u91 Z544 91),(R (R Z7757 u46 46) u110 110),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1534,Z2815,(R Z4044 u8 8)⟩,⟨Z777,(R Z1761 u100 100),(R u121 Z2982 121),Z5073⟩,⟨Z1115,Z2061,Z3353,(R (R Z6895 u46 46) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6947 u18 18) u82 82),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u85 Z1130 85),(R u121 Z2096 121),Z3376⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z7425,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R (R Z1355 u82 82) u89 89),(R u116 Z2581 116),Z3756⟩,⟨⟨(R u91 Z558 91),(R (R Z7805 u46 46) u110 110),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1540,Z2830,(R Z4216 u100 100)⟩,⟨Z784,Z1788,(R u57 Z3106 57),Z5100⟩⟩,⟨⟨⟨Z35,(R (R Z7025 u46 46) u110 110),Z35,Z35⟩,(R u85 Z1177 85),(R u108 Z2256 108),Z3469⟩,⟨⟨(R Z350 u69 69),(R (R Z7501 u18 18) u82 82),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u27 Z1396 27),(R u116 Z2686 116),Z3823⟩,⟨Z639,(R u91 Z1580 91),(R u116 Z2886 116),(R Z4460 u124 124)⟩,⟨Z815,(R u101 Z1889 101),(R Z3180 u64 64),(R (R Z6734 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7137,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1206,(R u47 Z2389 47),Z3564⟩,⟨⟨Z395,(R (R Z7531 u18 18) u82 82),Z395,Z395⟩,(R (R Z1469 u21 21) u25 25),(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨(R u10 Z683 10),(R Z1632 u64 64),(R u128 (R u116 Z2903 116) 128),(R (R Z4758 u8 8) u100 100)⟩,⟨(R u27 Z947 27),(R u101 Z1941 101),(R u128 Z3239 128),(R (R Z6796 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7347 u46 46) u110 110),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1235,(R u128 Z2481 128),Z3644⟩,⟨⟨(R u10 Z463 10),(R (R Z7675 u46 46) u110 110),(R u10 Z463 10),(R u10 Z463 10)⟩,Z1512,Z2800,(R Z4000 u8 8)⟩,⟨Z751,(R u101 (R u65 Z1692 65) 101),(R u57 Z2950 57),(R (R Z4864 u8 8) u100 100)⟩,⟨(R Z1036 u82 82),(R u101 Z1997 101),(R u128 (R Z3313 u124 124) 128),Z6846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z6953 u18 18) u46 46) u82 82) u110 110),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1137,Z2117,Z3384⟩,⟨⟨(R Z295 u69 69),(R (R Z7438 u46 46) u110 110),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u27 Z1363 27),(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨(R u10 Z579 10),Z1547,Z2850,Z4324⟩,⟨Z796,(R Z1814 u100 100),(R u57 Z3118 57),(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z7076 u46 46) u110 110),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1182,(R (R u108 (R Z2274 u100 100) 108) u124 124),Z3477⟩,⟨⟨Z382,(R (R (R (R Z7506 u18 18) u46 46) u82 82) u110 110),Z382,Z382⟩,(R u27 Z1401 27),(R (R u116 (R Z2697 u100 100) 116) u124 124),Z3829⟩,⟨Z647,(R u91 Z1590 91),(R u128 (R u116 Z2890 116) 128),(R Z4516 u100 100)⟩,⟨Z822,(R u101 Z1894 101),(R u128 Z3186 128),Z6746⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7160 u46 46) u110 110),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R u47 Z2398 47),Z3579⟩,⟨⟨Z399,(R (R (R (R Z7540 u18 18) u46 46) u82 82) u110 110),Z399,Z399⟩,(R u85 Z1482 85),Z2757,Z3875⟩,⟨Z700,(R u128 Z1642 128),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4780 u8 8)⟩,⟨(R u91 Z971 91),(R u37 Z1961 37),(R u128 Z3292 128),(R (R Z6803 u18 18) u82 82)⟩⟩,⟨⟨⟨Z188,(R (R Z7371 u46 46) u110 110),Z188,Z188⟩,Z1241,(R u121 Z2516 121),Z3661⟩,⟨⟨(R u10 Z475 10),(R (R Z7706 u46 46) u110 110),(R u10 Z475 10),(R u10 Z475 10)⟩,Z1516,Z2804,(R Z4016 u8 8)⟩,⟨Z758,Z1712,(R u57 Z2954 57),(R Z4870 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z2032 u38 38),Z3319,Z6854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6979,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1154,(R (R Z2168 u74 74) u110 110),Z3390⟩,⟨⟨Z300,Z7451,Z300,Z300⟩,(R u91 Z1380 91),(R u116 Z2626 116),Z3789⟩,⟨(R u108 Z600 108),(R u27 Z1558 27),Z2859,(R Z4360 u124 124)⟩,⟨(R Z801 u8 8),Z1822,(R u121 Z3137 121),(R Z5532 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7086 u18 18) u82 82),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1188 85),(R u47 (R u37 Z2290 37) 47),Z3509⟩,⟨⟨Z387,(R (R Z7513 u18 18) u82 82),Z387,Z387⟩,(R u91 Z1421 91),(R u37 Z2706 37),Z3854⟩,⟨(R Z669 u69 69),(R u91 Z1597 91),(R u128 Z2894 128),(R Z4568 u100 100)⟩,⟨Z830,(R u101 Z1899 101),(R u128 Z3197 128),(R (R Z6773 u46 46) u110 110)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7308 u18 18) u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1224 u8 8),(R u47 Z2406 47),Z3616⟩,⟨⟨Z403,(R (R Z7564 u18 18) u82 82),Z403,Z403⟩,Z1500,Z2771,Z3881⟩,⟨(R (R Z720 u74 74) u110 110),(R u128 Z1648 128),(R u121 Z2939 121),(R Z4807 u8 8)⟩,⟨Z1006,(R u37 Z1971 37),(R u128 Z3299 128),Z6821⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z7399 u18 18) u82 82),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1249,Z2558,Z3689⟩,⟨⟨(R u27 Z518 27),(R (R Z7735 u46 46) u110 110),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1528,Z2810,(R Z4032 u8 8)⟩,⟨(R Z772 u111 111),(R Z1737 u38 38),(R u121 Z2979 121),(R (R Z4891 u8 8) u124 124)⟩,⟨Z1109,(R (R Z2037 u8 8) u38 38),Z3341,(R (R Z6871 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6995 u46 46) u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1169 u21 21),(R u108 Z2205 108),Z3443⟩,⟨⟨Z334,(R (R Z7462 u46 46) u110 110),Z334,Z334⟩,(R u91 Z1390 91),(R Z2646 u123 123),Z3816⟩,⟨(R u108 Z611 108),(R u27 Z1566 27),Z2875,(R Z4432 u100 100)⟩,⟨Z808,(R u37 Z1879 37),(R u121 Z3144 121),(R Z5847 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7093 u18 18) u82 82),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1199,(R (R Z2325 u110 110) u111 111),Z3539⟩,⟨⟨Z391,(R (R Z7523 u18 18) u82 82),Z391,Z391⟩,(R u91 Z1426 91),(R u101 Z2734 101),Z3861⟩,⟨Z673,(R Z1628 u64 64),(R u116 Z2898 116),(R Z4584 u100 100)⟩,⟨Z936,(R u101 Z1934 101),Z3211,(R (R Z6787 u46 46) u110 110)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7317 u18 18) u82 82),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1229,(R u47 Z2444 47),Z3633⟩,⟨⟨(R u1 Z417 1),(R (R Z7654 u46 46) u110 110),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1504,Z2792,(R Z3984 u8 8)⟩,⟨(R u47 Z728 47),(R u128 Z1652 128),Z2946,(R Z4843 u8 8)⟩,⟨(R u116 Z1025 116),(R u101 Z1985 101),(R u128 Z3306 128),Z6829⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7403 u18 18) u82 82),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1253,(R u116 Z2570 116),Z3694⟩,⟨⟨(R u91 Z548 91),(R (R Z7770 u46 46) u110 110),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1536,Z2821,(R Z4048 u8 8)⟩,⟨Z778,(R Z1762 u100 100),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R Z5078 u100 100)⟩,⟨(R u85 Z1123 85),(R Z2062 u100 100),Z3359,(R (R Z6926 u46 46) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6949 u18 18) u82 82),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1131 85),(R u121 Z2102 121),Z3378⟩,⟨⟨(R Z272 u38 38),(R (R Z7428 u46 46) u110 110),(R Z272 u38 38),(R Z272 u38 38)⟩,(R (R Z1356 u74 74) u89 89),Z2584,Z3763⟩,⟨⟨Z565,(R (R Z7806 u46 46) u110 110),Z565,Z565⟩,Z1544,Z2831,Z4239⟩,⟨Z787,Z1791,(R u57 Z3111 57),Z5101⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7062 u46 46) u110 110),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1178 85),(R u108 Z2262 108),Z3470⟩,⟨⟨(R Z352 u69 69),(R (R Z7502 u18 18) u82 82),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1398 27),(R (R u116 (R Z2694 u100 100) 116) u124 124),Z3824⟩,⟨Z640,(R u91 Z1584 91),(R u128 Z2887 128),Z4472⟩,⟨Z817,(R u101 Z1890 101),(R (R Z3181 u46 46) u64 64),Z6739⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7139 u46 46) u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1208,(R u47 Z2392 47),Z3572⟩,⟨⟨Z396,(R (R (R (R Z7533 u18 18) u46 46) u82 82) u110 110),Z396,Z396⟩,(R Z1470 u25 25),(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨Z685,Z1634,(R u116 Z2904 116),(R Z4759 u8 8)⟩,⟨(R u27 Z951 27),Z1958,(R u128 Z3241 128),(R (R Z6797 u18 18) u82 82)⟩⟩,⟨⟨⟨Z172,(R (R Z7364 u46 46) u110 110),Z172,Z172⟩,Z1238,(R u57 Z2490 57),Z3645⟩,⟨⟨(R u10 Z466 10),(R (R Z7676 u46 46) u110 110),(R u10 Z466 10),(R u10 Z466 10)⟩,Z1513,Z2801,(R Z4004 u8 8)⟩,⟨Z752,(R u101 (R u65 Z1698 65) 101),(R u57 Z2951 57),(R (R (R Z4865 u8 8) u100 100) u124 124)⟩,⟨(R u85 Z1070 85),(R u101 Z2000 101),(R u128 (R Z3315 u124 124) 128),Z6848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6956 u18 18) u82 82),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1141,(R u10 Z2126 10),Z3385⟩,⟨⟨(R Z296 u69 69),Z7441,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u27 Z1371 27),(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨Z582,Z1548,Z2853,Z4328⟩,⟨(R Z798 u8 8),(R Z1815 u100 100),(R u57 Z3123 57),Z5177⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7083 u18 18) u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1183,(R (R u108 (R Z2275 u100 100) 108) u124 124),Z3483⟩,⟨⟨Z384,(R (R Z7509 u18 18) u82 82),Z384,Z384⟩,(R u27 Z1402 27),(R (R u116 (R Z2698 u100 100) 116) u124 124),Z3830⟩,⟨(R Z665 u69 69),(R u91 Z1591 91),(R u116 Z2891 116),(R Z4556 u100 100)⟩,⟨Z823,(R u101 Z1895 101),(R u128 Z3188 128),(R (R Z6765 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7161 u46 46) u110 110),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,(R u47 Z2401 47),Z3589⟩,⟨⟨Z400,(R (R Z7544 u18 18) u82 82),Z400,Z400⟩,(R u85 Z1487 85),Z2764,Z3876⟩,⟨Z705,(R u128 Z1645 128),(R u121 Z2931 121),(R Z4801 u8 8)⟩,⟨(R u91 Z980 91),(R u37 Z1962 37),(R u128 Z3293 128),(R (R Z6804 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z7385 u46 46) u110 110),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1244,Z2537,Z3663⟩,⟨⟨(R u10 Z478 10),(R (R Z7720 u46 46) u110 110),(R u10 Z478 10),(R u10 Z478 10)⟩,Z1518,Z2805,(R Z4020 u8 8)⟩,⟨Z761,Z1726,(R u57 Z2955 57),(R Z4874 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z2033 u8 8) u38 38),Z3321,(R (R Z6857 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6986 u46 46) u110 110),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1155,Z2170,Z3412⟩,⟨⟨(R Z322 u8 8),(R (R Z7455 u46 46) u110 110),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1381 91),(R u116 Z2627 116),Z3792⟩,⟨Z608,(R u27 Z1559 27),Z2862,(R Z4384 u100 100)⟩,⟨(R Z802 u8 8),Z1825,(R u121 Z3138 121),Z5634⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7087 u18 18) u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1190 85),(R u47 (R u37 Z2291 37) 47),Z3512⟩,⟨⟨Z388,(R (R (R (R Z7516 u18 18) u46 46) u82 82) u110 110),Z388,Z388⟩,(R u91 Z1422 91),(R u37 Z2714 37),Z3858⟩,⟨(R Z670 u69 69),(R u91 Z1598 91),Z2895,(R Z4572 u100 100)⟩,⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R u101 Z1901 101),(R u128 Z3199 128),Z6777⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7311 u18 18) u82 82),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1225 u8 8),(R u47 Z2407 47),Z3619⟩,⟨⟨Z404,(R (R Z7637 u46 46) u110 110),Z404,Z404⟩,Z1501,(R Z2776 u38 38),Z3883⟩,⟨(R (R Z723 u74 74) u110 110),Z1649,(R u121 Z2940 121),(R Z4809 u8 8)⟩,⟨(R (R Z1011 u18 18) u52 52),(R u47 (R u37 Z1972 37) 47),(R u128 Z3300 128),(R (R Z6823 u46 46) u110 110)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z7400 u18 18) u82 82),(R Z193 u100 100),(R Z193 u100 100)⟩,Z1250,(R (R Z2563 u18 18) u52 52),Z3690⟩,⟨⟨(R u27 Z522 27),(R (R Z7742 u46 46) u110 110),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1529,Z2811,(R Z4036 u8 8)⟩,⟨(R Z773 u111 111),(R Z1759 u100 100),(R u121 Z2980 121),(R Z4892 u8 8)⟩,⟨Z1110,(R Z2058 u100 100),Z3351,(R (R Z6872 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7003 u46 46) u110 110),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1170 u21 21),(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨⟨(R Z347 u69 69),(R (R Z7476 u46 46) u110 110),(R Z347 u69 69),(R Z347 u69 69)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u116 Z2674 116),Z3817⟩,⟨(R Z612 u74 74),(R u27 Z1570 27),(R (R Z2880 u52 52) u64 64),Z4436⟩,⟨Z809,(R u37 Z1881 37),Z3155,(R (R Z6717 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7115,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1201,(R u47 Z2385 47),Z3545⟩,⟨⟨Z392,(R (R (R (R Z7525 u18 18) u46 46) u82 82) u110 110),Z392,Z392⟩,(R u91 Z1428 91),(R u101 (R u85 Z2736 85) 101),Z3862⟩,⟨(R u10 Z676 10),(R Z1629 u64 64),(R u128 Z2900 128),(R Z4588 u100 100)⟩,⟨(R u27 Z938 27),(R u101 Z1935 101),(R u47 Z3225 47),Z6791⟩⟩,⟨⟨⟨(R Z163 u8 8),Z7334,(R Z163 u8 8),(R Z163 u8 8)⟩,Z1232,(R u128 (R u108 Z2478 108) 128),Z3635⟩,⟨⟨(R u1 Z424 1),Z7657,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1507,Z2794,(R Z3988 u8 8)⟩,⟨(R u47 Z733 47),Z1653,(R u57 Z2947 57),(R Z4855 u8 8)⟩,⟨(R u116 Z1033 116),(R u101 Z1987 101),(R u128 Z3310 128),(R (R Z6833 u46 46) u110 110)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7405 u18 18) u46 46) u82 82) u110 110),Z247,Z247⟩,(R u10 Z1319 10),Z2573,Z3696⟩,⟨⟨(R u91 Z554 91),(R (R Z7784 u46 46) u110 110),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1537,Z2824,(R Z4084 u100 100)⟩,⟨Z780,Z1765,(R (R (R Z3076 u44 44) u52 52) u59 59),Z5090⟩,⟨(R u85 Z1124 85),(R Z2063 u100 100),Z3372,(R (R Z6932 u18 18) u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18579 ok18579)
