import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s23185 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (node (lf 103915728511141) (lf 1112518860265586708) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925315) (lf 129753378816036) (lf 1925315) (lf 1925315)) (lf 16980549845)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 76974940848136) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1108003719927611542) (lf 139654084690112)) (node (node (lf 8043618172539877081226) (lf 7822176178857304195102) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 96766418878476) (lf 35738221977629) (lf 35738221977629)) (lf 16443547813) (lf 3359063)) (node (node (lf 8265006124671624773784) (lf 630578722608611336) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953526449) (lf 130851816718356) (lf 12953526449) (lf 12953526449)) (lf 110621361578709332567638062) (lf 15301959780))) (node (node (node (lf 303125) (lf 95668786282536) (lf 303125) (lf 303125)) (node (lf 1433647) (lf 882803944261713956) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 107764756545596) (lf 7449731143) (lf 7449731143)) (lf 2056315)) (node (node (lf 5838675991) (lf 7895918118056491204636) (lf 5838675991) (lf 5838675991)) (node (lf 1515699) (lf 90169080578056) (lf 1515699) (lf 1515699)) (lf 1794139) (lf 3424537)) (node (node (lf 103914386186381) (lf 7084333443002902364200) (lf 103914386186381) (lf 103914386186381)) (node (lf 103915996946589) (lf 8781713105571002810380) (lf 103915996946589) (lf 103915996946589)) (lf 16175128805) (lf 3309935)) (node (node (lf 125906229469349) (lf 1071955126732570632) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 7674737332057157451802) (lf 56630687899719) (lf 56630687899719)) (lf 1657386792662171696) (lf 954870333855924252))) (node (node (node (lf 110511187370119) (lf 17047060606) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715618958) (lf 1062952878165819452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271053890756680) (lf 8781713137456840015942) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2072701)) (node (node (lf 88520954929301) (lf 1080958479038808092) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543157) (lf 5903597691702104670220) (lf 4362543157) (lf 4362543157)) (lf 6107619359) (lf 3178801)) (node (node (lf 2080595983) (lf 9298167911833444024360) (lf 2080595983) (lf 2080595983)) (node (lf 8523341883) (lf 96766553096206) (lf 8523341883) (lf 8523341883)) (lf 893035) (lf 3187075)) (node (node (lf 15503515811) (lf 891789696731340812) (lf 15503515811) (lf 15503515811)) (node (lf 1477220814650114056) (lf 7305703374689027883040) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1974481) (lf 878304193998700596))) (node (node (node (lf 1171471) (lf 125356808634426) (lf 1171471) (lf 1171471)) (node (lf 106114751766697) (lf 13960110160) (lf 106114751766697) (lf 106114751766697)) (lf 1531287650685304900) (lf 17114718399)) (node (node (lf 6789122479188201341064) (lf 9371900838335818137628) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864792845361676440) (lf 84671790792716) (lf 864792845361676440) (lf 864792845361676440)) (lf 1876069) (lf 3547567)) (node (node (lf 53328528793629) (lf 1080973873275338824) (lf 53328528793629) (lf 53328528793629)) (node (lf 11806208975238779502624) (lf 7674584206371291693076) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 139104127590573) (lf 13087604776)) (node (node (lf 11342766217) (lf 9529876494) (lf 11342766217) (lf 11342766217)) (node (lf 1712329) (lf 7231916400593078714404) (lf 1712329) (lf 1712329)) (lf 2056419) (lf 116558433779736)))) (node (node (node (node (lf 1335435) (lf 92369580261406) (lf 1335435) (lf 1335435)) (node (lf 130304812916909) (lf 882803943590625306) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906513101) (lf 107763951239216) (lf 15906513101) (lf 15906513101)) (lf 16443416757)) (node (node (lf 46732801187861) (lf 131956428636256) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 78074452492296) (lf 134702591025317) (lf 134702591025317)) (lf 15101255881) (lf 3383707)) (node (node (lf 33537319477275) (lf 954849990474891294) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557187765) (lf 103363488743436) (lf 106115557187765) (lf 106115557187765)) (lf 1892455) (lf 3375461)) (node (node (lf 11208532131) (lf 806232303356608520) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 7231844337501482516506) (lf 1614019) (lf 1614019)) (lf 9372026984762366017742) (lf 16107724912))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 12013830180) (lf 7449468943) (lf 7449468943)) (node (lf 7449731087) (lf 129754989428796) (lf 7449731087) (lf 7449731087)) (lf 8523833435)) (node (node (lf 14429659287) (lf 9371657643955939688476) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 103363220307976) (lf 2023609) (lf 2023609)) (lf 6107586587) (lf 3293467)) (node (node (lf 103914386137229) (lf 8264952085320225423400) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 6936696425724523053070) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15503794345) (lf 3482023)) (node (node (lf 1026919682362613922) (lf 666609718650896396) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 127007083520135) (lf 114359544709146) (lf 127007083520135) (lf 127007083520135)) (lf 132507192107185) (lf 107212853674012))) (node (node (node (lf 900812294652502150) (lf 109962840309806) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 62125695688745) (lf 936856486645727300) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898670284) (lf 130857722298476) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1711436585663037500)) (node (node (lf 10805780631) (lf 6862972507520915324956) (lf 10805780631) (lf 10805780631)) (node (lf 4362543145) (lf 7305550241306580729868) (lf 4362543145) (lf 4362543145)) (lf 6510223393) (lf 3391797)) (node (node (lf 105014166282395) (lf 810743601981456430) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 107761669537806) (lf 12953575583) (lf 12953575583)) (lf 15906726115) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 936847138179645452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 110514274869385) (lf 107762877497376) (lf 110514274869385) (lf 110514274869385)) (lf 1007733) (lf 1144021520219095098))) (node (node (node (lf 1216014783430770703) (lf 138550948364346) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080969475564880044) (lf 15839158380) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 117112149942421) (lf 17114833121)) (node (node (lf 1270064574955225115) (lf 8412724189696705167388) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 105016045559963) (lf 7231844329804901122060) (lf 105016045559963) (lf 105016045559963)) (lf 13134604257418382426148) (lf 3490121)) (node (node (lf 53330676293661) (lf 1080981569856733270) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 96766955749396) (lf 106115691421857) (lf 106115691421857)) (lf 9298240007368016167084) (lf 12080734260)) (node (node (lf 101716168319113) (lf 1062947927880466446) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 8781442902787499622436) (lf 876635) (lf 876635)) (lf 1728691) (lf 10201530392)))) (node (node (node (node (lf 873787397950750854) (lf 102265185058846) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 130303739076749) (lf 1112496870838009888) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 108863462883376) (lf 15906480269) (lf 15906480269)) (lf 974951)) (node (node (lf 117108525703317) (lf 131956831289446) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857885867424759972) (lf 7305577260705321746440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101239449) (lf 3326221)) (node (node (lf 18143888187405) (lf 864785697729937448) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021045) (lf 8707745985290935238668) (lf 139100906021045) (lf 139100906021045)) (lf 16040911075) (lf 3408231)) (node (node (lf 1351717) (lf 882803942382665736) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7305649328194964455450) (lf 1613893) (lf 1613893)) (lf 9372026984762097385646) (lf 17047249022))) (node (node (node (lf 11208351879) (lf 12886310976) (lf 11208351879) (lf 11208351879)) (node (lf 131404458762415) (lf 882803945067020336) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893165199) (lf 114362363281476) (lf 13893165199) (lf 13893165199)) (lf 16980599003)) (node (node (lf 14429708439) (lf 7084306414808068325404) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 8781532959386884407304) (lf 1564839) (lf 1564839)) (lf 137453652033690) (lf 3326241)) (node (node (lf 846763051944411276) (lf 7084387486198430908456) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298010295745849426076) (lf 87970459942926) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 131956832239816) (lf 3252619)) (node (node (lf 3154452519) (lf 1112477078286237708) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 8781713113267584204826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194321) (lf 1144021519011135528))) (node (node (node (lf 1269899) (lf 102266661453876) (lf 1269899) (lf 1269899)) (node (lf 1369155862660497448) (lf 13154312260) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 6107619411) (lf 16980549821)) (node (node (lf 10805780629) (lf 9371729701549977747484) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 5903624713299868942348) (lf 8120639529) (lf 8120639529)) (lf 1843361) (lf 3522871)) (node (node (lf 105014032031887) (lf 963865989312331822) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 129751902421006) (lf 17114325179) (lf 17114325179)) (lf 1126030764565946594) (lf 3383707)) (node (node (lf 10920724719606218145828) (lf 1071955127001006092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490512009) (lf 8707755003485306273824) (lf 13490512009) (lf 13490512009)) (lf 111830139851395718072385586) (lf 125357412778084))) (node (node (node (lf 927837190347636870) (lf 138551351017536) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 483379) (lf 5239505895649074839560) (lf 483379) (lf 483379)) (lf 134704470204565) (lf 17114603713)) (node (node (lf 87421711769747) (lf 1026906485001322524) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126003273486450842) (lf 8781370831999322030092) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15906676963) (lf 3342667)) (node (node (lf 10625756967207516225560) (lf 139649520484472) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575585) (lf 7674728321559367811092) (lf 12953575585) (lf 12953575585)) (lf 1957999) (lf 12886040640)) (node (node (lf 12416589993) (lf 806234503185203220) (lf 12416589993) (lf 12416589993)) (node (lf 1794253) (lf 7674728330355460833316) (lf 1794253) (lf 1794253)) (lf 8121131109) (lf 95667980976156)))) (node (node (node (node (lf 565257) (lf 10604183582) (lf 565257) (lf 565257)) (node (lf 1062946280693858444) (lf 16577200160) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 663631) (lf 129754184122416) (lf 663631) (lf 663631)) (lf 2023639)) (node (node (lf 954862087250813074) (lf 774706007795548188) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516153) (lf 6493992579054663139336) (lf 516153) (lf 516153)) (lf 123159665344664) (lf 3260687)) (node (node (lf 88521223397517) (lf 1135001675372658728) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138605) (lf 8781541968785162420236) (lf 106115557138605) (lf 106115557138605)) (lf 15503777959) (lf 3309933)) (node (node (lf 99517413499043) (lf 1112503466297262088) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878649893058) (lf 96767358402586) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 62129856946225) (lf 783712106397941788))) (node (node (node (lf 7305658333200028598407) (lf 15302230116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780697969049742) (lf 882808893070671932) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12396716473473078771784) (lf 8781713136357328388164) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 17114816699)) (node (node (lf 18143619751945) (lf 837764099160358940) (lf 18143619751945) (lf 18143619751945)) (node (lf 2023591) (lf 114358336749576) (lf 2023591) (lf 2023591)) (lf 8523620439) (lf 3195179)) (node (node (lf 2214846491) (lf 9371783751342576058408) (lf 2214846491) (lf 2214846491)) (node (lf 4362592287) (lf 7305649321597894688782) (lf 4362592287) (lf 4362592287)) (lf 131956832010408) (lf 3449251)) (node (node (lf 11745435815) (lf 1112485874379390988) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453701) (lf 7674584212968361459744) (lf 44535120453701) (lf 44535120453701)) (lf 16175177937) (lf 131954482970736))) (node (node (node (lf 94568470126730) (lf 138550545711156) (lf 94568470126730) (lf 94568470126730)) (node (lf 106114751783085) (lf 936857586157355078) (lf 106114751783085) (lf 106114751783085)) (lf 14698602707) (lf 2089087)) (node (node (lf 101715631349897) (lf 8265042150715703230492) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 81373255860236) (lf 12416622745) (lf 12416622745)) (lf 15369789603) (lf 3350935)) (node (node (lf 855771900802187406) (lf 954865387127341114) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1581121) (lf 7231844334202947633172) (lf 1581121) (lf 1581121)) (lf 1639378441600868458) (lf 10470121500)) (node (node (lf 92919941079177) (lf 806234502782550030) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 8781587015776552484896) (lf 114912455598217) (lf 114912455598217)) (lf 2007251) (lf 11543969816))) (node (node (node (lf 10403094675) (lf 131954818023496) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 6493884492663606050824) (lf 1466515) (lf 1466515)) (lf 14430134471) (lf 16175079617)) (node (node (lf 6862900449933387776138) (lf 1134992876326813724) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311931) (lf 8707601870102859120652) (lf 68723839311931) (lf 68723839311931)) (lf 16443613413) (lf 3260753)) (node (node (lf 123708011454623) (lf 8855464099248444571744) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 8707754996888236507156) (lf 106115557105825) (lf 106115557105825)) (lf 61030076833839) (lf 14228676692)) (node (node (lf 19998916654) (lf 1112497969544347668) (lf 19998916654) (lf 19998916654)) (node (lf 1794255) (lf 108862657576996) (lf 1794255) (lf 1794255)) (lf 8389566549) (lf 109961632350236))))) (node (node (node (node (node (lf 1204359) (lf 10469965852) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 1071955127537877012) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925339) (lf 130852890460196) (lf 1925339) (lf 1925339)) (lf 16980549813)) (node (node (lf 1220629) (lf 131955757547606) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 8707493781512778776584) (lf 103916265447589) (lf 103916265447589)) (lf 15101255893) (lf 138554573062336)) (node (node (lf 1286173) (lf 9297915704756752678942) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 8707655913298387664908) (lf 68723839311925) (lf 68723839311925)) (lf 15369543845) (lf 3318163)) (node (node (lf 1008911880453079196) (lf 806222407751811080) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953526433) (lf 8781713109969049321492) (lf 12953526433) (lf 12953526433)) (lf 140203907735727) (lf 15302418532))) (node (node (node (lf 565269) (lf 98967321215016) (lf 565269) (lf 565269)) (node (lf 3288719375) (lf 891811143516471332) (lf 3288719375) (lf 3288719375)) (node (lf 5302181903) (lf 108864268189756) (lf 5302181903) (lf 5302181903)) (lf 8523849851)) (node (node (lf 10268893331) (lf 8264852999531353325596) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 8781388844198808289288) (lf 1564857) (lf 1564857)) (lf 745555) (lf 3162395)) (node (node (lf 88521223348365) (lf 9297942731852075089960) (lf 88521223348365) (lf 88521223348365)) (node (lf 139100905971885) (lf 7231790287708884205582) (lf 139100905971885) (lf 139100905971885)) (lf 15504023753) (lf 3342703)) (node (node (lf 125906229502117) (lf 806222408020246540) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468220762757857351) (lf 108861986488346) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 16175194349) (lf 1026927927893983260))) (node (node (node (lf 92369178402950) (lf 98967723868206) (lf 92369178402950) (lf 92369178402950)) (node (lf 1071961176664227982) (lf 1071960077420576828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8855446076609906966728) (lf 129756331606096) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1711436586065756268)) (node (node (lf 84122774184073) (lf 94568469954588) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 6051171644292049518604) (lf 3825639465) (lf 3825639465)) (lf 8523571231) (lf 3211569)) (node (node (lf 2080563215) (lf 1134999473396580392) (lf 2080563215) (lf 2080563215)) (node (lf 8523341871) (lf 8707655914397899292686) (lf 8523341871) (lf 8523341871)) (lf 909419) (lf 3219847)) (node (node (lf 11745419399) (lf 891811141905858572) (lf 11745419399) (lf 11745419399)) (node (lf 1477224663142137864) (lf 96767761055776) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1974449) (lf 878307492533633076))) (node (node (node (lf 148439304486927) (lf 126456320278586) (lf 148439304486927) (lf 148439304486927)) (node (lf 132504104607917) (lf 16577593424) (lf 132504104607917) (lf 132504104607917)) (lf 1531287650685304852) (lf 140204578824383)) (node (node (lf 1269787) (lf 8265105201110486532124) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 6051252709085342334988) (lf 1531963) (lf 1531963)) (lf 59930162520133) (lf 3162439)) (node (node (lf 35736342749209) (lf 1080980470345105492) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238511067168) (lf 90169885884436) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 130307497500845) (lf 1409163)) (node (node (lf 101716705222821) (lf 12013649934) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399305) (lf 7305703376888051138596) (lf 14027399305) (lf 14027399305)) (lf 2056371) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 11544018974) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 12013748250) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432077) (lf 8707746005082144538672) (lf 14027432077) (lf 14027432077)) (lf 1135041811574325428)) (node (node (lf 99516071190675) (lf 139653010145376) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 8781289765007005958152) (lf 103915996881045) (lf 103915996881045)) (lf 15101255833) (lf 3178765)) (node (node (lf 15944730714125) (lf 783720904437121064) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 7305793435686459179020) (lf 106115557187757) (lf 106115557187757)) (lf 61029808365639) (lf 3391845)) (node (node (lf 15235063971) (lf 806234502379896840) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 87971265249306) (lf 1630403) (lf 1630403)) (lf 9372026984762366017710) (lf 1138808))) (node (node (node (lf 11208302727) (lf 11678351406) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 16577232932) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730831) (lf 130854501072956) (lf 16040730831) (lf 16040730831)) (lf 8523833403)) (node (node (lf 10671546515) (lf 774711505353768988) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 7305793433487435923464) (lf 1564851) (lf 1564851)) (lf 8255135771) (lf 3326235)) (node (node (lf 6936696433977169445004) (lf 810740299956912168) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9298023808194401697964) (lf 7231844330904412749838) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16175112361) (lf 3359091)) (node (node (lf 1026919682631049378) (lf 693631311851765772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 8707800036183045177370) (lf 127008023044231) (lf 127008023044231)) (lf 1974511) (lf 878297596123529256))) (node (node (node (lf 109962438312073) (lf 125356003328046) (lf 109962438312073) (lf 109962438312073)) (node (lf 62126769446959) (lf 1112503470323793988) (lf 62126769446959) (lf 62126769446959)) (lf 1080987069898670280) (lf 16980599021)) (node (node (lf 10268893321) (lf 7895990175650529263644) (lf 10268893321) (lf 10268893321)) (node (lf 4362543129) (lf 78074720927756) (lf 4362543129) (lf 4362543129)) (lf 193520556703776) (lf 3424565)) (node (node (lf 88521357582479) (lf 837765199745728558) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 8781532962685419290638) (lf 17114341567) (lf 17114341567)) (lf 16846266603) (lf 3441021)) (node (node (lf 1384489) (lf 12013633548) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8781532972581023940640) (lf 14027399367) (lf 14027399367)) (lf 958563) (lf 1135014321366990912))) (node (node (node (lf 96217938911367) (lf 139650460008506) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475564880040) (lf 15838666860) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 16443416773) (lf 17114833089)) (node (node (lf 10404369013426501156891) (lf 1008892086491807772) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 855787295844221082) (lf 7305631306099873546252) (lf 855787295844221082) (lf 855787295844221082)) (lf 13134568224772871192612) (lf 3162443)) (node (node (lf 53330676293657) (lf 131952939040880) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575613) (lf 7231970434992514236436) (lf 12953575613) (lf 12953575613)) (lf 8855504637150434525356) (lf 13087703092)) (node (node (lf 12416524453) (lf 1071955127135223822) (lf 12416524453) (lf 12416524453)) (node (lf 181426532859982) (lf 7231970443788607258660) (lf 181426532859982) (lf 181426532859982)) (lf 9224480056518695862450) (lf 86871887822876)))) (node (node (node (node (lf 106505) (lf 117658348077086) (lf 106505) (lf 106505)) (node (lf 130304812884109) (lf 891811143248035872) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027648652) (lf 8707755012281399296048) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 974935)) (node (node (lf 117110136316053) (lf 16107110512) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 81372987424776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14295834777) (lf 3162383)) (node (node (lf 33537319477269) (lf 954857690277511208) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399599773) (lf 8781532961585907662860) (lf 103916399599773) (lf 103916399599773)) (lf 15504007367) (lf 3424615)) (node (node (lf 55528894308389) (lf 891811141637423112) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 7674584209669826576410) (lf 55531042054213) (lf 55531042054213)) (lf 9372022478413690945710) (lf 878287699444989976))) (node (node (node (lf 13355835527) (lf 13423181896) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221903) (lf 12013928496) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 8707800059272789360708) (lf 16040714383) (lf 16040714383)) (lf 16980598971)) (node (node (lf 14429642887) (lf 8264898035527627112476) (lf 14429642887) (lf 14429642887)) (node (lf 1564823) (lf 108860778528776) (lf 1564823) (lf 1564823)) (lf 6510305367) (lf 3375401)) (node (node (lf 846764701413179532) (lf 7822257249148155150376) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564735) (lf 8707583856803861233678) (lf 1564735) (lf 1564735)) (lf 131956832239784) (lf 3375481)) (node (node (lf 6912548903) (lf 806234502648332300) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 6493992592248802672672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194289) (lf 109964250415176))) (node (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (node (lf 1369155863667154990) (lf 16577495108) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 14430150867) (lf 16980484285)) (node (node (lf 101715094446217) (lf 7379508363183486566428) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639513) (lf 6051198665889813790732) (lf 8120639513) (lf 8120639513)) (lf 15101206689) (lf 3359035)) (node (node (lf 7010483411371519295630) (lf 1026916384095633454) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 130851414065166) (lf 12819226783) (lf 12819226783)) (lf 1941613) (lf 3408255)) (node (node (lf 10920724715757726105608) (lf 806225706689396750) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512009) (lf 8781541979780278698016) (lf 13490512009) (lf 13490512009)) (lf 2023669) (lf 138551552344184))) (node (node (node (lf 927837191354310794) (lf 123158724870216) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1482931) (lf 5460866824533992112136) (lf 1482931) (lf 1482931)) (lf 1098995421161226388) (lf 16980517089)) (node (node (lf 102815008792731) (lf 9298185919634883772444) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 6493992581253686394892) (lf 1548349) (lf 1548349)) (lf 15369789637) (lf 3178833)) (node (node (lf 10625756967207516209176) (lf 8855446060660679245876) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557171377) (lf 107762072190996) (lf 106115557171377) (lf 106115557171377)) (lf 69826572574823) (lf 13087801408)) (node (node (lf 11879653513) (lf 882803943187972116) (lf 11879653513) (lf 11879653513)) (node (lf 1925325) (lf 107763145932836) (lf 1925325) (lf 1925325)) (lf 8121131093) (lf 98966515908636)))) (node (node (node (node (lf 172045) (lf 138549069316126) (lf 172045) (lf 172045)) (node (lf 1062952877965025420) (lf 1062947929088426016) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449747535) (lf 130853695766576) (lf 7449747535) (lf 7449747535)) (lf 206716307161204)) (node (node (lf 954862087519248530) (lf 6420178592157042720796) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 466983) (lf 6936714436824497684488) (lf 466983) (lf 466983)) (lf 117661972889752) (lf 3293455)) (node (node (lf 103914654638235) (lf 1144008874627416104) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 114358605185036) (lf 106115557138589) (lf 106115557138589)) (lf 131407143526599) (lf 3342701)) (node (node (lf 125906229436579) (lf 12013600776) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276696404162) (lf 103364428267546) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 62129856716849) (lf 878297595318222876))) (node (node (node (lf 1122313) (lf 16107536496) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410598) (lf 891816092325429308) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1513262256791076936) (lf 114362497499206) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16846250171)) (node (node (lf 31338296188937) (lf 954857689472204828) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023575) (lf 8707800026287440527368) (lf 2023575) (lf 2023575)) (lf 6510272543) (lf 3260715)) (node (node (lf 2214846487) (lf 864783495485456424) (lf 2214846487) (lf 2214846487)) (node (lf 8523358271) (lf 90169483231246) (lf 8523358271) (lf 8523358271)) (lf 131956697792680) (lf 3473785)) (node (node (lf 11342766215) (lf 846775145632071692) (lf 11342766215) (lf 11342766215)) (node (lf 40136939708425) (lf 90170691190816) (lf 40136939708425) (lf 40136939708425)) (lf 16175177905) (lf 13087637624))) (node (node (node (lf 112160656171146) (lf 105565599039546) (lf 112160656171146) (lf 112160656171146)) (node (lf 132503030849709) (lf 1112503470458011718) (lf 132503030849709) (lf 132503030849709)) (lf 14430134419) (lf 14093884496544902529086)) (node (node (lf 10805780617) (lf 9371846795140289593372) (lf 10805780617) (lf 10805780617)) (node (lf 12953526441) (lf 8707529812508821061644) (lf 12953526441) (lf 12953526441)) (lf 15504007331) (lf 3375425)) (node (node (lf 855771900802154638) (lf 1080966176693944378) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221944865) (lf 87970862596116) (lf 35738221944865) (lf 35738221944865)) (lf 1639378441399517284) (lf 13087506460)) (node (node (lf 11342766245) (lf 846775145766289422) (lf 11342766245) (lf 11342766245)) (node (lf 1646789) (lf 129753110380576) (lf 1646789) (lf 1646789)) (lf 2007219) (lf 98966247473176))) (node (node (node (lf 10403111059) (lf 13422755912) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 7231754255613330292744) (lf 33538661720085) (lf 33538661720085)) (lf 14430134423) (lf 139654890127584)) (node (node (lf 8043492070650799079562) (lf 1144000075715772444) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 8781388846397831544844) (lf 33539064504349) (lf 33539064504349)) (lf 15906676933) (lf 3293521)) (node (node (lf 106113677893785) (lf 1080987063925211232) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953559217) (lf 8781541973183208931348) (lf 12953559217) (lf 12953559217)) (lf 69826438291503) (lf 14362894422)) (node (node (lf 19999309870) (lf 936847138716516372) (lf 19999309870) (lf 19999309870)) (node (lf 1925327) (lf 8781541981979301953572) (lf 1925327) (lf 1925327)) (lf 8389566517) (lf 116558702215196))))) (node (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 806234503587856410) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478226382986) (lf 103365904662576) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16443547861)) (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 8781280757807751200776) (lf 103916265447573) (lf 103916265447573)) (lf 14430150857) (lf 3318163)) (node (node (lf 18143888236565) (lf 783720903766032414) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723839311901) (lf 8781442889593360089100) (lf 68723839311901) (lf 68723839311901)) (lf 130307497435301) (lf 3490145)) (node (node (lf 1008911880453079192) (lf 806225706286743560) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953460897) (lf 6493974574551758274586) (lf 12953460897) (lf 12953460897)) (lf 140203773452495) (lf 15436636262))) (node (node (node (lf 565285) (lf 102265856147496) (lf 565285) (lf 565285)) (node (lf 7449485359) (lf 936847139790258212) (lf 7449485359) (lf 7449485359)) (node (lf 909391) (lf 8781541995173441486908) (lf 909391) (lf 909391)) (lf 8389615707)) (node (node (lf 10671562903) (lf 8412426952121298173980) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 7674638242969750470664) (lf 1515687) (lf 1515687)) (lf 1007707) (lf 3195163)) (node (node (lf 103914654638229) (lf 6862999535715749363752) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100905971869) (lf 81373390077966) (lf 139100905971869) (lf 139100905971869)) (lf 15504023721) (lf 3441009)) (node (node (lf 810742502202319010) (lf 666609714087493644) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1468229558850879559) (lf 8707755000186771390490) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 16175194349) (lf 1035935127148740636))) (node (node (node (lf 109961364447366) (lf 102266258800686) (lf 109961364447366) (lf 109961364447366)) (node (lf 1450033) (lf 891820490371940420) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 130855843250256) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 14020088513050675347516)) (node (node (lf 10268893333) (lf 1135001674567352348) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 6493893502061884063756) (lf 3825639449) (lf 3825639449)) (lf 8523538463) (lf 3309873)) (node (node (lf 88521357615255) (lf 1144006672785539112) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575611) (lf 103363622961166) (lf 12953575611) (lf 12953575611)) (lf 1007723) (lf 3375485)) (node (node (lf 15503581351) (lf 891789700019830796) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 8707655924293503942688) (lf 13490512069) (lf 13490512069)) (lf 16174948529) (lf 107214464286772))) (node (node (node (lf 148439304617999) (lf 131953878499386) (lf 148439304617999) (lf 148439304617999)) (node (lf 8855301943827497320616) (lf 1062963873282097232) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14295916741) (lf 1148555360443678910)) (node (node (lf 32437673631771) (lf 963856090218020892) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124059) (lf 6493974566855176880140) (lf 4094124059) (lf 4094124059)) (lf 64328745918533) (lf 3211591)) (node (node (lf 53330676293663) (lf 116559776251988) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208974138999439392) (lf 7231916391796985692180) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 139104127393965) (lf 1597612)) (node (node (lf 97318121808009) (lf 9530433550) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399305) (lf 96768029491236) (lf 14027399305) (lf 14027399305)) (lf 1859795) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 95668115193886) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 806234503990509600) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 8781532981377116962864) (lf 15906480325) (lf 15906480325)) (lf 991351)) (node (node (lf 117108525670547) (lf 131956697071716) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 6051198663690790535176) (lf 134702322458773) (lf 134702322458773)) (lf 14430052505) (lf 3195149)) (node (node (lf 33537051025429) (lf 810742502201393192) (lf 33537051025429) (lf 33537051025429)) (node (lf 139101174472891) (lf 7674728317161321299980) (lf 139101174472891) (lf 139101174472891)) (lf 13208400242012121219110) (lf 3457381)) (node (node (lf 15235080355) (lf 806241099449761800) (lf 15235080355) (lf 15235080355)) (node (lf 1728707) (lf 6493992588950267789338) (lf 1728707) (lf 1728707)) (lf 8855513644349823500462) (lf 1597560))) (node (node (node (lf 13355786375) (lf 12081004596) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221927) (lf 1062947929356861476) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448463) (lf 108864805060676) (lf 14027448463) (lf 14027448463)) (lf 17114833147)) (node (node (lf 14429642899) (lf 6641584557038233780252) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 7674728314962298044424) (lf 1466535) (lf 1466535)) (lf 14698569883) (lf 3178785)) (node (node (lf 846764701413228692) (lf 9297969753449839362088) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9298023808194401697948) (lf 7305631307199385174030) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15369576617) (lf 3391859)) (node (node (lf 1026919682631073957) (lf 806229005090111500) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489772093634) (lf 8781587012478017601562) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16175194321) (lf 1080971124227833896))) (node (node (node (lf 1155211) (lf 131953073193006) (lf 1155211) (lf 1155211)) (node (lf 62126769446953) (lf 13153894451) (lf 62126769446953) (lf 62126769446953)) (lf 1080987069898653896) (lf 16980598973)) (node (node (lf 88520954912905) (lf 8264925057125391384604) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120705081) (lf 8707502790911056789516) (lf 8120705081) (lf 8120705081)) (lf 1843409) (lf 3522869)) (node (node (lf 105014166282383) (lf 900815594529030190) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 108861181181966) (lf 12819325103) (lf 12819325103)) (lf 16040943843) (lf 3539325)) (node (node (lf 26940786663433) (lf 16577036300) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399367) (lf 7674737335355692335136) (lf 14027399367) (lf 14027399367)) (lf 1007715) (lf 1026930679290298440))) (node (node (node (lf 783713206178758790) (lf 125357211287616) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564863656) (lf 16577822828) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14295802005) (lf 17114734817)) (node (node (lf 1270064576834273307) (lf 9371954881531346681884) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1126004373065261234) (lf 7674566187574735667212) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 13134604253569890156580) (lf 3195211)) (node (node (lf 10625756950164884652056) (lf 1135039059036438640) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691323553) (lf 103364025614356) (lf 106115691323553) (lf 106115691323553)) (lf 9298240007368015970476) (lf 12483387450)) (node (node (lf 11342749833) (lf 806229005626982420) (lf 11342749833) (lf 11342749833)) (node (lf 1695949) (lf 103365099356196) (lf 1695949) (lf 1695949)) (lf 2007157) (lf 92369446043676)))) (node (node (node (node (lf 172041) (lf 123155906297886) (lf 172041) (lf 172041)) (node (lf 846773498580074636) (lf 936847139521822752) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 8781541988576371720240) (lf 1695823) (lf 1695823)) (lf 2089207)) (node (node (lf 810733705035423890) (lf 138554572243056) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002839869819446395028) (lf 84671522357256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101141145) (lf 3211535)) (node (node (lf 33537319477261) (lf 963864889532268584) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021037) (lf 108861046964236) (lf 139100906021037) (lf 139100906021037)) (lf 16040911047) (lf 3178861)) (node (node (lf 95119098552483) (lf 1112497968739041288) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670172896167502018) (lf 90170288537626) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974385) (lf 756690508633669660))) (node (node (node (lf 13355901063) (lf 14228488276) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 16577331248) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 129755526299716) (lf 1712209) (lf 1712209)) (lf 17114816747)) (node (node (lf 7895918115861830975622) (lf 9297915703657241051164) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023615) (lf 8707754990291166740488) (lf 2023615) (lf 2023615)) (lf 8523620443) (lf 3457321)) (node (node (lf 1302559) (lf 837761897721184296) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 8781370833098833657870) (lf 4362592315) (lf 4362592315)) (lf 1080990369708572840) (lf 3408249)) (node (node (lf 6912598055) (lf 1112479277309526028) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 7231862355198526914592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507191877809) (lf 125357413204068))) (node (node (node (lf 17985404941) (lf 109963242962996) (lf 17985404941) (lf 17985404941)) (node (lf 1369155863667154984) (lf 1062957276212330564) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 14698586323) (lf 139104664527037)) (node (node (lf 10268876937) (lf 8264979100320919928860) (lf 10268876937) (lf 10268876937)) (node (lf 12953526453) (lf 6493920523659648335884) (lf 12953526453) (lf 12953526453)) (lf 6913040483) (lf 3440955)) (node (node (lf 720663361889681550) (lf 1135002775152721966) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 17114325167) (lf 8781713106670514438158) (lf 17114325167) (lf 17114325167)) (lf 68727060930661) (lf 3441023)) (node (node (lf 10920724719606218145800) (lf 806229005224329230) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399365) (lf 114359947362336) (lf 14027399365) (lf 14027399365)) (lf 2056437) (lf 85772107743256))) (node (node (node (lf 7600842271574514024582) (lf 125357748158536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1532083) (lf 5903588682303826657288) (lf 1532083) (lf 1532083)) (lf 1761367) (lf 16980517057)) (node (node (lf 120407194837147) (lf 9371972895929856196636) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026805) (lf 7305649320498383061004) (lf 35738222026805) (lf 35738222026805)) (lf 15369789605) (lf 3211601)) (node (node (lf 106113677910173) (lf 954865383637680186) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 8781532965983954173972) (lf 106115557171361) (lf 106115557171361)) (lf 62129856897071) (lf 13422911560)) (node (node (lf 12416524425) (lf 1112496870032703508) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 8781532974780047196196) (lf 1679499) (lf 1679499)) (lf 8121131061) (lf 102265050841116)))) (node (node (node (node (lf 303117) (lf 139648580960286) (lf 303117) (lf 303117)) (node (lf 1062952877763625100) (lf 806241101328810020) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465167) (lf 8781713125362212110384) (lf 5436465167) (lf 5436465167)) (lf 1693419988264583224)) (node (node (lf 954862087519273109) (lf 7379409283991684235292) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 516135) (lf 7305649318299359805448) (lf 516135) (lf 516135)) (lf 123159665246360) (lf 3326223)) (node (node (lf 86322065875085) (lf 6641611585233067819048) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472885) (lf 129751768203276) (lf 139101174472885) (lf 139101174472885)) (lf 131407143297191) (lf 3211631)) (node (node (lf 99517413531813) (lf 16577003528) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839618) (lf 7305793443383040573466) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129722499121) (lf 878300893853155356))) (node (node (node (lf 40134926082057) (lf 1409144) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071953480082833550) (lf 12617932860) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1513271052884099144) (lf 129755660517446) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16846119099)) (node (node (lf 10330428896601853558792) (lf 1008900885000749084) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653869361316282518) (lf 129751499767816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8523620383) (lf 3309867)) (node (node (lf 2214846479) (lf 9298023796645367906344) (lf 2214846479) (lf 2214846479)) (node (lf 4228341807) (lf 8781388847497343172622) (lf 4228341807) (lf 4228341807)) (lf 1925227) (lf 3506553)) (node (node (lf 15503532199) (lf 882803942651101196) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453641) (lf 8707601881097975398432) (lf 44535120453641) (lf 44535120453641)) (lf 16175177937) (lf 138551552737404))) (node (node (node (lf 112161729912970) (lf 116560715481146) (lf 112161729912970) (lf 112161729912970)) (node (lf 106114751783081) (lf 13289021510) (lf 106114751783081) (lf 106114751783081)) (lf 14698569875) (lf 17114816751)) (node (node (lf 12416458905) (lf 8265096193911231774748) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 8781316788803793485836) (lf 12953526425) (lf 12953526425)) (lf 15772442787) (lf 3440961)) (node (node (lf 1318945) (lf 102266125090874) (lf 1318945) (lf 1318945)) (node (lf 11806208975238779568176) (lf 8707583860102396117012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104127639725) (lf 13087522846)) (node (node (lf 97318121824393) (lf 882803942785318926) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490495625) (lf 130852622024736) (lf 13490495625) (lf 13490495625)) (lf 2056439) (lf 102264782405656))) (node (node (node (lf 14161207443) (lf 139651399532616) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 7305541231908302716936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14430036119) (lf 139654890127552)) (node (node (lf 8043618172539944263818) (lf 9372080982320913285148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 7231916387398939181068) (lf 68723570860085) (lf 68723570860085)) (lf 15906676901) (lf 3342673)) (node (node (lf 123708011454617) (lf 630578718045208584) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953559201) (lf 114359142055956) (lf 12953559201) (lf 12953559201)) (lf 110621361578709332567834702) (lf 15033524320)) (node (node (lf 163834346553390) (lf 12013699092) (lf 163834346553390) (lf 163834346553390)) (node (lf 1695883) (lf 114360215797796) (lf 1695883) (lf 1695883)) (lf 7852433461) (lf 117658213859356))))) (node (node (node (node (node (lf 1597575) (lf 139648446742556) (lf 1597575) (lf 1597575)) (node (lf 103915728511117) (lf 846775146571595802) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432133) (lf 7305793455477668479024) (lf 14027432133) (lf 14027432133)) (lf 16443547829)) (node (node (lf 46732801155093) (lf 125359358771296) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 7305550239107557474312) (lf 101716973625493) (lf 101716973625493)) (lf 14430150809) (lf 3547567)) (node (node (lf 18143888236557) (lf 1080958479173025822) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810909) (lf 7305757406889440149516) (lf 68723570810909) (lf 68723570810909)) (lf 9003074083391570215076) (lf 3514795)) (node (node (lf 1008911880453062808) (lf 806229004821676040) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7121298999747529801888) (lf 6936696432321592819738) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 140203773452463) (lf 16107266160))) (node (node (node (lf 9597689991) (lf 105564391079976) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 1112503468176310308) (lf 61026184060943) (lf 61026184060943)) (node (lf 647183) (lf 114361826410556) (lf 647183) (lf 647183)) (lf 8389615675)) (node (node (lf 10268893319) (lf 711654511084814364) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 96766150443016) (lf 1515671) (lf 1515671)) (lf 745499) (lf 3277083)) (node (node (lf 103914654638221) (lf 7084360464600666636328) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 84671925010446) (lf 139100905906333) (lf 139100905906333)) (lf 16175128745) (lf 3457393)) (node (node (lf 1026915284316102818) (lf 806225706555179020) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1468229559387799623) (lf 8781541976481743814682) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 132507192107217) (lf 85771236081692))) (node (node (node (lf 109962438189190) (lf 105564793733166) (lf 109962438189190) (lf 109962438189190)) (node (lf 35737416622121) (lf 1112497972765573188) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080978823360118984) (lf 8781713142954398154832) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1711436586065756220)) (node (node (lf 88520954929289) (lf 1144008873822109724) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639541) (lf 7231763265011608305676) (lf 8120639541) (lf 8120639541)) (lf 1843297) (lf 3326257)) (node (node (lf 88521357615247) (lf 9372080988917983051816) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575599) (lf 7305793436785970806798) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3391869)) (node (node (lf 15503515783) (lf 1112497969007476748) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 103364830920736) (lf 13490512069) (lf 13490512069)) (lf 16174948529) (lf 878307492936286266))) (node (node (node (lf 1216014783430770703) (lf 12483231802) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080961229026328744) (lf 1112519963803762768) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14295916693) (lf 17114833137)) (node (node (lf 1270046982769180699) (lf 9371909845535072895004) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 94905178124558541550665754) (lf 6936696424625011425292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 59930162274341) (lf 3227975)) (node (node (lf 35736342732825) (lf 1144030865128407124) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421873) (lf 7305703368091958116372) (lf 106115691421873) (lf 106115691421873)) (lf 9298240007368016167116) (lf 13087653934)) (node (node (lf 11879653541) (lf 16577052686) (lf 11879653541) (lf 11879653541)) (node (lf 1646729) (lf 8707655926492527198244) (lf 1646729) (lf 1646729)) (lf 1859763) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 98966650126366) (lf 1597603) (lf 1597603)) (node (lf 130304812884133) (lf 882803943993278496) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 7674737344151785357360) (lf 13758931085) (lf 13758931085)) (lf 1040503)) (node (node (lf 99516339658901) (lf 138553766936676) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 7231790284410349322248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101239497) (lf 3293453)) (node (node (lf 33537051025421) (lf 837764099965665320) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399665325) (lf 107761535320076) (lf 103916399665325) (lf 103916399665325)) (lf 13208400238163494748198) (lf 3359079)) (node (node (lf 1017911383462019235) (lf 846775145363636232) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 7231862351899992031258) (lf 1859779) (lf 1859779)) (lf 9372026984762365821102) (lf 16913031292))) (node (node (node (lf 10134610055) (lf 12483657786) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155279) (lf 1071955128611618852) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714439) (lf 8781541999571487998020) (lf 16040714439) (lf 16040714439)) (lf 16980599019)) (node (node (lf 10671546503) (lf 6862945485923151052828) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 107761266884616) (lf 1466519) (lf 1466519)) (lf 16846119067) (lf 3277089)) (node (node (lf 846764701413228684) (lf 9371756729744811786280) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808194401632412) (lf 7674566188674247294990) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16174882985) (lf 3473779)) (node (node (lf 1368103) (lf 693631316415168524) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 129752707727386) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16175194289) (lf 1135014319756378152))) (node (node (node (lf 1171595) (lf 11677925422) (lf 1171595) (lf 1171595)) (node (lf 11216124835161333678120) (lf 13154803780) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 5839167571) (lf 16980549869)) (node (node (lf 101715631349909) (lf 9297942725255005323292) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825541145) (lf 8781289767206029213708) (lf 3825541145) (lf 3825541145)) (lf 15101206689) (lf 3359031)) (node (node (lf 87421577519247) (lf 954858790057574446) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 114358739402766) (lf 12819325087) (lf 12819325087)) (lf 16846282987) (lf 3359103)) (node (node (lf 26940786647049) (lf 1112518859728715788) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646791) (lf 108862389141536) (lf 1646791) (lf 1646791)) (lf 1007699) (lf 1135023667417153620))) (node (node (node (lf 927828394254614662) (lf 131954281152576) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 434227) (lf 15973376110) (lf 434227) (lf 434227)) (lf 16443416725) (lf 17114734785)) (node (node (lf 1270064576834289691) (lf 8855464061865049227292) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9224227824150620029082) (lf 87970325725196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13134604257418382180388) (lf 3260747)) (node (node (lf 10625756967207516225564) (lf 1144046258291196016) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575601) (lf 7305793440084505690132) (lf 12953575601) (lf 12953575601)) (lf 9298240007367613317292) (lf 13087752250)) (node (node (lf 101716705222793) (lf 806232304161914900) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679555) (lf 7305793448880598712356) (lf 1679555) (lf 1679555)) (lf 8389599349) (lf 11544002588)))) (node (node (node (node (lf 303113) (lf 125354929586206) (lf 303113) (lf 303113)) (node (lf 1062952877965025444) (lf 12013797408) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465223) (lf 114361021104176) (lf 5436465223) (lf 5436465223)) (lf 2023655)) (node (node (lf 954848893111279762) (lf 16912449656) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9002857884217955877012) (lf 87970057289736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 123159665344712) (lf 3244303)) (node (node (lf 33537050976269) (lf 1080958479844114472) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 8707754992490189996044) (lf 139100906021021) (lf 139100906021021)) (lf 16040911015) (lf 3195245)) (node (node (lf 99517145063587) (lf 936847137911209992) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284611965122) (lf 7305703371390492999706) (lf 954875284611965122) (lf 954875284611965122)) (lf 62129856946257) (lf 878294296783290396))) (node (node (node (lf 13356032135) (lf 15033794656) (lf 13356032135) (lf 13356032135)) (node (lf 131404458745999) (lf 1112519961656279088) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192777) (lf 130855037943876) (lf 62128917192777) (lf 62128917192777)) (lf 17114816731)) (node (node (lf 1253401) (lf 783720903631814684) (lf 1253401) (lf 1253401)) (node (lf 1368215) (lf 8781541966586139164680) (lf 1368215) (lf 1368215)) (lf 6510305311) (lf 3162411)) (node (node (lf 18144022454287) (lf 9297996775047603634216) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 7231862345302922264590) (lf 4362592303) (lf 4362592303)) (lf 126459139653800) (lf 3424633)) (node (node (lf 11342766243) (lf 806241099718197260) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 7305649331493499338784) (lf 1646665) (lf 1646665)) (lf 1974509) (lf 131952939196528))) (node (node (node (lf 112711552966797) (lf 131953475846196) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524526761) (lf 1071964475467087940) (lf 97318524526761) (lf 97318524526761)) (lf 14295916691) (lf 1139548161054703804)) (node (node (lf 12416393365) (lf 9297996768450533867548) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 7231790286609372577804) (lf 12416622761) (lf 12416622761)) (lf 15504023779) (lf 3522875)) (node (node (lf 855771900802187414) (lf 1144009974407479342) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114325151) (lf 84672327663636) (lf 17114325151) (lf 17114325151)) (lf 1639371844329750628) (lf 13087473688)) (node (node (lf 97318121824421) (lf 806232303759261710) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399365) (lf 8707800039481580060704) (lf 14027399365) (lf 14027399365)) (lf 2007267) (lf 92369177608216))) (node (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 6051162634893771505672) (lf 1466531) (lf 1466531)) (lf 12618104419007622332438) (lf 16980385985)) (node (node (lf 102815008776339) (lf 9298239962830412316700) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026781) (lf 90169349013516) (lf 35738222026781) (lf 35738222026781)) (lf 130307497681061) (lf 3244369)) (node (node (lf 106113677910169) (lf 8855446071655795523656) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559225) (lf 108861583835156) (lf 12953559225) (lf 12953559225)) (lf 69826572574767) (lf 13423370312)) (node (node (lf 6789194545579406164104) (lf 891811142442729492) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695939) (lf 7674737337554715590692) (lf 1695939) (lf 1695939)) (lf 8389566565) (lf 105563585773596)))) (node (node (node (node (lf 565261) (lf 11544100904) (lf 565261) (lf 565261)) (node (lf 8707709976289488437388) (lf 846775147242684452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647239) (lf 7305793462074738245692) (lf 647239) (lf 647239)) (lf 206716307161144)) (node (node (lf 2080579607) (lf 7822131141761518780444) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123072213014) (lf 7674584199774221926408) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 123159531028632) (lf 3375385)) (node (node (lf 103914386186389) (lf 6862972514117985091624) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557073053) (lf 130851279847436) (lf 106115557073053) (lf 106115557073053)) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 125905692598437) (lf 1062947927477813256) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 107762474844186) (lf 1630279) (lf 1630279)) (lf 1657386792662171728) (lf 954848892238331932))) (node (node (node (lf 92919001325703) (lf 16912842876) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731410574) (lf 16577429564) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1513271053890756686) (lf 130855172161606) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9372081034554964132026)) (node (node (lf 10330428900450345598984) (lf 1026915283510263836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 130851011411976) (lf 1515577) (lf 1515577)) (lf 8523571287) (lf 3326251)) (node (node (lf 2080595991) (lf 9371810772940340330536) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 7231916388498450808846) (lf 4228341791) (lf 4228341791)) (lf 7449976939) (lf 3539321)) (node (node (lf 11745419427) (lf 1112496869495832588) (lf 11745419427) (lf 11745419427)) (node (lf 44535120437257) (lf 8781388857392947822624) (lf 44535120437257) (lf 44535120437257)) (lf 16175177905) (lf 837765197531136046))) (node (node (node (lf 918828892453707914) (lf 123157785346106) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607919) (lf 1062958375723958342) (lf 132504104607919) (lf 132504104607919)) (lf 8043744303020015894674) (lf 17114816703)) (node (node (lf 12416393353) (lf 8412670146501176623132) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 7305604284502109274124) (lf 12416524441) (lf 12416524441)) (lf 8634112179769926238370) (lf 3522881)) (node (node (lf 35736342749213) (lf 1144016571477246010) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806208975238779568160) (lf 7231862348601457147924) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104396091565) (lf 11275427880)) (node (node (lf 11879653543) (lf 891811142040076302) (lf 11879653543) (lf 11879653543)) (node (lf 13490495625) (lf 8781713116566119088160) (lf 13490495625) (lf 13490495625)) (lf 2023651) (lf 109961363914776))) (node (node (node (lf 14161240211) (lf 138552693194836) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 7674476113383164837896) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 118211661586583) (lf 139654889996480)) (node (node (lf 8043618171440365453450) (lf 6641584558137745408030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 7305703363693911605260) (lf 68723570860061) (lf 68723570860061)) (lf 16443547845) (lf 3391829)) (node (node (lf 864779649745649816) (lf 806221308240166920) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 129752305074196) (lf 106115288670369) (lf 106115288670369)) (lf 110620845065368920025317422) (lf 15033983072)) (node (node (lf 19999309882) (lf 1062947928283119636) (lf 19999309882) (lf 19999309882)) (node (lf 1794243) (lf 8781587017975575740452) (lf 1794243) (lf 1794243)) (lf 16980549861) (lf 123155772080156))))))
set_option maxRecDepth 524288 in
private def p23185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183430e44778c2611da13ec60f0cb509be137827c850309bc1404707866a313a370c2751a111b662178ce28daf1b8436b46bf8db21afa355c6d90d551a7636c869c8ddb1d0c37646e98e0e1ba2386c7290e191cb63a4872c8e171d243a346ef8e921c2a373c7310dcd1bae3a086ea8ba31cbc2e843eb8dde0faa376c6ed07d51bae37583ea9ac7046402d83f101f53586211806499af0e2466b4cdb809a336a66ac34319a903f602880fc81f3014407c40ff80a203fa080c05102010ed61c583b4875b0e2c1d6406d809e01b262fc04f18bd01d602780748ccb185433240fb80a203ea22fc38d08bd017e026805e80b3013402c439787120e5a040c27901010a4e139829298af185c62b451f8c2e147a1d9c38b07650ebe1c583ae89bf0e3c26f439587120e521cec38907390e6e1c4839a831f09dc0c7406f809e01ba02ec04d00b9120630c848080e310cc0384c5d871231726afc3d1008935762e186809ab710bc2024d598282018a390c22b05791c0e38187209aaf13cc27f85ea9a9b0f9c6a64d538052354a6aac23104d5354e01582bc9aa314fc2c04d4f877a10f26a6c0db1a9707cc0254d4983d60af2038c04f006208d40384d13883e344a6a3c5ff0cad351616b80949a87053c15e4d4187ce011269fc1f505791b4634286a8853f0a7c37086d08d4b1d0c3524d3d8eaa34ee39b861a9a730e2420383969a6f2c245e3810717351a363a1868c9a6b28f451f82bc87330e241cc4d3387ca112a698c027008534be33082370b1d34a61a48d2902b50bbe13a834f05dd34b6696811502122b82696caef021e2e2a695c27505dd34a615383868b63107c2d847398a0606a2389c7390e251b1e36c86c69a2316ac6884d2788a617aa396c72d0ba1349608e80790135348e00281a69a4319e446047178e2e1d0c37a45b19a2613346898425187e16c468fc3e1089534760dc823a85db09d41764d1b8b5619ea68cc02718fd345e013804682e705cc68ac6fd0d631b643584d13883230ea039c04f00e505be1ad816e8d771aec35380ea9a2333a434141fd85f207f2687c21b034d34361c483dd0731342e111882a9a1318cc1764d07871e17aa682c93705ea24b216ec2dd070d340e14380989a031af438a4cff819a011238fc5ab0cba163a357c71f0d5d1ade35b87410d8133f60848ba299ef013467b4cfb8712103c281839899f3013c67bc02700dd33d608a805499e71b1437d46a78e3e1a9a678c64d0ca217aa677c1c5047533b6236809699d716ac3414ce986e20e0c15e4ce787de0fd4672c27904ee0042671c515078e0ec2670c6830b0619fa362c7030d89337e0fa80d3009133760a5814d05791c66381871899b7103c02f4cd980f2004266bc3dd07353356311860f0aee196a669c273011e0b6414942eb84ea0baa659c4d10d05072628b81c88de31bc41f546918d221b6437e42eb869e0baa222c3e108891d3e659874e99a31a54667c7430e2d33360f681a485cf09c407282e6999709c417347518ea21d3a664c4a7028203a2663c5ad0885331637387310d2d1b7e36f86e10e99330e06a80448d971ce43654cc1810e09fa369c7510da51efe19a83370f7d187e306861e997f0d4c11c4cbd80a20c4618882f099730d1c65c4cbb89e217aa0acc15904fd32e60dc825d047132de06d8044994f09bc2fa860d058e329a395c0d101291b361aa858c8d431a8439546878d0e1b3213fc26f04fd1bfe3a486fe95db2bac57483b915d91a8604186a100a20134088810515c132d6139831d05aa180c1494cb38ea21cca657c2d10c1a32ba0eaccad03a91ad639486b499631b7439bc7390e6d0a5e13982968e03014413a8700995f075430e8cad8d6a1ca439d4cab84e60b541494ca98abe086a653c61d04fa0566364873482ab05541598158993b1a1c36f472b80a2013464e8b568d4301440268aef16b6042c5c540bf8d4202fa380c34505d51a26344872b0ba11a7e380869e8d931d2436446cf8d121b3c14f470f8ea21c3a350c6a10e721b72393c7290e4d32962f182bc9947181c14a4ca181b6012264fc3b91325327656c8c9b820e2d6a64cc2750c2a18e42f5429184e60a4214ac2730529325e06a8048992b0f9c02346b38e1e1d443594a7f8a821562380c7510e0108fe53f8a7b077229f211ec23d056208fa649c1890391324613a82ed0bba0af2147c273051d22c6458892705f624c2178c2750c660bc2647c27505d5323630086569917048c02d4c898122016e026805a990f0e041b782bc990b0134108841100b90ec61c583b099070134207805c9903080c02e4c7f809e01c2630c04f00de01c4023804501620d4c16f8c608d7b1d0435b41bf838206fc2c646858d0a1af263ec547080931ee06680948d731d0c35c4c79844e0192632cc650d7131de21585ad088d31d62a1822503f531ce0f980468dc71d043714c718b32155a637c5410aad090e1a3824298db07b40234c6b8812169c634c42b088d1a4e3a08692818f031c15e46a38e821a8a633c6a518cb1d0c34a444d8e321c0c347444b88960fb42264c638bf2191a382c7070e09318630b81bd0579317e219807498bb103c1cc4c5b867205941b14c598c2a161c62bc1c50a3d315624080a9093d314e26a84e898a307c40ef82bc989f0b0417a835c989b13542864c4b832a004230dc60d0c35) (q (ReplayFast.packedGroup 6 0x13247634f0388460e8a780c7d50fe6021c3fd4eff883a10ea77ec5f30c253bee41b843710653be60198c548147029c05180109def10740324ef58b5614ea779c27304f2026a778c019002e2882777c6f308791a8e3518cc88df31a9c37c4eaf8b4a3aba776c0ad00211d4e3118ebf0c8e1c2c3a94eeb883a019a034c42300d13ba62fa8e5e8d0f1a1c3a647258e6e1c92773c6d30e893b961f3849c9dc7105c21e4ee18c2e18542c44edf806a0ec2748c59d1d6116c612985b10d8a3a4273ec09d012e09cc73e4cc78856331a76ec53f08361baa76dc59d087d3b661a9823a9daf041c02a40af815e02940224ed5808a011c0dc8e409da70df40c34ed18822016a348c691087d3b3e2a081fe8d57129c3554d919b223462728c4111ca13b362198d1883a706cc0e9456f8be2186a2b4c56907e615ba01ec03d195d18be317863108093b2e1e28e2686870d0c13e4237846e3b260a680729d8f0ee421d4ec58bea184a761c62b19953b06019843118fd3afe311827c998317e4165830319813af63008c8d081a11ca75dc33b06bd3ae619c835e864b0c9466942ef81e60bba75bc2cd0c2632c41af4eb589a21262759c59d0e613ac620e843d1d2a0192757c5470ad9110e20484429cff05042538e7f00c53ab637b87309d5706d40fd4e579cae35ba754c48908bd3a9e201856a9d4b184c658835c9d47132421d4ea181ba032415e4dff8ade15ac3178dfe9d3f079c102826c9d3b13ec6df4e9b89760e8a74cc385030d3a5e1c2826c9b4f369c3794e958d3a1bf2749c6eb0de51bde37386f69d231bec21e4e8f8d261b02745c4291d1635ea744c4271d113a363498c789d171a1434d8e89827a019a743c00300913a1615382a302b53a0e05780389d03151c2c74e7f8d3a1bc2736c6071cd939f603b82bc9cf70fac0764e7981aa3502695c6331a5539de2708c5c9b1f14fc6c78e468d5715043554df5884237d273ac40f1c4939ce21180629ce311f41d74e6f87ce012a736c1a3052137761ef8ddc9c4b0f6c7124e4b88da392a735ccf706a63462734c22700cd399e1118e658a8207ea706c0ff1c1a03ea731c1ed035139861e88743886200b41d88743075d39160168e449cbf0b1c3094e5d8452358272dc2b7047539661e78c4e9caf0d3c07f4e558d2a1a946644e538e161912728c20b00b9393e6bd8c651ac1393609b80629c970f141cb4e498382136c0c74e4789ce31c2722c3d3189d390e15e80d31a6131c629f8c709a7f078469f4e4181be032c15e472180de1c8463f4e3f85b20a4a71ec235046e0af2390c3530e4138ee03c80fe9c73101407f863b05d938de1cb839909e636f20cdc19b002138d60e5853a9a070a8c0ab40e98272129c07440d781ae340a719c23700e538c628f85329c5f150c0fd4e2d886601ba6e0c40d1b81350e0a88d429c571a2c714c6931c25389e2068e2588da0e5a711c0d31aa5388600281a89c3f163c2908592818b035c06282bc9c3b31940334e078716381a70dce0b02da1abe35786989c3300dc15e4e178d1638563498e0b884e382a709c4231c15384628485369c1f08a40334e0d869e1b826e0c5051b81382e09e8062989f10bc6274e098822084402f4e078a8e356a702c4110416017a6eec40d1bb9380e213814100cd380604a8609012d33e6219807119ba33e26b6c4331ad937fe2a485ea9bfb025404b8609052137ee0858cc89bf30e9411085090b1935ee2a18d7a9bef0e2420684049beb150c3764def881a37ba067c547085e168c0674d59884e35626f9c18b0a26137a6f8c00b034d37be28283989bdb0e946628d609bd703740c34de9895a17aa6f3c34d0dc137062a382051b8137962198cf69bc70f740224de1804e0f7c65b4ddf8c9e17aa6eec4fb0731376e27d8dd987b631726ebc20b190537561e383989ba714141ce4dd189a2373e34186810c5a19921a8c3510c72199265dc4f91975373638685d09a1310a46844dcb87da0fec2b54dc989f637126e3c06f005e0af26e2c46d0739370e1ed83989b8316a42b54c79885231e21f5c6a707d536fe2a385a30ad51aae37886ab01d136f6232846b0bd5031e06c80c69b7716ec27e856a9b3311b46cc4db9881e36de1e38503073136d610180589b6707b40214db188ae02026d7c3c9005a01126d6c4d1093d36ae15e8da9815602bc0084da78d26018a6d2c0691b4731940fd4da18c0a11ca6cfc0030089367628a83ac9b3718dc2f54d9987ba0e5a6cbc02d0021365624383ae9b2715043764d9187da016a6c7c6eb0e2936360fd8d8b8d7e1bc26c4c3851b0f170c1018d8583ce09b26c1c40f00b53606332867c9acb062c6b24d7f89a212726bec72d0e2135ee11481fa9af3142423a83a69aef10c40198075844201d26bac189002135ce1c285b304d535c61ef804a9adf01e407d4d6d846631fa6b5cc5104d535a621780cf8a2a1632060c0c1019e0af26b3c42f075d359627a851109bd353e1198d2f886601ca684c22900c91b7e36f864699c710c40198074993718e41a882ec9903089c6b04c618a7e089c2c04c55879e0ec2627c51507613136218803300dd1d261118d608e8f088c0324743804e31823a0c61918a91cc620b8d4e8e5f10cc6974445899a111238fc54f0e3d1ca60858c9a8cb70134640461d8c223132287c6110a1d1436308850c8c27) (ReplayFast.packedGroup 6 0xfac52f8d1719ca07b4511850709ce1e0a1f5c027009e0e2c67241399e6204e41f5874295db0834145812906611d0e61d83bb15710fae09c83b70e86345c76a8f2303da10541f6843300ba009c73c89c5188600945ff8b9317720fac5b046b38a821aca3a1c13916351cb60f085170a711be60ed8d488d6734047f8413987720efc79881391565074e2ce82251fee3c9c1288f591e5a1acc0e941399e621cb41db8f2307da017421984151daa040c68b81ed004e0ee473c89c50272304c60a8bc116ce2e5c1f5c53f07d504e61dc813917a231045bc8ba50992166c37c80e882730ee42ce813915d91aae7ea86f282730ee47fc8bb70e8604e43554aed96f62f4c5d38fa51e5d271609082168e5b0ee479883b707222bb458b8aff0b3a3cbc379872d15be15047eb472d95fe167479786fb0d8a1bd4264872c9383009c71980488e5b333c20c8aff0b3a27144e080270a823c9c3768ff109ca138c25184a515ea1cb40f687110092400458c84331c6540061128ff71e5a0942719c1ed004e38cc11a8c938a2e324a719c0df1c82350c7194ff9844a3fe2680cd0103f50fae25383eb01d13ffe66786c29ffb042473d4ffb80f2047404b411f80f2047c04a4f3188620edc01983b10a323cc476c4ff99c5e34047234ff7844a14fc2cc84250afe3fd638e8ff38d7231d27f8c4e70aad3b666268ed91d813fbe2648f269fdb333c7234feb844a15fa7f4c15701e2004207bc34f01ee055a7f3c11d1f0d3c967928f2e9fcb013c0138ce484d308bc039834904d11ca63948fe502222e2a7f2c72916ad3f8e139827703553f2e0998fcb025d1c8601887209fc300cc626814b0e413f7e30b861900660ed21bfc2050b7613f40f38fc5035a09cc1bf4f37978e045c5ad437f9b963cdc115822f1b8e07c61bf81f104d93cde63f807304ce00bc79b4d31819a34c27eec41b082e2f4a7edc61707693f6621083a29faf10647eac4a70dd53f4e2dd8f1e81d7129c09c80ea972309e413a80fe8e8728141db83b90e862e427e8c06f029e1c827e7c3b908793b8e1dc8ee283d307a40214fcd80f2047c145809a9bd312bc6f44cff804e33fa797c4c91e5d1a4626484190d213f2e03c81009f93181c1484dc799ba371a7e3c61901620af27e2c6170a653f0e2c7866b04c93f060618d309ee70a2c0d64e7f884e39fa71bc3db1c6d058e1268f72817f058c05f4e1d84523872630c59918c117c62f886129d3f16ec74f4dbb840a36ea7d6c4111f593dae21183a49d870d047614237886608da6b2c31d1ed50e76207839c864b180c192454d8a9a35927dfc54303fd1be637c843e9f77150c7dd4e8b84523a2a7dec3e70a753eee13881fe9f730d1c1204e9b80c63a6c77f4fb78b3215fa2dec1ed0095112e2de844a8d9b1b342c44fb5881e196a7d9c3c907313ec62078d0c9f5f105c1de83a49f5b084c02e4fab8252016a707c41d0d26383a7d4ce41009132de0138cb698e70f7c6394ed5804e016c6c883ed1da93e9e7cb8fa58df203a27d1c21719053e8639b86d49f3f1bcc34987469f3b364c37a4f9b811600427ccc0331cb13e5e20c8ea29f2b128c344c6890e8a191a683c38d1a0d3e4e112884881d304140744f9187b633ea7c7cf250e6117462e8870d09d93e3620d8597087931a62da8c689f1710341e2839589f60e526e9c40d1ba53e261e483969c371ae47324de7884e018a2c8c4cf0895162e09e8e1a862b0c546f343fb8b220fec2c54f8780f203e26bac38b006e35d25c3c141170d3e16028804d1a6f34b469b4f838c12024c71f4131811e04c27c0c1b50aea18727bfc5f11efb0b443094f7b85a2187a7bcc6dd0e6e187a7bbc2cd0c3d34ee69d874a9eeb189c32340bf813e0b2c05f8eb89cbf17d472f4f7385923dc62fa8ea49edf17bc3094f6d8bf609fa7b5c2d51ed3180c148412b811e04aa7b3c34d0b1d397e6588e5e9ecb1af40fc4f638c263d86323870b0e6938762148e1d1af53cf62148f3c9d6f17bc75b4f5f85ae181c0d08294989f0f346274df9884637e2098c051009a04c27aec77f0efa00426b1c1470232358c02d800307da01ba7adc047015e34fa747c2df0579019e0338e8f04a53d6612882c904a53d5e22984809eab011429780429ea7076c28c8c929e9b31e41138f4c9ea31d1c777c6931ddd3d3e3a38f4d9d1e09427a5c40b19153d26106805c9e8f083402f4441899211027a2c2d9051d3cf679e80649e8700b40234f4184663b02749ce9308713cfe06a804a9e7b1a6c38185809e7715fc391c6bf0e453ce601683b09e6f053462846a98d521a140ff4145824e081c02c40fb80f6051407d4f3585ae0a3a799c12700b13cc60198c4e9e5f106421f4ea787e23a9a14fc271067e0a7a796c1b30a1f13542874f2b8836165c21f4dbf89fa10441088dbe9bf31a4c3718df900c939ee2a082e51cf53ca6208821300bd09561ad82549e4f16742a0843f1e4b1c5c2ab4f23804e346476ace6b1da93aae755861c9e4313342254f1f89fa15a222fc07f08bd3c7632985689e370dcc0f1826c9e33102c02d4e19806a386278bc40f072d3c56351868a9e27035424f4f118e82125a787c1d1195a184a762c2810d923b12786c44f08c53b1639a8ec49ab70e2c6ad4f0b806610c41d74d9d885e3672784c3bf08753c1e20d859b0879002e00581a89e0b))) (q (ReplayFast.packedGroup 6 0xfbc2244e6180660eba72dc5c11e4138ee30786110af911be2e0853a823f0a2c08f428d851a11bc3054be99c8a2fa2719c2e51ec9036601380d919f1386e1f38c6c9b2303546d94d7d89a21a02186c345061a1b824fdc01b13f5344e1f38c54944b28945138d3e9a23131c77240c3803e030a677c74f04f90a0e14182e095db106c5764c5589c23bd22c3c2d5057910e60f68ef4850b0a1404e414d884a3f52061c0c3029a10e22c1c0d10246025221ccd0f18a907a62c185870a65053606181e908720ee41df83b7196e2acc0198431189a3b041d8814d19dd2bb629f857e88730efc1dc83b7196e2bb20f4c01903d10a1e143809c83d3030c0f48439154e343c06144399a2210e46878ab3136b00cc4da8ec0887310e47cc8d129a93083479944399a22352468784389a93343c7cc8ab49a2335246878d111ac6105c55f8a950a7e08942538d8c9a23352468784170873358c0388237086616744cd899d152a371c2a082a71fae1c543798a7f087219042638d109aef08942a18d8c9a932af4687c3e7196d340669f80c70095317e21880330762146476c41e98032317c54040d981b207a2679c4e715ed317e62f8ceb804a2bda62fc0c30273009c06d8db28187030c09c8c5580322ae256ec59916cd110629f84210dd904e6061813915ba1102620c019154d2b7600c8add154d03ae08482e501d530562ce825497bf0f3c1d74bd38b3631225e8c1cb03512b7600c8adc88a311446be4add952e2b745e0c02515412b7655e8add1f2e1bd44e38abe95bb2af42ce8add087a105c576cf9915652b7655e841900461bd435c8ccf0b3a150476785590dda0b8c32084a115262bb455482e515ba2a525dcc35b16cf08941294add823a38ea220c0c30882006453c4a7588623be24dac4311db2071462a44418032110458e80c302722a144c0cf0712fb271c37a44418186110400c8a7488832c7409c897d0442167456e844092fb030c58e81391d8215c400c859d130225f453e84171f9e150437a86f30dd6333c35c86e318de2d9c2ac470998a6187438787088187030c4da8875004a289a4dac0c3027226d451a8a6d1772177c15c82b505762f04013804f0476063c6c88d1900da0fdc7f44bc18476009c0278d911a3201b41f683f700ba055c0788c4b10f52ee676682211326344c2ce89cf95ba10f24dcc6570cf926d606189cf136a26e24e3c2251c3526d64c989c7082e16747e786f5004a26d4667861718de13840f68bb787ce14da061c0c310ea2ec60128bfc974b129c73d4877804e39e20e9c4331749030e09c81d3018621da5d3c2b31cb5030e0618875171b00945dd49c586920c7c1c3487587ce07b468b47cd8606329a355c07b0021105613982770351030e013804f07ce345c02281ed0196030c3e68f231daa10541f6843300ba27143558597004a2fa2355c02517d22e34220853f0d551f361c885db0bce339450e850709ce1f32061cd17004e013c2ce80c30eee105467288751a7d2e0e2538ffc90fb067416b8321051d21de0e98b61027221dc5e88417178a286c01383e71a2e011479181e11c8210cc5ef859b10e921de43b8c1890f70f9c68b48778272074c013804f07ce39e468b804501861ddc0f081ed082a0fb42198ce51c82016c02e89c510ea166c5d88fa7170521d60e5843d10f21bec29585270d8a21d443d887704a215bc26a8221036a1ccc036870f06ae14342bd887c974b0f9c7914b798b361e2256dccf304a127e609480588187009c0278f230eee339203bc0c300ee025a419cff30de9074e0e9813904320f9c41941d383da074c01389a500462b6a4b0c5091329074e0e9896113f12b461108e64934b0f9c64b496183a607b401383e7192e008c56a41d38272074c4d28219082e16747e786f5004a386c1128afb07ce16ac4b049a5934a07b401383e7192e008c56849a583a62de44d24b9786b616c25bcc221082e16747e78add9c361bd24e0c1a9135f138463749a58b3a074c20b8fcf0dea333c63784e1134a1bec38181ed004e0f9c64b85370a1226544d5c02315b926a605282bc934b009c62f859d03a6105c7e786f5199e31bc27081ed027226945d289ab1a1d26960f6802707ce325c20b859d1f9e1bcc37186f5135226945bc49ab83da009c1f38049016e105c2ce8fcf0dea333c2a085590c8231bc270813508661bf435886f30dc62e940d481a704e60c644e08b9702da26bc08289aa974b07b401383e7009202dc20b859d1f9e1bd466785410ab2190409a84330dfa1ac437986e30d7209dc0c48ecf138239041388349135e2e5e2638cea935f2de40b68105135d074e5b081d3004a2bd2575c3e71f51074e0c88b6115d600ec09c8b9716323c1c37d86c5083613240e94b9796c22bac2ce8f2f0a822d84379843303da270c1f389c11fae2b7a5c9cfd70de503de05580f696f31ae4667854118de1bb42ac8c7516cf189427184e507460e942288d7d1d552d86013804f071633947304b178df61c0c4ca49f9804a2bca4cac5431fd50fae09a8d7687770eec671834906ae19fa1ddc355068e19fa09cc13907d6264c4ca89990776296a4cac3bf077226524c9c4311fbd0fae09c8a630c32185c1db802707660ee473c802313f104e609c8a61076e013c1df83b907d6264c52fc38b0e8700cc67243eb8bce176c1c8804f004e) (q (ReplayFast.packedGroup 6 0x55c6a78c4d14de174452e4173846610cc2a385a90b1902262648a3310f63f3482389cb0fbe02244fe811d00b60fc45c840899336132420c82a1055e09d41398083017203843f287db0fba123c24487e10fd21f8c04485fd089e3ba439a873f0dfe3274230870702e63c223efc99b05420abc4398d2501c227f405c87de9a4b09cc13c811d1a4a124404a504790f6004c4cd4fcd90f6266c02783bd14be29726cbc38b04ee09e46cb4e61804e41026e2c5fb1ee92a3e3fa87f305ea1fda04bc09705b2026a53dc4fd0a7511362268fe88afb11b47e6417182e237142be84c91e561bd4667907494e713847f4457d8afa21ec540857d0cb30064587457d802621ec1f5c01f155d05c6210887b02e20fac548801b14f90fae0b8842100262c520b8c17110f6412c549417182e2004c56c417194e62a3c00d80b9006610c42cb841b0a7e0f1c1d8850909923cac1f586fb0dfa041438186b115da15f41108ce3026a05c41ac8431078e39840588659132615c44e58ae102a2314453d43eb8b2e3cac37d86fd0d621c0c0b683eb15d92a3e5be801b163529ee2e1803308620f1c1d885130a32398423e8479151e122c53d4a8f857a14ec33e82e10a0613fc678829694f7264c6438dcf0d0208bc1ab8ce294e721ec8238a7314f6006c5474a7390f6412c00f8a72a09721ec00d8a80a08f00645b9801b161d371643d8ad3a0b62ae2210cdc515a639d46e28e510ba22f6c2e88421171a2f22210cdc515a627e42e884211b6a040c08e8bc7174a2e2a6e2c87b0ba2371454b4e279fd61c6437d87309b8b17445c1c01315dd1746569887b0ba2389c4fc8b8320862ae4823840f0a7e165c6e284e10aae1c5435e904a9707389c56985d11ca221ec5c18abca08f394443d8abc970710845c14f73823a36d25c1c9f910f62abc5548025154236d408e8b831529389e2e88ad320d241cc1db904710f6417c7b98e2715793dce43d8f730d1e1c6483acfe909c241b2839d0690ba22b4c839887b20be41d46e48abca0eb3e3437a868d1ee7015400e90171ee62a82839c87b0ba22ae2834c5d110f62abc00f905f0ba341a45698e7520d22b4c00c906f0ba238ee00b8bf28ba339441de81911b6a047461a8f8d0de61b8c7d7850b0a7e10842cb8f8d0df61c0c71d86f50d72333c5cf8df509521742837c019186141a6009906915a63724569905b20de41a2838c079025d3eee281906c8ba3150c7dd85d0a0df41b4270906e9f1f150c7c7506f8a862c747c7c5971f1d41b6236906b87b60e6a834c0192099418e0838b9e9b9310346e44f7383ce140c7b9505b80262c6a6ecc1e720412b4e5698dd920b6418c43d8aaf1bae2af2831c01516e6375c5bf50618d7207ea82dc019004621ec5494dd990f62b4c82d906120d22a4c83185970a7e2dcc7c784e11bb141a600a802120cf21ec5505063a0c641960128b62a0c700545e0506190f64184549906115a63ed400c8b72a0c32b4c00a8fb510f6008c557505b96fa21ec00a8ab895a72b4c82d905f90f62a0282dcad3002a2b62569c01f15a52b5e00d8a9295a7416c5698ad710f6416453d4ad7a0b62b4c82c801515ad41761ed900e8ba3165c7f485590c4a17dc2e8505b95a6004c43d8aaf20b3079c82bc5c320ab140c1ed853a8a6b142429a504f80262a82569d04f10f62a84009801515a514d61ed8534a0a71cdc2b7504f802e413a828c87b152d413e43d801d1501082620684fb0b760e542328208872b10341ed8394a09b004c5874e3589c238d2825caa9152a41261728fbea08f21ec55c504587c2171422341d185a20742821c11d1b05345668a816ca0830e24672503f87f2040281ec3dd20793cee2a18f3b1c5d40f6720804481db129c08682e50a861aa40764b5f803a006c5af47178e2e3fa24fcc20713f128060f98c9493ff28044ff82bc90f707cc43d503b87ce14e281cc1f31cdd40de7a2804aa06b0b8414b85d50c0636027e0cb6d021e2d5a721cfc11c853bee77d883aa003185c2e985df200132962ee8ca49ff32a5c0838a949d8f0b8c0fc4dff9ff206920ebc1e303ae0af232ac4171d8d082610485690caa37fa819cee1203540c61e983aea05f13f46918d90a05b16ec6e54e23808e388c025501b857a406c135902b8696163a79fc3e71e7d269601689a4a03708b480d502987c6111a80fc201203d0996347868504ca3992813c3e71de940961b38d5284cb0884132502386f609b2810c27304ee069280fc37b200d171e2e38f20a03b185c29c501b84620af280cce451671405e08a8aa888df0f84237501598a2099a72dc3e11cb5161e139858684cb170c13250138b8614ca808c0311925403e2e1853aa01b0b94767426586f60992805c0a501c126e62e985dd0c2a26e2804c4b10809401e0f385c304d93c3e1688f0ea00b1c0c37d8f8ca007080413250018a0e14da7fec00500893fe63038e3e9fef00b41d94ff38c2a0fea6a5c0cd1a953fc61e7887883e308740f84f7384023dca7efc6150d013be62e1842f0a2a3f7c76f8ef918a13fae29f85970ab13fa629f85970aad3f7e2e18f229f531a043418fa78c5a0d543324f6588f2125a7a1cde902013cce1e98f429db33b642ff853a9e63140430181ac9e47145429c4ef9846219841fd4ed98a7614e426b85069dab145429944d38b86134c68f4e7b87ee) (ReplayFast.packedGroup 6 0x9141068435018615447f283ff141e06ac02a8ed702062e44504409b811206ac122820d086a019c061827304f2179c37a868d00aa006c0098103130a2644236809a8bcf019c0278a5f011216742f380891d66266a2f3cf2f1425157e00e81aa8aa3013c730406780ce02242a8855f0446268a2afc55f13ae179c37a868d00aa3b5c08187e513a9179e044820d0abe27a42ce8f2f13ad157e04482230aa1157637986931ded15460448245041a019c15682ab047209cc421882b04360bcc10c8191194e213a198c2250bcd0836198820d0d22285a106c0890b3629bc20c820c807f00fc008420d841a194c2a383310d1a1bd42ca8551142e35a41088a5d1e0a293a198c1ab041a015400e81031452083c1984551841a194c1568089048a0aac11d85a3055a022412282ab0476151c10880671396007c527450598b214e2108c40d09f6159a106c089048a0aac1508387142e019c156820d042a28f41ad82110a0a154411c8d25108e15742af886f0b3635a42f3c22313d515461c582ab05420e1c3b887428a0b022450b835b00ce270c08a80550d1a1bd42a885050bce3e5a2a8c245055a0aac11c8e1713bd08460448a17147a0d6c0338245041a085415582a1070e09dc1398551042234922a8c39f0112285c51e835b00ce0914106821505560a841c3827504e6214c42d85e705f6019c4e580550d1a1bd42a845e7876e37bc2e845519f2e285a282c089142e0d6c13b827504e63f943e187c705fa1f2c108c5611cc50836033820d1376022410685050422004c4c74505848a0ab415582391a16276a108c27704f2013c0138d970022410451d8a3907720f9c3d9420d8112285c12282ab05420e1c1ad88308357272c033c55113c614140448245086a17f44368067141a283c50989d7082e1d2434981ab0de6286c2ce8fce80cf17f40338a29035709dc139821109fa06aa033c4350112091428285510bfa21b44f189d3041a297420b85e714aa28e44ee859d06b6088c09e80668bcf09dc13984170bce27a44ed859d1f9e1bd437d8ccf0d8a31bc60a84e117a1274e5108a23145a27644c4c3b9104d083613b8273041a3332436c04d054209d4139802719ce339402d805d07ee1dbc3b58cf7138a1dcc17a886d018628847a48a3890db32147d68a1e90930f9c42445fd8a0a009452745e787721d2434986f31f2d15462828089048a10d42a885e70bfa084c436898b1322267c061859d13061ace11186b290db14142a88ef08bfb266c15082ad011209142a881f70bfa28a2413c59d1047088c75845fd839e207a2f3ca3d011214142a885e705420ab412281f704ea09cc2fe835b141a073c41182f5104917f604485050aa2179c12282ab05420e1c15681f7101a209a2f3c24505560a841c382ad03ee179c2ed82731312262c4c7835b106217f4692886d0ac2141a407c30112490cc613a82730ca60cc2406c1cf14511546044824505560a8440683870a0a178c2ed8c850aa2283c6ec8a388aa332140448245086a0ab415580c304720ab4157804d101e33940448245190a10d4061803905560a8440683870aa20efc4c4898f13060d6c70b45518112091421a80c305560a841c385e70bc627bc4e982230aa2275c4ed89e906b616742d5886e93df09d41398843108a211c17a8a411d22276a4e9c223044a27ac2d58d68901f022412282ab054220341c3850507160fdc00385d1101e08444e989ef04ea09cc3b7876b0ee60bd400c898e93df27745228a55132210747cf8eb293a702241228435018631fc5078a55147208842ce8b96901f339c02e480d84e609dc10681a50356022427e852b05e60644139880d0b3a29a2406c893194e215a282c27704e63854282820d0a0606aa282c089048a3854207880f055a0aac1578505004e08e44f881531f56274c50689d9140a088c09b880c93a738544078505004e27c44f18ef3042602244f789ff004227dc4e989ed0a82105c11181371b4927fe15682ab05420abc01089fe93e304843f247d798ca3992282ca170112091470a850513e20a8415681f71336022415782a11c2a141407081cf0fae02e44fe49f193e200544c5450582521412779ca291c2a336c094802113f927be01089ee9c2b385451e4e178446211a70acddb0112285c12282ab05420e1c2f185db1bb30d6c32b8d2584ea09cc438c85310b60bf443845fd904e064c429450588da3bca044ca330112285c28285fc93c701346cb480f809a41022fec5fd13c51fa62368f168bfb17f440781070fd1261e1bd86568bfb203c2fe8d250026261a692c80f0fca281e70b8a068bfb203c70a868b0bfa1f94503c10300a917f600e8a050bfa080467a8a06901f272c4078a0b0fca047469289fd0046293a692cfb513fa00845144c9f840e04b2407c9cb05560abc0718153101e0414041813701c600544cd87eb025a081c64185fd149e21ce0128a28901f04dc2f185db04ea09cc408880f13fa27e432b8a3d05fa206a3efc2031bb1141651987df0a0a272a3f4cf1500a9141600f801d149e28a410285048fcb0aac157827504f21f8e0ad80f88a0b09dc139850503551f8600f89ca8fbf394451947dd9c2a1bca3edc3cf00711ce613b82730e7117f60f290208113022450b45d18ba226441de8a448ba30efc64f446184f60b944284089946610d415582af0112)))) (q (q (ReplayFast.packedGroup 6 0x2e6c0858b08821f22041fa813100a201341fe87750eb23c2422387871e261df421b8ba9184e043c58d4f13910204c43ac817d1f093c2613187629de706c478747f18fda1fec3f888030f6306c43d84ca58a3e14da440c5c3110128fe7c380ff02ee28fc0a9488b907e0bfc41748819102181c2e982730a760dbc628488185b20a4c0688ca4902b222c44084c51029370e30a867a995b22ac45b88c303621eb2652c2d90522079c80e82d90526022c6698ca5052209cc6438cad0346403a656c18904ce069c0e1875b0375329616c829104e6321c1b782930116334c07b8c919b6a34dc07f87e3147f0fe439041538692054a471c6150696161a454c5770ea51f4e1a38617038a161a0a9c7e302a50db61a4836d1f0e34da3e7c17b011e03823ddc5d301a20a4a3d7c08f02651eae3d58ad9021a2b823d5c1171f811c0614985d90101071e0e081c681ef0b641a280f71de60a420e3c1c71f3503de1a2870105b228fc45482ed194a1eac00380f68f5b07442f787ac8f57370c38082d9068a0bb465288e3070e175414981af0bba326c3708c911f36170c16c838704e6075c12281911f063c243d587cf0f5e1f4c3d8c5f31e1d1eb6656861a8f571eec2f7861b0e661cec3a886b503a21eac3d68cd50f613c2633d827303ae068c782c4950a75370e16c834505da32944718387147e22a4115815a947f3bcc66948e7939a28fc08a8a1891c705dc0bd88a99e0a0d144548d6f191d22a61fc83ff1b85228645088a911c6131447648a9897a12ec47348a19146228425c88a89e0b0b641a282931de717541764ef1891a0ec424040f7868a32440bb815b01ee00c40084c91831232420ddc19b1f9106de0dd81b69d9f18ac3a88225068535c606d8d709cdf036c7374d559bba085a6a2c04b1b3e35146aa4d5f81b600b46af4eb187ce3ac22f2c40f0bc93ac669f8e689d5f0ee43ee4dc387e2370a6b9c4231ae53ab620e8f9f1db53a3e09e8a22814f10cc0138071008a011c4f680a71d1d395e0ce8e569d3b0bcc32241b7836e0042729c5b71f79169e2368f128887169c2214c898372090263ec04f086631f25f5cc15080911362268054971f17d47748e530e692e1e1f18f208da30b9407586d11d9d01a60348c6503f117966448f1689b32fac1728b8e831f13640c745e18baa178428344dd801e063c2f285e109ba4022594cb8716513a462b88c56825304a47944dc3991e0bb403c84af1b8537ee15882a303ed319e7398e950ca91c5e6fd8c671ab11a9e38b8f2a8d3303a435386991c1539a602580470056390260ac3f31829398e25784ad1aad115e22b845501fd39867738cca9caf0b5c7b44a0b8372282a0bcc34902f2056a1b0c36505320d820acc5f502b23ba248fc337066a247a71cc02d079236bc02384870a4a3fda3eec7dd1f2d38be7058e951e5d385e0888b6c9a73134469c4e15881640a26e2c2fd1b8937b60ed9010851b14041464c9383b6324a4e2c175138931861008f1a88b7264c22d44f788523182055c4f701550ca609383289bd701e472b49ef882227ba5afc01f16bd37661028fd29bab0b447b74a1580ce2852532c76914c9370e0288e38835706ac63a4db18cba16226cac1471899330e1e88cc29b1710746d38f089ae7163c2c482210a1237b26aac04b1b3e37f40ce8094846f10cc03882371b8d34e61c18dea95db165c57644258a7e10947db4d25879200b40f6850300923ecc1cd83ed1b29342e4b089de99cb00b46364ccd81b60f9c2de4cc787be33ea662cc850ed9329e01580291c82062e6438d548157062c28d80aa982b153c71b4bd18c822e5e1c285c319652e460918db494d30efc4134a5f9ada00bc11985af04d2405252ec3cf1df129566388cd1190129161f28c7694831b3411c4a3d8b82213251dc4751dc928b6215844487af0f5c66343cd879a331a511c4291cd116461f285c10b21286e066812502fd285e6628f029427000c0234a0f800a011a506c9ed0475282e1a98fc694131ba439e4a0588221c621eac3d508da34e24ffc2331ae527de01683b10a4a011a3a7c74f1dd127c6172886493df084c3298eae8a93166c20d843e81e304847a340a7814a029c03740ab8a92137a046c0ab01e202346d849ed98fe0d4c037445b88623f82056c45b015a02024f5c42d089127a67568fae93c7079c39c49df806610c41d849db881e322a4eccd8b03fd1ece6328e2e8ed31da43d98a4e8e5709cc13c872a93af20cc78349d5840a079c27e81ac93a70f3c791458384e609e42c149c18822322a4ddc2250a861bd437d86f30dda1c0c3718581097e3f624cfc1271e51263e1df886f9e0e21b674a8c7890b73e6411c8d68908f013c52f4843890235fa3f2cf9918bd1ece53487b30fc11f2e06d83e71b591ece0338411190a3eb4044cc8b00b604645148a0b147a02244fe476d90f6030a194c27504e6081c19447698abe29a23a1c40f0e33046402d46918eda1da417a87708abf10342af4379881a0de22fec3db1bdd179e13d82e513d9157e27d8dc286f313ec6ea432986f20ca2230c40d1d39083632982148357089404dc6b704a1022613a827308c1019e106809b00ce02241228435018629542a8899f002606aa04dc089048a083421a8067018609dc139859d0abe026c2a88a210bce1a3c38c81ed1381179e033809b0112) (q (ReplayFast.packedGroup 6 0x58402b804102561a842378057008204ac0b081c70692097c47180f70cf204fc44d88d1098a122c465413f85b23e0c1998e6d0ad204fc47a88df11de23c466a84471a7904fe2eb8800827709c430681b105a23df439987510d9e3afc09d813f044a2e122ebc2d9066639b42b4880719aa1d5439b856f100515a646b88fd119e23cc47b88f90c5615dc2eb827c88df11bc0b08057008204ac471825f116e071c1a488c51132231c4618569117a19e44608cd50baf414c3aa4569897a231a24bc5b70ad111be02b80410256058445f82d91f9206840c8816100ae010409581c70692097c47188b7118a32b444c88c7115612f41248d211179111e2f985f911f104ae0bd812a88070b4477e43718cee071c0b0834911c60c9435040418082035416c805704e6071c15a8ce90eea00c41b881f7033a01621b8c273038e0ad467480570eea05841a4833304be238c07b837108060b647c187750f2e11bc450848d092e23b422383aa892f183c24b88eb11aa237445188e9119a2364459856f05a209c41c981b10e661b3c09d813f1711125e25e889f113a22941c983aa888f238446d839311e9100e33c8f0486e30b64736805880830b6402b8273038e0ad46748775021e3d14070805b07de0dc402680410022066402c43719e8a0b6407082930c0e175c02c819d008e00b477a8ca480af071c1a480f700ae0fcc20180fd020205ec04784471e8a1ebc3a083e71425015e0e3834901ee0dc41f880fd020205ec669808f088e181c7a2813300ae07b46f843719f060dc40bd8cd3011e111c2ec8f450eb21ebc3a083e7092d1d661b8808f02f63d1466986070cf212543d7853b0e83067402e4497892e011c016874086e30dc433c81c70692058447186a18ffe1fac25e880687572f242648c3086e3097c07b81c7069203f41fc80f900060b647c382930c0e175c65a88e30b1e19ec24a848b075505860e3834904be238c07b82d90206058433c83711f0e03e407e82930916000c1fc84030bae181c24a858f07570ebc28f853086e305840be810306e20fcc440437185b205840be86790cee34dc1b883ab1cda1e6c29bc4110acd0dc60b0817d1a6e0dc41d5c10300b10dc6018837105b239b40b08679033a3c121b8c553042d058608181c7069203dc1b886a11f0e34dc07b81c706921a841b8825f0eb21df467181031f0e3e0c16c87970f2a013476880591cda1e6c1d58161110d0eae16c8e6d07163e0c2738799079e06640ce84971f360eac29b479b98522f6c0848bae82c3218440b8161111d1e665dd8b9502122fb20b0c2ff02c22ca23cbc39d1cda336a3bec6a101aa1df4081804d01ee071c1a486a11f0e0dc4471803105b21e5c1f78411081e1e54061803900b23e6c0cc82910bb2120413147978206016a3cacc21179204245cf477d8eb2238c2e0867a8eb319d40e383490d42097c08182d91ed2013402d805907da0fbc7368e57033201cc29d8f9b00821f6a350c03106e2071c1a488e301ee32d4350470189923ab2350cf4505b2038408186a1052617647c1870100b601641f783f1033203f40878011008200b478847018cf616dc380437186e2071a380c21b11162db400d8b0889b730145b4810d1731045e59281171689104e6028b69022e2c02131c81504c6207425c881284c712ec25e8884838f0b6401881c684bf00c416c8347038f0e1c3dd8586837708e4716823a8337136c1e7851e83130d240ab41538f32230a087c2d901161c02035c17702a500c62e180311aca043c24a867b05b20a442e98273190e0dbc2ea8fc918a2404c28b8664806306440e38263048a3e0c018806b03ce1e52035c19b0826034407b808b038e054c027806b05b209cc7cd81bb032e062464385c31f89066e0358413021e123424a80310322022c0e38263048a3e0c0f3879503361df47cd81890f35066e12f87d30a661d640cd406b83ce104c068810f091a125404581c704c603dc3cb81c311c6228403581528f2f3e0c13181c703221e5a3cdc8e311411e5e12287f08f2b1e5c3d087950be61f4c78781b30f491e6645588bb0f6222da3cac79b0f2e1ec43d040318826071c131810f092a123447588e50062238c25c88fa8063098c07b81c7021e1ea43d3848d11ca125447580d1011606247cd803102a612ec453477d8f3e1e9c3ca87b10f31071e0e3817b0eeb023c096444785b21f3a0e3c051021e03dc16c82730826022c0478f8701fe05dc1a4815307fe0fc420184af092a111c6438c510062071c0dd9012888f170c2e98615052219ec6dd86568827043c16c83850f55098e2e1826286db06240d3426386da0b6420986071f9213f413185dd0c2a1dd432b867a84c70b641b684130c0e0a4c7e4808b04c6040c07b82d904e6099c1a3858701a232421b6c263020603dc16c827303ce3d1414885d300b20db462844138a66098c3e9826684c70e1413143a981a2042a131c103021e03dc7c182d90efa0fc413180ff01163d140708db5034608141f18cd70825098e3be83f307de0fb41318261088e040c08782d904e634dc6da8f451f920a447e285d70a66071c724901b1f360ea428f477d82061df4440c05b1a6d1df608782d90efa1eae1f380e08efb040c07b82d904e6022c02d836d11ce28fc2c34775892a043a223c051009a0e1469b413180a20134085c7ab16da) (ReplayFast.packedGroup 6 0xcf4033815d055a0aac1be823b04ea09cc490890b123e2474160832706be248c36e85fb0d9609ba19ec7690aa6019c15682ab03220cf4093823b0432242a19ec2ad05560a841578d34829b1da419e854102990cf613a827306e222c417d833d05fa0bfc456433d84ea09cc4928307115d053613a827306b2053449889250cde19d449c8935126e188c2fa8f611dd105361ac876900ce16ac2ca840308a6104c0a6833d04be093a209c5950c8219d43338559088e24fa0a6c3590b56019c20184530ed2154c13a8273029a0b1c77487330e6a1b242098911127a0cb421144138b5616541be866f1486104c4a384231235104e7678c750d6e093a0a6c5ab0b2a24ec209894306fa19bc3a28627148625147678ccb049e053436044538daa1b5c39b874d1dd2104e49d86751b8a250a201c273124e0df4209435980ce057413a827306b2100c492441394860ab41558273044a08ec48e4403866a24ac1668f7906bd0d661ac806702ba1da42ca82c108060cd41af86dd0db61cdc3698ee9082619043338559128a111e38a8fd71d85104e15682ab05420abc13a82730825108e2fd826f0322085a201c35900ce057415682ab05420abc13a82730806104e1968d3488070b043338939126a397c75d437184ea09cc1b882f7101d0dc613a8273115a0bd445743498846089c7a742fb85e60aac150827504e619bc33a8679070e251c49b892d12820bec45a8175097a240a1a1c27504e6249c17e8930867f09d41398d0504ea09cc17c830312490cce270831d98de33443a3431b98ca3bda184c01d003e2882173c22318de3ffc128428b92fe270c4d68b930e61097e83086c283b31db42a88a4883ab049c6c141c7883a3d3a0bcc991002626f20a1c85905ea21a209fc76d0aa226f2049c2230fae1d22035c3c71b3a0fcc2a783970732114c6ab405f8b8a347a018c03106320c6c02f82d9028603840498309063a20d43f7883f105e20f42f98d3b038d017e06d805f1c3604fa02fc2d9006204fc145817906d6017c18d830904e6000c01580271aa6238c03587e30c320b9c45041b787120e3c20085070b6e045a0bcc03106320c6c02c4153871a0e24239413f827e0b6406a8ca2827718fc683411787120fbc2b6850681c7375416881d4811717bc6ea86231ec1017e338867900620dec0be8491027e0c6418d8309063a0bcc0458f5f092a017c08b813b05ce038c0a989131232243c0bc891a82a70b9c071815312ca259c4ac8f7b1f423b0a0a9c2e701c6054c4ad896d12de05e60bc8ee71d85054e17380e3049206dc0bc874b02a61cdc7bd895c836f0ccc4aa41798bf2097a0a9c74b0e8a1cdc3698f7b1d8625c209dc8c31176231445c88ab0be6076208bcb69020b006c580405f85b205f4045849500620c7418c86790ce20dec09f8f5f19460644070848b09220c6c18482f300be345c1f8817901fa14e43e9811716d22f0c5cc810502a5045e08b813b12c6244c124894e827704ec48c890f1216246c48b85f9068222a209dc13b120a13144ab413b849225ac4ad896d12de241c2f983410275045e4b4895104922452045c0310516022c1bd831905b2125408b80d503ee1d8c3b281b6822f00c4338867906320c2418e82f3022e0cce3e985388083010458742e78e522b8456c810515dd0a6658e8cf3161d09c61a4815a84bf071c631862312bd076631382d11ec506be1a48347025505860f280f8827f00c418e831906120bcc41c883f107a04fc2fb8d3a82870df4018413f907e20bc41e85ef1ee904c60988952822f045c415833d105d04c61c9894e822f20ac41d883f107a21042bb85ef0ea5043e0ec836c81f3348c63640e585721c82020d063179100c601882d900820ac41c380e501a2076c7a240e585b200c402082b1070e03940688cb481ef1e243b382490ec1039607b816101ca21a407b8867027e03dc41282d900620104158838702fa03dc42f80f700620b6402082b1070e05740bb88110bf205ec20187330e6a1cf4387870b0e0a132c25e80f904be038c06884da81f301040d780f710d619bc432859d0492166c32188450b9a1f4c286886281cb058416c803100820ac41c3813f02ee03e42fc82ff0c4e071c3a587450e6e1b4c08780e500620b6402082b1070e05dc40c410f867e0b9a072c4031dfa0a6466580e5101103e616c803100820ac41c38177103604fc138833f01ca20a401882d900820ac41c380d101ee00c416c804105620e1c0bb817b04be06bc7a282930262181c07c810f02163c646c18c8517522e7c5d78d750b3a030c5d18b270772208a07cc0f901fa000c1fc83f100de016c44788971efe183416887330d9e050c08b8aca84bf2e647c380fd08260fc402d41619f0621fc09f82d900620104158838702f605dc07b8f8302c224244ba833f01ca0bfc3138ccb17361b5c7c3874d052617b40e34161827e0b64018804105620e1c0bb80f71f0617bc0b085ef1efa1cd4385885d038f0bfc7ba4161920224cc19f80e505fe189c7308f74827f0b64018804105620e1c0bd8f830ff60b64018804105620e1c0bd817d027e19040bb815d088e1a8433787ff1006186c39e8705099620043f5843709761fe424687fc827f00c402082d905620e1c0bb817b02fa201433586a080830dc4020412b804e01b202bc5770685010647181c70692))) (q (q (ReplayFast.packedGroup 6 0x1c1616985f0849309241148225167d1b7e604822316911b6e30a862d1a0d1b5e34a86b920191b560de851e8ae71e142b987908da71f0c17e87c6811f023c3b546cf87de017418f805a8d971dac17a876e8d871dcc3c783030ed51ade2cd8fce85c33a8417046af81b63502355c1cb016e010a350c19900211a7e01690308ceb3cac324ce0f0de5183e1148eea8bcf069458f4561962a107e0498b0080c7107c09e80630d5e05ba274c5e70ac204540898ad8849330341118b4a83df20ec40f82491055077627481ef03ba354c81e44e987ba39a216fc3c71b390aee16f82ba81831cd438586ff0e761c342ca85550d06192432182d505e6173406084e901060644147460d8c46318a2fcc33f1fd5179e79b8aee8ac3158470b8b088ac33cdc573444f80a200a4355425d84ba113a1a7c24d06b9097e2a0825e851715846a340f381e60d3c14545d78646395a157c313055d17460ce8f3482f705ec16e45cf85b609841c345cb866e0d722e4c2d506320e1a2e3c0b91d890d8e1668363196217c2162ce1907690a7e1628f6c813f027c14f41c58b1207142c745c58a8e168c2c445838b6e192c2b344ef844615040fd8c650e8d13ae27585cb09dd15fe00d8b768af7186424e42bb83720aea11dc0d108da08ea2bbc0b1090115a61ef8f5a8aa314fc375454f8c32185c1d6451d86fa194c65944db8a1229d224bc653092d11161c48b2b07162cb41f783f7088905661638158888b0ee42228b2e89b3192c3278d0684bf097c12844cb8242081c66d41d1836209240e844bf836a15ec30e408f811e3d12054c0a91de1122e0f98f3e88ef0f8c2e341a58452393a0b0c1e502c2283c02581a50c0e334a18dc22906363992237c02d07a60122231c2290f663bda229c4590961113e16d81b903ed1136281906a888f39546ac442393da055a20ac0370a3a0ec2209c2251e75100e25f8d508137026c63a43498b360d221ecc3e506e3102c63b4359880e28b21a1c43314bd0cc66418c9f1b05075e63f802f04ce09a40eb43298fda200412687f682bf0b340af8eb882cf059c75b431782d21b7c75d430986a636aa15dc353135103062e485cf08c500c6139803106320adc15d8f4501820b72157c0f305d502ce0598eec817b028c01840a18142113c04384770d3e02f2145c3171a5509e60f98f32818f031c01580291a01031e022804703c2031a044c089049e293a070c09101c109de29f84290de1093e3f08a330fbe21ca0bcc1791a9a28ca0bcc06714c200fc5c34089946602240a6c14d1a9a05e20a6c03f07b23c82044ca330112278c0a642418a82142420d85970afd08ee1ed8dac82f3019c530414d802600744c540898112396c530408980ce272c20783290fbe02220a3c3c713be142479d403f8b8600fa09fc22504a104c663a86850d36320201fc5c114c205340e585ab0b2a0ab415080670ed2149c295852f007e07dc09f813102f2051c836898482f3154c06189f30b0605e20a3ccfb20da004c4d341318ed2154c03381470032090467d839b1fc60e641f6813119cd051e4d0898d1e9a260a09fc5950b560534293852b0a5e00fc09f82ad054207dc3b4855303960aac15781471fc608ec12785d104ee00e40618a311f26295a13bc04d04f21ddc625424f93be005412742419462295c12089dc849f26844c689830483106c1988f4e828f008c0bc413f855a053415085ab0ed2154c293852b0a5e00fc0fb806719f60e6c7f1839907da339c09889df0b56165415682ab04761da40338073028e150400d828a826313442f182ad05560abc01c83ad0436121c332837d0cfe0c9c0c3403f80ce09dc2f482af04f20d0c09883891a1a0fb41fa8f39007e210a098c76903da093c098813f0482287400e89b684831da4120801b06e2268a120ca21003a26f209fc553061204fa098c0671466343c2ed80830bd2019c23981ed0ed2154c1ac812702320ab4155824104ea09cc1988217129a252c4a4813109b2179c51c43598bb6020c2f4806708e6013413b827900b60fbc01f8dac86871da40f6824f0aa6019c1a183590806160c4fe44038ed20c244db89a3137a0dc64d9835f867e391a1acc0c319fe27ca1a1c1ed0aa60ab415585511f62090410c882b066228ca127c067145e008400e8025140627444ed8a56829b2984127814c867f3a3438a424f9cde019a0a6c5ab14c2093c519814d002a26844c1833f076e3a3438a8343003625fa1a1c7691fd213841a1841513150d0e3b48fe91c8e138462e8990867f260c20d87691f3e3e3219ecf2d09aa1c4437784ec829b29841278a33029a0cf4406802113150cf639c87690aa6030c00a8990849f29840a685ab13fa019c15682ab05420abc127833d024a34d219ec72b00cd0bee139827918f5093e53787690aa60bcc03382730b06272c3958103089a138420a8a29043e064c416414d946616ac2ca85e30bb609cc53080670ed2154c0a6833d05e6093c0c88359043e048c32b833f05f60d0c337867902ea27f413d892f125212f447f42fb867e0bec49e435984ea09cc487890d05ea0bf417d8910849f29bc3b4853f044a0bcc2a985e30bb6195c19f824f0d86333c2ab8a2909c2105219ec067067a0d640928127044a274400d8a0286b30894521433d8ed2154c15682ab067a0d6450f87391472030c120882086b3) (ReplayFast.packedGroup 6 0x10041f782a30ace00c40da817d0cfa0d541c9838d1a3a197465d41b584e609d43b481b5184d02be0be808f006210041f782a30ace19f41aa856d07260a6c1a081b90182001c0dd8d1d0cba084c1c682cb03ee14b465d80af0ed2141400e89c885970e341508cba854700c414d817d0372030400382cb088a0a9c15182d703761d94093c0c1062608641968121024e055a222c17d0372030414d81f7068229940188437811e0e4c0be81b9018219f41aa82391a3a0f9c053431387de0c4c19bc05b04310b2e14d80c1042b085c3b241b58f361b4a018c17d01820a6c12e83470f1e023c20083ef000e0b2c2b3856d0a5a1e3402280310ed606d4179830b171e189c3b741b5868e001c02281b504290b2e16d825d068e001c16586cf0d5e0e1a165c2190ec90a6e14d819f0ec90a6e3c7817d011e0e3c1c5833705360b2c62c867c8727185433e42cb83221d5c3b987830f0a0b2c2fb8c530dde1cd42f8878c8537100404783ef0ace0d040be81b901820e2414d8fb90186302c61c8b7918650a6e0be834705b60cdc0c8878f011e03041c7838b0eae1e0c2fb829b18b219ec3c687910c461c142688735070e1c2c74e43378682100404783ef0ace29940be80c1066e0d1c15d429b8bee15c43c28c530f1a1c24377829b0e6a187a15dc1b90802001c1fb81bb1a3a3b8415d43378682100404783ef0ace29940be81b90182001c33e861506aa0cda1a0c08f0b050cde15d81ba85a71e0c2aa878884b30d040dec62b036f33bc774417d811e0fdc20081bd0b1e0a74060878f0f221d9c3c4878519aa1d5438987371f021e0c33e867b0f1a17bc3098ee905a61dac3ab82730342181c0be81b7027617220dec08f04b20d2c0de878e84b3023c3c782590ce2001c007800d0ece1e247ae878d066e17bc3c4840107ee15c42c685290a4a186c3bb87830e7610dc2aa87270b3d0cde2f7838f071219942ea829d0f0a15d430d87330e761c3c3938f810f061d940cf85070a5a154c3bb84370b3d0a761c7838b0da909663c7808f037b1dcc3b3878904960cdc20083f70f1a17bc16682590b1a06f429485250c261c9414e4259859a17bc1a882590edd0a7e1638ec4852317ec2f787c4836b0fbc02d86cf02f505ae0078007001a1dcc7ae816b0ead023e295808f05b619e433787910a4e00fc0078007001a1e143c687831eba15bc399870f097e12f43b384b90eba282c3bd408f811e1d92054ca0d0479023e2d580c1000e0fdc0478c7f13da3472047c773053e16ac2db852b0a5e149c060800f000e0034054878f0f0a1ddc3c687830f3e0b3430987330e1e08f43b381b5066e12fc30e850f0f22089c1d0866d0ef63d74160875d02ca3adc22282f30606060c0478184815314bc3bb82910b6e14ac06080a907261e0a054c7730a4e1e14060829f0b5616dc29583a10f1e1e343c1877b0f3e0b3405482c10c2637ec3ae87330e7e32243878c9d0ece12fc62d87910cda1dfa1c9c3890716301c2738c1285830e341c585768153149c1c6800707ee02a47aa42918ee61e3c14f85b701821e343cf852b0a5e149c1f782cd0f9a184c39d870d0f0a1e0c3b584d505ae13b41c98609052a0a447d58218853f1d940ce87730f1e1dac0c887cd0f19096617c8ea483bf1ef439487b881830304122838f07121e3c2e181e703be1e342f7861b0e761cfc3938c9d04b20a7414f85530a0e1d94303826104ae1dac3b9876705820c0c2e5429f818209143c785c303be1e342f7861b0e761c9c12c829d0a4a1e140f3878908020e3c2d085710ae615d43b3825706aa19942ea8116853b1e241c7838b0f0614c42aa851f0ae2168212cc0c10f1e1e342f7861b0e661c3c2e187890a5a14a43c187851f021d9c12b876483670e3c1c5829d036206cc3d287670f0a1e4462b85711d7d03063c787610b861e243c68dd50e661d44060829f0cfa1e4466a82590ecd0a7e3b085c30f121e346ea873f193a1cd4364838f071a0e2c338877304d60d3c62c876f0a7214cc64c8495091e181c3ab877919821daa060c78f0ec2170c3c4878d1baa17bc12286830cf60dec1c084930eae0a7c3bb87a51e1e06443d385230f06064c3b582910c1203043bc47a78f1e170c341867b0f1a17bc12287610f4a3c3c12c876707ee06441b787891baa1cec393838908021e14299858d0aea16842a985e10cc9096612c87648f4b0e3c1c581b103661d9c62c8784853f1e343b08245076e00f414f81b10ecd124e3c785c30cf61a0c1c28381001e00340038f5d0ec21e243c68dd50e6a1bfc2f783ef07ee4114138848d0eee0a7c21b8767036209142f787a5195d1236249848d0ef21dec25d8f0d0eba020c80547a5871241ba3cfc38f071217b42fb85ef0a0e1f42138c0071929029605282708f370c0c17c87c0869f0b2419a82f9069d169e19a82f906b9160e2668e7a82770d2c09d454b8a96160a27ac3dd0b4d070627a8df2833707040cd44438856110a3ccc2351bd91e5e01b8f52882b10bc20a477d849e28c23bac2a3206914160f68a2482e305740b8429f871e0e2c282408585e61dac3b2829f063e02143ad43938f061ddc1c987788eb306d43b3413b88020ffc15a834502751d4e1898c9a88e71824239474b8a8239fa3a2c6070a0d1d0620083f70e730d1c81547298aaa1ed2390c6fb0d8a2d9a388c60108e5)) (q (ReplayFast.packedGroup 6 0x3cc3ad816906020d82041c03d0ee600f40458fdf1cf6021c0188765064e020c6028c270f12027e2ce8c290ed21362041c0870eca022c041815d013e02a401883270ede18cc079828b0eba1e0c19c83630f1902a6018876f0f120c541258766813f00f40458fdf00620bd404f80a909b209cc3b540a98062021c3b283270cae18b4057408b8062199c057408586760cd43e440838f1a00c404180a9010a0e3c1c4838d19e2284400f89b0810b1d940458083015200f401886db19521a02041c031010e00f40b58085064a1dfc3b98031059a05943bc876b1dfa1d742f9873501e61b243b782f504fe020c09983270ec9022e043808b013f00c4301876a811700c432881330f1a020c018864f0ca217b414f8191024d021e01e803107120034045816b030e027c2f686010ca217fc3018e010c9e13a43c987a10f461ea43ce808716b22d74273829e813f00f4045816b030e02a404f40af81ee1dfa054c03f1cf62852048c03d0ee5022e045803d00620e240078007001a1dcc3ad8f5d02d2194c048803f0efa1e2473d8a1514ca1cac2ce89fb16350246007800d000e3d7404886510061022e01883ff001a3834045409f801e00340038f5d012300c436d80f68117022c1d4875a811734dc3ad4085812218040a9403d8062003c003800d0cd619dc04f4031806209c401e808500621d843c781050ece1e3416885ef0c261cd439f870b193a02bc3b9808b0eb60c140af875d06a602a4670867f0c8e188433240a9860a17bc30987350e1619b43c8833b0c1a059c3bc84910ead022e0188761010a00f43c781050ece02bc3b987650f1a17bc16886130e661d44060800707ee02a43bf866d0f22188c19d827d0ae2022c17c876f055e01bc11e408b8efe19b40458790815300c43b08085007a1e3c0828767015e1dcc3b2878d0bde0b4430987350e1603042638ce10cfe04ec3a984c70ee61e343b78627066a318c75b80a9174e1de40ae816b054a038209dc2f305f2326c3b740af807a003c003800d015d04160078007001a091c3b980af8cde19e404fc791015e3d72042c78f00621d8401e800f000e00342db878d05a2187c399873f0ea232740d987ad010a3d7404f866f01ef1e44057c4bd0eba12e4160877a813f003c00680071eba064401887610f1a0b443c780c10ee619fc62d875d0b4e1dbc05786c3013e1d92057c19103be301204fc3ef0c720c3c177805b043d02160c8803d018219e433687730f220cec1ae82f3042900f6018838f071a00f4042809f0ec21e3c3c48773059219f43c6861f0e761cfc3938c9d069e1dbc64c83510c0e15c405785a081c7068c0da409f807a027c18c8764813f027c01e82d504e600c4060838f07160e1c158813b0e82181c718409f8eca00c401e80e305aa03dc04280c1013e087c3b0878f0ece06440d887ad0f19027e01e80e305aa02141f78c8b051e0a4c04f81910bda1d9c779878c81c700f416a80c1068e038c1c340f788020fbc2b38e6d0ad9038e042803d00620e3c1c587610f1e134433d878d0f4a31643d6853303223f2204fc0310ec1021601887610f1e00f4018808f05aa030420083ef000e03dc1a387650b920c64736856705a61e0c0428c290bee1dbc17f86270eb627140bd875d00861d5c1678abd0c8629ac0e6809f0e9902161f78c8f0e32086a01ec03d0f1e0a44018808f0ec21e343b58f7d0e6a1d943858085061637143b7408580621d843c682d1007a1e3c148876b1efa1cd4364808504de06443c48765011e0304071876f0c4e2e3c2cc859d04b2309c3c886711cf5038e64d8791042e188c2a98b8e810b00f40188765011e03dc1a3876b0f1e0304200800707ee0bcc0c982fd0ede326c157806f0376071411e403d818205f40dc81910f1e1e243c6876b052200f43ab808505e6064c36182fd02f60d143b7408582fa06e40c887890f1a1e3c14880310ec21dac01e87571baa1cfc64e827105a203041c7838b180a0564042853901c619f43b98c590b961d9a071c6cf0209021601887610f1e1e346ea87350dfe003c003800d092a1a0c7ae837706fa123201ec0310ec21e3c6ea87330ea206cc071873f193a1cd4364873b0e4e1d94168876b018200f43bb852304ba30140ac808501720d943b9425d8ed61e3c060838f071a0bcc17e876f042e154c27c85a1193215ca0dcc0310ec21e3c3c6876b1dd21ccc3a881b30f5906a62cb8b0483271e3c3b583070eb505f6018800f035210041f78567018205f40578be682fb00c408bc7610ed6064c3c140af85a61e3a047c7610f1209343b94031811e1e3c01880af0eca067c16940a9800e0fdc05440af815e00c42a980c1022e049e10f8764822f02bc018855301820fbc10b805c815f00c42a9878f011e0e3c1c480af0bb6141c16940af815e05f412e80c1068e023c00381170a5a0aec02241178f1e023c1698030815f00c42a9817d0372023c060838f07120e2c33e8c59015e0a842ed81f70a0e0f9c29840af822e0a9c14d80af065605f4047867d06aa00c42a981b90182001c1fb8239024e01ba14dc0310aa603040efc3130ec9045e0be81b9018210dc0fb40af811e00c408b80af0642154c0ce80c107de0cda0dac38f07121d1208bc401071e077c0d08607022d02be16b817d03720304003819d0ba239e40fb4031868202bc060878f011e) (ReplayFast.packedGroup 6 0xa8c14e42af8fba2b2a151c02505450aa62198ee1014d0a8e1f38067077228ac05387dd16750a7600c8bc08427057c1518025042509562db887884270f9c20b8af718062f9414e8411037a1adc59d86fb00ba345c3628213039609545f642a3882e057c00c802500462a645518a8d14ee166c35b81290df62a6c3628bb8853f2c042cd8b1e853b300c2cd8be484ff35e424d421d87be140c29d419b8462099c13583670439063e1ef81f30b5e14ea0b5c3dd004e10cc0278d9901aa11b48368cdf192e0fcc0f0852b0a4a3b84366849b057a063c059415f833605ac0af8a97003a0f745dd85bd01aa09fa003c0070d410a6e003844e852f001c6d44295800e0c2205ec007017902ce00380b28147001c0514293800e31f2148c0070c5d0a3e00384048517001c6254011800e004213fc01b16b5027e1ef85030a9a07b413a85bd1a1a0e6c07c8e2107e20fcc7c1809f05b20c8c6a98dbd0cc618fa13ec3df0a0610e213ac3df18d901d60e581e103ea09446a1807484e30f746f7426f92c22eda12ec4170d2a1b9437a8e9a84b30884801836706e6354c6498aea8497079470d848b207200146ff8d2282d705ac0cd4243841e3c7a10ac1ed09fa168c7de41f989fa394a0e6c1ed1e7d066e0cd8aee821f079443d82050b7613f474f8267021e090a0dcc0271b2106c679a9036834f07cc1ef85e5009503be11180ee8337069c0d881cd1f6a2eec0dc9043033506e62078d99066106c65e781cd190606c40dc8213042a2f0a0dcc1f9039a320c0dc81a683f3092c0e6c1cd03f22f24012901f177507e60d381f90399095e1b7826a83f32f240128bbb03af36d410183e702c107365e181d703f20732125cddd034d06f620e81bc84830ee410b421b8d261b8c73984c11e05085e72e8e951f1903be17284a70282380c34a86a501dd08560498bda83fb047403c80d51fce3a146fe41f9979236fc5c641b183622cc20efceef0e91075e0d88bcf17922cc44c48bda83a3138404741cd978606c47ee8bcf17922cc45ee81bd99023a5435b41b182be41440d841b3840e05f20d8c1b1034e37942198e6b004e06cc0338a190ad106d60038e6317d506ce21a81b51f5a06ca0dac1b1034e10d40da81b3036f001c6f2841118fa03d402d41b58362069c21a8b8b000e3b341108de5026a2f245e3876d05ca104463e805b0942040c35d81f8836306d40d88fdd034e2f0c6c18c830aa62f740db81210373331c10b41b79716129c6bb41b5886a06c42a981b381862f220d8c1a7036237745ed41b19fba2f3c5ee8bc3179220cc35b41a782be2a5a0d1c2250a7e166c78385b10dea333c35c81fd1fd5066e0108b5a8327185c7f9417d886616bc1a1805d07e63b820b5c01f17910436086844682bf005c0b58bbb20b2057a0a9c06702a504160828dd882d700645e44169840608cc21981d682cf079c0d385330336403a0b2ceb313d21bd43798ccf0d721b8c2a08a7f18de364c75583a30c4a17dc26a845082bf2e0c00b8bcf02be05940b38f911765059e5e7815f02ca05a42ce816682d305940b387310dea333c1ed89af18b9059e7c88bbc82cb105c21a8bdb17922f0c0618eb31f3e2cc20afc15f1705058e37185351f5d057e0af80171b7e2eea0afcddb179e105c1de8bc917ba2f0c35b859b1375056613d829711a5054e0038c15081e01341198433080a103c1ed8e3718ba18dc70f413b8b36026a093c49f0182127208bc421179d041621985a30a8e08cc10281e71f85026e11281cf013503de0038cd881e7182416b829481c70c8c73640e18c1232aa060c6051a4d02be74a8e8e815300cc7608431044209041da409f861e3e0a048c87b180d023e29f833f0aad022e119871e810f04f477540858a4a1622041c4170caa1bdc1d24057860a0c5a01ec421187900c63438644801f0484794400d9a7e14ea003c007007a00c4200838f071a0fdc33986690122003428485890f1a0b3402b82730c06003c3c487910ae60cec041835d05e6021426c85eb0c4209f43aa87370eca17c40604085855228dc7b481e7200e068c29940838dba1cdc0488f770f19003e02b8031000e19cc01e800e80af001c01886690f221e3400685090122001c01886690ce60cec02b8765015218ac3c4876b0ae606da02bc78d00ae1dac3a7809106761e340068509000e00c433486730f1215cc3b7827d1dd21734399870f0eca143418a875880af024419d878d0ed60b3417a8f70801b1e340068031000e19cc3c4400d8f0a185c00680570122001c0188669071e0e343c8876b0ec20cec77481630e761b2c35a876504ea18cc18a85eb0ece17fc08b81d080af003402b8617000e00c4334867308020e3c1c683f7053a163c0448cf10eca0244018831504ae1b2c60240578122001c01886690ce600f40478765053a02a43c8876b0ae20cd40de400f811e175c3b2400d800e00c433480910c2e180c1c7838d04e617ac31980850c420e2c00687330ea21e4402b827d1d221d9a006cf770121001e041808b001e00340038f5d007a00c473d8fdf010e1dac13986030db61a02043c03d0ee61e24043803107de017402d832701520bd404f8c26810702bc04140c181c61e0a057c00f001a001c7ae803d048a00c4043876b04e6180c36d8d5c810f00f43b9878d059a00c4774873f193a316c383875d0ede))))) (q (q (q (ReplayFast.packedGroup 6 0x2a041de81b5045a099c5878ea30a06079c2d781630de5099e00c8a80845b154c5408435018600545878fbb15b106d654081b505822a020dacb1d0b46151c219804f0a9a273437986e31f5e00542848ad90b1200645878dd31bee11a42388d9a82db1bf435886fb0d8a10cc0b6417d82be06d40be8f9100ce1f741db83b9077a294c55781ed059e3024133823104590b3e0f684170b3a315418e422d87ce39a20becf9100ce05f40e9c3b707720ef45a48a53014e2aba0bec1b500ce05f40f681d3040621ec2d7826713ce08c4116824b18c2354c57541d380ce0b3c5a48a5303a50b3e0f68435198a2d042ce8ee30dea333c6898c6e82fb05940be8255169105962b88417059e29445268aaf181216740b242cf8aa60b2e21a80c304a9090659380c3173d06d60af82410369099e0f682030b5e099a120cf911b7e0b3a0dac067036905f6101817c836b06d46df8b50836b3e4421a8dbf14da059c101834282cf030c61a415980c605640b381b51596090458f8503042e0ef454081ed20ba2c0464089c70d2909065658b1f04822c3a0dac15f1f220b2c18381b504820c2c60482031b6a085c1db901f02c10c2e0f68597082e3204113869b0e062bb42848333176d06d612081b5155d0c1e7578c3685972d245a983b91f1a1bd4667825505962d041018a7303da348c70d42cb877226020b3c15900c60b2c0b382f38bfa2c720b3c06302b20b2c58e806302b20b2c27e8b1f15962c3c0de8b010b7608140b342cb9f22057c64282cf16a10ac659082b115090566031815902be10d458f842109922c0414f82cb12fa3caa165cb1d05e62c7427e84c90caa1bec3628bb91612083c24b41599f220b2c2a9815f086a0c1c2cb842102b23cbc37a86fb0de61c0c371830b10ea2aba185cc090b2e105c1de83a3061308942018d92860f10d461b8cc50603006455f42cb9f2210d464282cb18690bfe00a906d15b10bce2fe8b0e85df21ec55f42d78822103c61a42cb80c2020c06142b19bba2c4a14dceb30393129c7ce41a98d0a1af437d87151f1a3fa41db8e76831f20cc79741598842030a0a9c1af0b9d01d62ce81a880c7057c031815300ea0b2c0e480670562107c2d781f302b20f6c4e684170a821d2c570818f09c213cc70986950d2e333c373855b2076190439685091c920e9c14d8475190e19f432e86611b7a390424d42b185462a020acc15915ed072603181530bce01d20dfc7350add01d6165806302a6105c21a8acb05622a043b68b0f05ae27341ef8067086621ec580859d004e057c60a816b09923b6c37d86c505de01d402480cb01be38f46978d43039216ac0df42ef89922b64570887b16023e9476d42d7963e21ec16b8b0080eb009c03a42d78b3a105c63a8413044a1af4284825f0e2a072c63884e1176d0b2e03181531639095e2cb8e2e83ff2cdc43d8be082db009c68c8cf7044204d412886ab02d907760908058834f2d543b68c3882a7054c0af82cb05ae095c0ee840f1a1a0f7c03380931c5e165c0d381ff03e6360c0258103016e13242c541ff8a8213842078a351c2639fc34a8b991c6e305466786b91cc619742ad81ff0c820b8c31f41a79836069c0108b8083bb103c68684e100ce28ac1778be503e631cc014802b1c5e16542cb8c03190e09ac11881dc85df105c2ce831c84af0b5c04982ef082e019c71785950a8200945298c0903e604f43ee8da5076e39a4110825685df3abc5f942d798020b3c1ef87e905a700845bf42cf9d5e30d2165c15302be019c16582d105a60f7c78b840f1a1a0b5c1678b41034e0b660108b24859f21ec1678a350b2e029c60d42d7881e343427084171fdd0b3e01382ce85a70b2c20b8067004a2d2443d8c090b3a294c1698c3718ea0894342825f0df6072c78383b71a2d0b4e76680a704420edc4e742d1886a2cec43d80270eda2f945f9859d081e0f7c6868f17059f345c02285250a56121c44888790742220a165c067086a29b45a8887b004e1db460c8c35081e0f7c68680a71e2e345c0228c490a5612442cd84c911110abe1198192853b20cc2a44153853a057c0a982af05462abc2078e250593008454942af85462a820dac3bd042d054e14e8435055e06d400b899d15122abc2108153157d06d60af8017154e2a245578abd0b3a3cbc37a86a5081e01340af806710662afc219899d07b638941cc8a93036a03a454a42c1877a3e5a157caa117e6103c00a8e2516c50aa61128e6484131514376417380322af2041cc4908422d42031c0630106394457b8ddd02b30094587408380c6057c0338e5115ee273454083bd0552020c58783db081a38941ca820909d204cc56c846b02b22c22041c2af02e61424264808285532a0421a8b1f08422b2c151c3bd0fb9095600c8a88842700545924069985639745a24063842609540af82a31bba2c3c03383e70b46151c1548ddd18122d24264806916e627bc610811300c501a65a48c09025201a40318c2080d304a45a4879503fa1b7c171813d00d10a8e15182bb95020ac600b8af68547376c71d8aae84ab084c12a8ddd161e057c0338ddd186e30245f982a302622d22151cddd14a610441f3802710ee345c02e8fad008a2dcc0f085d1184239041ad827b035e214a12ac21305462c3c540829f07b60ef412a42a39bb630245f98c3702762aba109c15f0426) (q (ReplayFast.packedGroup 6 0x4646b18e0916a1067e0b18023019a0434029839f013e04647048abd1f22006461a4163821a014c1cf809f199a0edc67d816280470434029839f019a008c063c09f00b304646da40238aa610d406380c300b2074c06380230369031e029839f013e03346b1810d018e3e445a440c7818e05f60868cfb076e05f2086c059021a0ee40cf8bf300422dca0cfc053073e043404f83bd03be067c6a6810d00a60e7c04f83bd03be08740cf41df80a60e7c04f81df1a9a04341de805905922a820efc39f00a60a1c04f41a79eae35fa0becf91021b05f408680cd00b2014c1cf809f1ac60b620bec10d019a014c1cf8b3b1ac6027a086c053073e027c086817d002e009406681191b063534557417d819a04640868d8302fe00645f9410d821a05f43a180cc82fb05f4604410d904e03340868a051831043608681a710de31220d3ca05019904360d3810d1bb6005c60041a7834e04320cfcddb1579043608684111832033408c810d07e203ec20883f307da2af40acc41703be1da42ca8ee11ae61984758410d8e320336029839f013e0434641824102b203345ca82031731033608680cd033e0434066824102b2360c0818be510f6111c59d4159821a03340cf8158850f154c0e4424180420a1a0acc1590aa60904086428782b20434066805916ae0a1c5b4887b0e962c92143c1910aa6090612281c882b303340868159198e08b66ee8c0082b3008408680cd00b237745bf40cd821a105c0ac80cd028a3ed46c18103045a00845f68ba5172908b608680cd1b06040c0a2815900b2105c5ab8ba516d9033608680cd152a005c7c88b94819b0564086822d019a3e445f240cd882e0332116c02100b2105c5b4829b152505660ac822d002a2af2116cddb0219056602c8a9316fe321400b8b62821b014c1cf809f02b22e7c02c8b73045a090443d814516920434610424182b201645b98b9f0482105c0668c08848330d4642802117e508b60ac8aaf02b2016400a8b72833f320c1ee8d71033e317210ecc8303aa35520e4c1d51f450566029839f02b2027a0c3c4111f5a04b402d4159830e36240c381590aa610d406180590392074e0118b248393209c6668c40836b01644138b68830f0164011906482ff3534550417d804a2f920acc15900b2008c6428b7e82b300640ac8d4d1ca22af20b6ce5116fd05660b68aa71732306420881591a1e2d020b6c16d1a1e2f020b6c16d00b22a245928b51167610444cf805b00ba2d1413d83e71cde21f442a416d82da05046ac815918ce1a5c20884c70dce2af478180db147505b654a80db0e921a5c34986e70de63c0c32a84751a2105666ac86950d4a016c0818cc8819b16740e4843c818f209c604409580b6040c0b64069850e39f202cc053073e027c02c89db1916104403483b9186901a6029839f013e322c02c82d700a60e7c04f8159191610441f983ed00b201a409184350eda2d440668769012a1bcc77186550b2a131c7708d73030e0d2c1f380c682b305f40348dbf02b22f0400c815882fb056402c817282b30164029839f02fa027a04ac0cd02fd01660da8053073e027c091815900b2322c03481d3019a105c1db8d451b3e025419183191436061c09a84c71ce61a4c379843f0b2a32ca0e9c3f307da033420b81d3043a1bcc0bfc6930dc637e47398d611ed63d5409a82210a12000c014802b02fe164c4718094843b10ec2638ed283a703341f38d44836b014c1cf809f02b2276c09182fb0aa601a40da8025199a0b420daca53169233e40fa8d3082b3014c1cf809f02b22e444ed81b5034f006471d415980d239d4029839f013e048c395815902c6209c0b2cc411811058e1dc83bd155d05660e9816480d3014c1cf809f086a01a40b1815913b6322c20881a718720ee40308d4d183a08f4111884882c701a40b18053073e027c091821d1c0a353455e421d9cea01a4029839f013e10d40be8c8b082230640b381bd16a10566034816302b22af20bec2d7191501a60be8053073e027c5c8806902c608746a68025154508764ed8d4d156105f6029839f013e058c0348553086a306c55f89db186e0ee43b6817c80d301a4029839f013e2e440b18e75043a0edc1dc8d4b155d0876116887b036b2f04557406982c639d4029839f013e01a41db83b9155e302467f8e6f1692068e0e5834880d314fc2a98417086a3e34379821700d2358c7ea824080d33e343798693168208746a481a300d1058e029839f013e058c73a81b517220a8c61b82c1804a300a151c053073e027c2cb8bd11c4d08b610b821d9692009459d41b582b2058c73a81b5003230da0dac053073e027c21a8597036a01846b180c31f1e389c2fb859713d2142c30883bd1f1a1bd421a8241149a005c22084ed095212ac6e641b5836a00645a441b5877a3e34379869318f2006460441a3873e068a0bec82716a5058e0ac8053073e027c20b8e7502c605f46b181b513f230a45d78543094e1bc435f9048836b10d40b3417d88c62d420b1cc4902b3014c1cf89c1013f018c0ac817d02be058c56581b5150207b410a8b1d045a1bcc04f85af0fba0ee410e409f939a019c580809f0b3a3b8c587422d9c522b2a10ec21d161d06d6031815902fa058c56582a302bd058e031815902fa10d40b1887b03da08540618b0f0a06409a0b1c06302b205f420b815f00ce) (ReplayFast.packedGroup 6 0x14c106410f803e008207ccd3f15d503de0f68a7a8043008c5be8b1b1b7e00845fe4057836e061c4cf841100ae0a4a066c4b109ba1174008409d8ebe1e1c12687708133014407b408194821632034c09920e201a202bc433009e009c7668cf700b608d407a812d02961374008845d01010126208805c804701240098057013a3eec0118ad70091031e2a089d8813b008c024810f02d5008e02b80cd1f76031c1cf8131019a012400f80570046057404e8049018e007c43d8b491c560152066c057018e03340f29056819b031c1cf81310092006c07c80cd0092007c5b58e2b19e903e602b80c703ca415c063887b0092007c5a440cd80ae031c0f2820101f2031c1cf813100920334063801f023e04444fa811500ae09140bc81e5063615045ba85af04b2368c6b0411580ae031c10081e5022a03e61ef850301f1047e02b80c704020794066804904ca015208ac0c70092007c43d80d580362c8a063c057039a031a04ec1150083040c06a809d1842035408f8040813b0f742368ced013a335c0d08e86818f012400d8b690092006c0638057034a2c940138274818f031c06641319a9a057a066c0cd00ae079482b81a6819b015c0d3850320da069c09c80cd00920e7c0da81670346057c6f0813116a106d609c8c18834f04e40878c348273015c09c820503ca40bc0d3416782ce033209cc139034e03340da83b91812150c02b859b044a06e45a48c8110da3cf434a8549096a37d20b3c049082e166c2a1822500aa1a3c345868d0e061bac37a81670b0106d608789d71811069e02b8271034b012400d810f16e5068e0888b7e827f07b482a40cd827e033409c8c48827f033413e8056813b11b406a809c827309c402b40cd821e30d408780cd186d043e00f8048819b085402b409f89aa1a22024c39f0092057404f4075894a0822031c20f03790126011804900c62b2a024c049077a033420b825d021e364a031c075048a022402b8063073e057c0388d4f0b660e142688fdf13fe078c66e410f821e3bfc10d86f2821f12dc259822c819b033400c810e819b008c58e807500c60e7c0af8057019a08142d481e51d2d043e0da807500c6015c0118dc1161d01d601180490cb2008c03a8049077a015c2fe850320da043c4138b1c821f008c00a8ad480930e7c0af805700462a040f680db07ce012406cc02907ce036c0d387ca80eb008c56580d90aa6008c21a80c3161e01d402b80230a060bfa06cc07500ae008c179865880eb018c1cf815f00ae008c4e689cb15960364540406380462c7c0318075021e06d42cb839f02be35340668023034a2b2a087c1b5021e21ec01186591501043e2cb80570a0621ec0f3802307b62a0470889e880eb018c1cf815f004601d41dc8b0f00ea0ef41db80cd00ae140c1cd839f01b611946d98029108501d603a8023021e04e410b8ac482733e34379869300463204565410f80462c0c4378acc80eb008c03a83b7077a32dc540407580462c0401181b500ea105c7c686f30dc60e8c37d870306121bd2031c023163e04e409f80630032068a031c023027e015c031810f1501018e011805709fa105c21a839f00c60ee411f8ac715fa07b42cd8c790d361c0c13740638046018c4378b00827f17f402b41398272006402b85fd034504e61cf815f00ae04e402b802309fa2a14011805706fe29e41cf843504823c1c37d87030d8a166c20b89950a120dfc53c85b70a66072c09f4241876e37bc11f422d942e39ca0efc4d11d3106f62d28f1c82fb0bbc5a94057804605f402b8af6834b0ef420b89e90e621bcc34986e31ac239cc1d1857909761304749406380462b2a02bc01700ae0e7c0be806300463534540417d803e004c02b801d02fa2fcc0bf8e130d2e1b9c3ee83b71c5e165400d8417154207cc5b1903b08da035413f417fa0ce2cea0bec057003a0e7c0af801302fd04361c28dd080af015c086802319d5043600f805780460e7c0868057037a05f40318af3034a005c53c41a580462c146f081a5158905f602b817c837b015c60441638c9619f202bc163003a2fcc0b1810d1806015c009822d1541015e29f859b073e015c0af8f2509c2006c8368b6280af015c6f0904e80af2cec29f859b082e32041138a550d2a1a6c79e855d0d1a333c22086c51db601547f5862904a63d642fb805682c7058c0d1c023161d058e0d18163073e018c0868023053e2c7c6f0809b1501068e08681df02c60e7c031810d0046068c01d81bd02620ac20d1c0230346005c53841a387b6008c120886f077a2a0c27d85b7034614ea120c023002e0ac20efc0230b3a2c7c565853f1902089c34a86931e7a11043798167896a1522086c167021a067a0b5c013155d0436086816703a600740ef8067167605ac10ec01b16c5077e6f08b3a83a700748274167821a008c0b38b0e837b37746f08acc836b008c58e4167873e018c0118163002e03346f08aca82c7008c57b410d82c604340b3819f803a2fca0b3c16702fb00745f24167803a377420b84ef1801058e0118b01021a008c5878ddd01262c72086c10d02c6007455041638026043601182ba819b008c54040c7882e13ba011c053073e04340b180cd018e008a0acc16716a1008e0be819f02c6008c066810d00a60e7c04f8a05023206d438c8c19186a0fb41f883f3037a03ec0ac8c48836b))) (q (ReplayFast.packedGroup 6 0xfd42998517017a17640188467007232ac0d380cd08ad00c602b84fd000e168c12185471e3e159c1f681a50a66145c6df8c9b1dc21ce41f880210156154c108819101c234a42e482dd034e3f2c034810b1e0200c2070cce9019211ec75a40bd834a14cc28b865d19363b8439c854d0bd60a3405e80e1001600e40d380ff019b05d46944039819a007c01c40bd8c1606642e480bd019e3ad20aac00700ae13f4102902d02de015c4ea84fd0b46079c7e282051bb232d41b685871e6215342a980210156084432586770bd60314233847b093103be15c8162813b17f402b400780ae08540034039960e2b240778afe800f086c02b8dbf042e0084055854d09fa168c2a98211184601ec327864b000e00e40ed8163013a198433486f9032e06740ca86910146055414b81850285065e7538139037a1d8c0cb8325052e06147e5409d8b46085c02b81db02c6086c6df8021015615342a98211013a067434881551afa050a04ec05703b6086c6df821709fa168c6be809c82c70ad411c819282ab17ac03f828b1d063d0a0a1cd2d025e2a3a04ecea71b9606f47408cbf1f9500e601080ab0436015c6df8217000e01ec325864f1846153427e85a30aa608442a38fc50a7614cc2f58517007215940a186610cd207a42c2809d02aa01446f4828e82ab34b409783290ffe0714607409d82ba3a840dc828f0f021dc404e878b0f7e0d8a0a1c6811afa123c24481431bd2117a0a1cd2d02aa04bc40387fd098a1faa01cc81f106220ec1268c10800f01ec10d8057004202ac2a684fd0b46154c108800703b6192c2a386e11936068417882b3056a058c1fe8dcb00fe00e4145400780f6192c327821b00ae153427e85a30aa6008405582111f8a14ec29985eb0a2e050c188807f197a151c37081a10566001c6e541438a8e002c64d81a10d020fe42478ea880f7008405580571b7e085c10d8c230a9a13f42d185530422151c78f856707da0fc4770867d0d06198432e8c9b0286067429d8533091e122428b84d1037601ec22f85ea80f70a341448133057a01ec07f41bb825e06ea003c039000d086e02b84fd00c5085e02b82050b463612087c10f184d08463b48a58841f057c5e640b588f602d2077c0ef15bd083630a86370bd6116422a849a8347198c6de40cf81661202055c0570a8e10bc2d185150d9a08340558273055a275442d40ab8b4610bc2a385150d9a171477084fd019e02ac334866b03d2068c0f586f908fe0b12106c5a30a8e015c27e8dd9085e14547cc808103b63b520d2c7390349082601683d1194107f601681b507a2070a0e2c4c91785070e70c8e71057902863f988030faa1fec3fe82c7014106f63f7882f05ee20c20ddcd370fea0ca43fb880505f23012018cd370fe620143f687f5058617ec14082fd0c4e00c20d3c00b1c4204040d08639068a069a042c415010906e622c8455093106de17c88af048e23220dac6191fb5058e0b18ddf0cf9069e0dd858e810f00cc04389de834b071411c858e828721c40a182f9060621420d1c6830cba377a0c6c35706a6163a0b7c5a904621984740411189922a5a087c4c9178d02167e38e191acd015e02b8111021e10bc28a85a30a8e1b34770816f0b4610bc2a385150d9a0214156885a82df09140448034810f12141da405780ae00840438bf881eb18f41764085810a06340d14085809a1044703803301ea05ba02bc08700ae008404241a3809a1044703842f0a8e033c2d181a2831b01342088e07095a12bc21785470b463b8465d818c8343326c7b382ec82cf169433d4037806e0202043c5a30342059c043810f009a1044703842f0a8e033c0d1c51502de070c04041a1821e01342088e0702ce00cc0b7c42f0a2a17141da863708a5059e2d1842f0a8e3b84087804d0822381c25684af0aa61da40b38cbb0ad5059e087804d0aa61da40b3816f021e10bc2a38ee1009a104470380870aa61da40c6c537031a193c6f4418d885e146c26f818d010105be08780f5809a1044703805b01ea31320b3c42f0a8e168c77084f909e2158c6f48e06827320b441782f51061043e02b810f1542043c0098af6821f015c087813902ce0de41f54167802604e20a5c3b71df104e602b8017150104b60928284810f10bc2a385a91dc2154c3b48d690a2a0f3c09640359cb200d4043412d84623b7c043cc5113a5021600b8ab280af39140888e4500422fe42a98769010e04b4766823500ae10cc73581b70822009c02785470b463b840428e4282633774603406f884601ba096ce45021d021e7228086822b00b466141139c920ed2004c00909b9021e0438111804230ea043c021169a04544f7812d0042036408a8e5102be021c6118cfd0221021e611815f0222044c0438b7704461a540fe86b91d8d0446264813d02de0444356412d804204547288c10823f1a4c1118eea822b043c0108bf882231a4c043cc110446021a087c01d00422c5206ccd5f01b21aba066cb47180e307c0778b9c80a70fb41fc8e0d0acd00860878023163603340108dc100a503360668023163503362af80230199014e0118052819b007c00e8bf0810b168c2a3828f019a18c431b80850acd008601180211636043e011810f1bb630c2087c0231b7e2ec2010c0210046007c6e48c3080a7007c61840218046043c61885a30a8e08442fe84610042) (q (ReplayFast.packedGroup 6 0x156000804100aa3e440118ab3002e2fe2053c4f70986288a02ac0a700aa010400083c718ba1384207859d0832039463787150d26030407180f395123a3455f40e3839e1d1c59d40c198de1c6c363825105ce08945a940a78096010202acdb900830004020805501fd010600080230082015400e8bf880ab038c016c02d079236bc0538e3901e5010600080230182038c2ce810502be3cbc37a801b0d1a015467a839100822dda079c48701e63eca082cd2501c5030600080c101c503fe0118b1481e70fb41d740c181823784011841909de2d32060c59d1a4a03046cb80b481c7000407180f300462c541e28067083203e476d86fb0de61c0c3498aef1c1602ac56589df1d8214241108425163d03e62648aee81e7000407181d30832004c0888edb0dea006c34680551ff22a5c549857d202d038e00080f301c6008c58a823b01f103ce00080e304760f1426880f901fe0f14268837d1fbe32cc079864d09e6272c0708dbd1ec903fe10f8efa81f3007410e40f38a7614c46fd85151b9d038e071823b00462c54011801300362a42071c4d1078a140c6db823b089a03241f683f308d6119482a8531038207ac0ed8515014a0aac2f18dcf0cca0df475e867a816b036c26880b51dc900060008c42817f264c42380be81432d3c21380a0819f2ff413d8b7c806305241748030818308643db40bf88623c2c4ef8483090e135c0608126816706bc0bd40a79f120fb41e489f70735012e42380b28003012c7c880011572005c5fe40a589a2153c2f580ff038502862778b4e80972b4c000c001017a0282002c3df1e2e0134357846501b6001402540a1800229845318c3b0142024c5a740a1881e38dc1ef8f17004e345c6f181e11c8212440d780fc800304fc07180010b32391462240818142146407c40019636038c2cc83df0002037c0538c45010240740238a611aa6086440f81ef049a0d1c41840818196036c1ef81e1010212442438a61014a0ad430a815b04c502962438491019634fc60a80a507da1b340c685110346098a052c487092238dc33180fd014a098a040ccd7072e14941f683f30101029e2cc81d907be3114053801d144d012e0678d7e8003038c2cc83df008a012c01480011a1a0e6c83683ed07e603cc6228ee114c23ac436685111dc20f7c022802900763ac46de818d0e721c7c10c80be80030f7c082804b01c61664292810b08ca11b40798a63188a29841ef804b03ea0114014802b00023ff401d8eb11aae197c1fd821919720a5405fc34d0fb2202c4188139017d042e1ef8045005200047fe839709360fb41f98619019e17a475886cd188904160138de2816b13443e5820903c200b430c847d01f233a465980fd1c6e32341f680b48203109c27740ff99d203f2071c3df00760e4443c883b11260f0c50480e281fb197c34040f581ea25ea071c56f0c3e186c77485ef111a0afc42b80e3112903d62b7861f1dd225e415f8ca312e503be1e98ce481c30df407040bd881e02f2064c3cf019211f46bf40e59b6e0f1c20a89d303ee0a84055409d99d20272070ccf11965035e2738c6e819b089c57640c5805a120c24883b30a4a11ba059c04d081e10c41e38f1718ba00cc1d885131e1602cc24384ff01830a44241867b0c6a083414740bd9a1a38e47c440b5879e153c34f8f3908f214642898cf10d060dac1bb81fc81570f6c6ce8515085e186423c8531182a36c46ab40a3878e317a050c47913be144c4c98cf107760dac241867d0736197c6ab409d8c8232ca03fc415010101f6511869d04ed01ee5fd8c2504f62dea02bc54300ae31d2031c23d1099015e391858080a710a42a182291b1901461e781b5038500e623c83ac8063046c07e4021844a2132005c0f5191e01441474007800e02ac2a980210422168c2a384331dc2015c082854d09fa00c439c80630016193c32586770bd6014c1c382dd05b60b540d6856503720a4a005c0570156008400381051b7e13f403185a30a8e10cc01887391e3e014c1c382dd0b9e1724710800b14f601ec01c816680f7083c0c88489091e035c09984e910061fcc05080a30fa9014e2a385a30156154c0108211000e10cc0188ee1070608da018c0ab0aa60084108807b0c9e168c2a3800708663b8402b854d0c9617ac27e806303421cbc08287991b7e00c433480530aca0a4c25681b91d42031471f81431845014e3348053041e20dc418810f06b63042029c79900a607ac37c8cdd005e01f475080b480a710cc691803983d231fa018c0ab0aa60084108807b0c9e168c2a3800708663b8402b854d0c9617ac27e80630e5e04146df80310aca0a4c256845d0d0200e4268812f1a6e0ca46084039809e1be4017828a8063015c00384fd00c6168c219854700f6192c0d08571107a20c4420882f10720b342f8833b0c5633ba003c09d0a8e015c27e85a3000e05540188063061a19ac0d280ab0aa6008410880ef0c9e153432585eb00a636fc01c405387f201fc08080cd00a5028e2fa80a2817716dc28e40b38c320302034c2ad00d102960bb80a4814702ec2e34069856e0392018c0070a8e055402b85a31e3e13f42b383ed034a0084055855304221ce4770867107ea00c40ed81950df2020405980a30a521272018c0571b7e055401080ab0aa608442d184fd000e090c78f85470ace0fc41f681a51936) (ReplayFast.packedGroup 6 0x40c6418207025e057c0118c3f0b2e06a4093904300062ddc09a84c91e5e02e468a412f9906081c3a18126825b39dc7f44127804630fc6118ba303524122087c10d01ba00440878e511869043e61b8ec10442165c20d84db1e75043606e810d021e02f2092c023168d043e0558023187e043c6ed8c3c821f06a46bd410d81ba04345a48463186d0436207810d1c96084a086c40f1c96118c00a8b8081bb004c06e810d0112008c58589bf14b90436044803501fd0396072867c81bb413404480dd021e004c58a8b1f086a10844e6810d07da170c1c28b971afa18b471b410d963e10d421085c3070a2e5c6be810d1f4e3b22087c10f01b902a678583b7200a02a2087c089021e004c58e811b8b76042a087c013163e3b0411085970836051a085c4fb1f160f14206854b0a62185c2898dbc81cb0d44329832e81bb004c5658463163d02fe2d580e4815b001c06040558b560152046c43500e71654006406d88da01b2027c3c5009e277a036c45b01ba04b2005c2ed0c76002a027c3c508da3b2c1cd85210a0607c2001c54303f63efc11082e300da01cc001903e80230f1c4ef8033009e103c7da8f1700b6392405f8c4c80133b041158d95189a10c4019804f081e3ed44ed8d8300120044056808d1e160ed4291839c806b10bc1e2854f0b5e145403586cd006904165998007166903f6218803308fa01ba070c42f079e153c77c40db8506070a062c1e70b5e274a059ce4719a2288a021c02702a602cc02140c18b56003205fc08d002102be0118af480c7092403140ab80462d32042c37506d20af2040c023187d00360008c19001a02040428001015e008c0258c10801b0004057802318222d040068bc3038a0204042840f1c962da40558aa70172360c081858a815700040118c11001a07140408085081e3e440528597018102160008c090002003460b8bc3018602142648b4101b62a9a042c0c30002003404280c5182d00360408001001a103c60b804d0112023c1e28c5d1e2e11ac05f8b41078a317427080ab18363fa435387150d263b7425b8de68143313469c8cdc810b023c60b4081810a02bc00080810141036e09e8d8a8143023c0448165078a2f0c3f280ab1682095c60d40818002028405780850112038404780db07a23c2c23e89df1326009c04040e1811e031620c81c517862d0409e8da701c102160008b010002134407e80a1001a04141e2837d09a23f7c0448b69018a0df42688fdf01122d0438b8b99023634e40c18149010a373a082c3c501a211b424f400d800200340b240fd815e0004047400d8002003405740b580462bfa006c00d011202d404740db81863022006c089001a023a057c001182d028600080a1015e305c0e28b0101b630140118c11178633d434686f501c33cac05240af960202bc06dc013154d02be60b80890046302405a8c10814b391460d40a18002007c580408f8046304203ec993148d01de253814100f900e62648038800b35bc6f5807702b500060008005011e30d204fcb170a91027663c8e950a91023e0028a65000205646218173004630f4047810517b600e47228c48811f008c0068c3c807302bc2a4400d87a2036c2688d7f01921f2c2bd8479001a0f4406d84d10af61f2c0648e45134a078469f8ce9014203f407081251919003638880a11b420032002c001011e001420c859d00722944526809d17920eac79786f50df6333c36287031e4e29fc2fb80a51b2626545dc84a50946027a052c3ab1d5a2d240118c2d1f3230da04ec59d004630b4052809d02162d246b18c4d173e352417589f11841042e2ce8419104e071c1db8e35063902762ce8bf3013a097c0e78aae814b088476086de813b008c6af8c2c80eb2d847228b4a807300142ce80c3014a00e40118075013a2a245a683bf1fe102762ce809d079e21e41df80e382223ab204ec023179e132407140758b3a1064011809d166227844f28b4d09923cbc72286f50df62d4c66786c51e4e364c03a8a7f1772138c2728f94813b07b42ce8ead0992057c4e98fbd03a22f7201cc0a5018600146668255004629a44cd899d1566032401c8abf047a17e43cb809c814b030c00280a5004a2a845348b3a814b030c002859d004603640128bf916762eec79786f30d263a3c7228c0280731454217854d079e03244e98039082a14c40f5850101490286341834b0cf5023e002808f0002028405e40f580462c2a05ec02318590286002808f003e03fa047c0a1000a167400080bd018603d408582991596023c7228b1e821703bc05040f5803e02f60508005000210645b084ef1691029e00f82668143001405080c3003e2a045348aca81430004587800102d501060538550800b028400080c3186100060208005000201fe0118c3c8083010405e8041081e001400080e517a600040028041078e3c5c03f81050fd2222424887e7157a2dfc05c8bda80ff0f1c67d81c880ab145403f4041800a00040208e4501ea041402a829d164101560028055008104162648bda80ab349402a40f58082001453280b481c31a046e78357030103164ef8f0b0a2611e40704055803a3002020c005163a004c55e4005818a01540208001081e34342708419000a3fbc0af40e380463ab45a640c5808202f402a40c19f123ecc1e4839f00760e4472580c512ee0f04374873d01e9)))) (q (q (ReplayFast.packedGroup 6 0xfc0258a80809f1bec379870300831a4c020404b8832002c00480030b3a012c1e2833318b9012e0068a88807f00340258a80801b00c40068009000600fc009841900161674027853f159631e404e82271e7a1a5425a86ec809f00340098b1e807f004c0068023010e2c52006c0090006002c1228553086a030401f800d009e003420c803f0012000c122824900ca1a5435c800b0012000c1548c36809f00245a4403f801a00fc20c83db1f22317427080170012000c011800b0b3a0c7459c403f881e00240018245017e0f1c62e84e11b72003400480030016167420c803f01360024001800b0b3a0c7459d403f801a0f1c20c8c5d09c20024001800b0b3a0c745a9400d8012008c0278c2d079e3c2c23e847914ea14642848f99086200cc00480030046013c03e800b048a154c21a8055189a27b4006803f0a4e337475080a119d236b4091847305c10156004841917920024001800b0b3a3cbc37d8703132a30da027cf91009600c400480030046002c2ce8055187d00c600480030016154c122806e8017002c018804f004600c400580091556376c21a80070062002c55b80091556000c0338a9d1bde0edc4eb40678062002c00e8a7c8063008c0058c3d00620024011800b1bb630b202ac09b17f100c601885fd086a001c011800b187e002c0048003004604ec5fc40318016002401180131615002e00580311579002e3b480310016015202bc009000610fc2a4841d151501560048aae809b3fd402b4031806201342078db70062013420780090006091405f80090006019c0008c4901363002026c00900060134033803100da2d440c88245078e36dc28183ed07e60154122823d0446212c27586ef037e213a036c0670012000c026806d0002088c0e381cf00262be2036c0131599019e1bc803080970f1c62e89df0a42012a026c03100661b640048003009a00c2031c59b15b61522026c245014500c60048c350062321400480670012000c0268435000e01b4122859b0b6e018a036c01316250136004804d00cf004c58840578836166c04c89d6809b10d400380090106000a018c0091c75002e2db810a8013002c0048097009a2a5c3808009009a008c559899d00622afc033806d02960024005804d0fba2a5a026c0090062015c21a804d048a030455f400b80ae002421a800b048a030c01880c11515002e004806d0016022403c80770366008c0708a8680ef01b4004803102f900260048077083a015c1df80011ea101de058800880df10d40604001848a10d42ca8000806302e40538031012e00640714031817202ec1db80a70046025c02b8435048a030c00c806f0ae201dc08c8ab3133a266c1af8aa1018e2aa4078823d07da0fc43cb80fb0062021437c8ea101b5031e4cd899d00462acc113859b048a15c419f8feb0c821344064823d0f2e3a3467486c10cfe2b741288351060a072c0db4077814e02e404b801900ee2a5205dc097104e029a05cc0a70163091402b82ca814f025c0268019014e2a5c0888f2b015304f432440a784aa002c037806d040e077402680970046006455980fd0151025e00c8057157901be02b807900de263c21a82450186007c5654057804600645598057086a001c18040578032025c2cd80570176063c54b40578032025c2cd8aa900ae2a5c1ad87211e5d015e00c80970b36106c05380b11512014e1138e1d00a6130c02b40b1955227046b18a9301da2a5204cc3b71a15025e0538019086a001c2a9806d001601341038129012e02c40b68a890d3216ec04c8a948163006454b409982420dec32980e4812f10c40198f29024203f45ef40878012020e12289b480b316bc6b5404d801601b40a2807880170164036800900060224041807900462acc0708a97157e002c544813d157e183c34a86b91af5002e0118ab3133a2aa40308431006601344f68fd102220e040058abd0d4e139c6c3817e8017082c2088c850b7e09b40058f35027101367b9804c81070164036800900f22a5455482e5152e021c21a80971512107409b8099157e001c0418abc8133183c34a86a501cd025e0118ab3152a2aa41728f411ca231347608abf157a0bac2cb886504b620ba043caa9152e042454a405980122aa403c808700da0024001809700b22f0204bca95157a106425382e5018d021e0368e5100f3000c004806f803e2a02036c009154d01ae30b85d30bbe141c299405193da0144626404d886200cc4c9804d00d601b47e8405182ae0a9c028406d886200cc08e8079012e0264724808680d700cc2188c4d00de02c4089829680130064001c003154e00240018c088013002403580030046304421a83c706f231744ef8521001901ae004800300da008c608842f146a103c026808905be0f1c0358e371e2e356c24182910c6e346a036c0031836118c5a040098006004c580400380062abc00180090069013e0118ab4806b008c5594009800602240278035001201b41bc8abc80db2afc08883c518ba13843534009957e1d0c0ea80091bae2a545548a89157a08a47198715078e04b2027c089000600d4027811b1579013e5408ad7157e10d418d8a8902e22a5c22d806d009d000e06e8003017a39d4011801516ed000e04480e10005020e36b8e4c80070374086810f017a10d40018dd71f6a018461e8c010106276c16940039b06) (q (ReplayFast.packedGroup 6 0x14e0008bd4809f00045d5404d80022eb2025c0011751011e0008ba0808300045fb403f800230ea01cc00114b500d60008ab880630004552402380022a7a007c00117f9002e0008bfe801300045864003969e0006000801f001e00c2000c00300162d8401c803500460024001800b10f60f9c0ae800f086a00040038b190822331402e805b10ee3eb402181b100f630941ad8852806b000c005887b001e00d2005c00f001610d4000800716a500e6007800b086a00042a98003007203640824009801e002c21a8001000e00240018075185d003e007859b031e003c001803f01b20102007c00f003e000c01f887b00d90106026815e807f003c00f8052801f002c0008003007e01045b080470b36013c02b8129001e3cbc37a86a50095015e023804f000601045b0800b0b363cbc37d86c517722d12029c00b00122d22027c00300822d8406c800b1661012e59280e9164d011e0018041007e2d840008e5100162d02020c00301b20f9c0af80470096345c0e580408097008c0058b4c808f000401f8e51011d0106264822500c500fe00183e7083601042cd80d901fe03e401f89df0a12027a020c003007e21ec580403f80162b2a01cc00301b22d840af400b8006002c0f681f90001002e21a80010072001c00582c08073002c018c001086a001c018400b9d16002a01ac4350002001c60d4031801230da005c00b003a00d45dd400b886a0004003803517ba00040188e51001600d42cd8bc2806300d4577400b886a0004003803500162f7420e80531785002e01a80011ca22bba000c031000610d401c876d16a2010401f8001007e002c7974041800603640188bda807f00fc001843500721db40188041168610740118c13099204f47228c1d011a192421f40418062000c13c807e807f010401f8002808300c400180d9178900e60188009186900c6018801f007200c400480030082011c013804b039a013c72c801b009a2dd2027c003039a0024011801b16dd012e0188009033d011e011800300122d1c08a80d4808300e401880090006011c020804b10f63022025c00300122cfc0f289a501a9011e0018009007207fc00e8030808300e40118009000602445a34039883a13bc001803901de00c400f80410062002400e8be0808300c400f803100820074011825700ad010600e8003001235345da40398062007c02540318006010406c808d006200e40238e4516c22cc4797897d16a5011e0188003086a012c3b680aa807301bc018c0030062010406c808d0072011c380800302be39145ee4047883a000c0f6831d09c2271c5db871d0a12033201cc041011a000c01c8047014a01040474047883a000c06c81c500c900e602080668063010404684350006036401c804700ee01e401180310eda3cbc37a8ccf009e000c21a876d1c8e2cea018c00301b201e401180091e5e1bd435c818f006201d41f68b4715a2346203cc00302be2d845984077808e01be0208435000601b43b68b4080db0024604404f81ae406459e4031804600240018075185e2d1c2648030808f0104046804709923ab402740578012000c5f78e4517e9013e0238f2f0dea333c37980230012000c02b806f1811011e00180d90012057c7228067008e01b45e54047883a00240278f2b008e2f22037c0d717d22f8a036c6b3177d011e0238bba80cf000c06c8bc280cb02a421f40578d2604f43074047816612dc6c740418072010480f81d7000501060208003008e00ec012817e808f000c13c887b00120492022c20720450106001803904f209140bc81f3008201140af84c900460f9c81c80cb01be011c05b802b0b1638bc081859500b60fb41f99033187d010600182790b2e0114717815e807f09e4022815e8073000c21a803f0eda010406c808d004600e45608ac515923cbc72280ef0dea2b3c7f68ac2807310d4001804101b2008c02b80ef016a057c01c80c11631015e01f804100060364046806500da3cbc02b80670de901b6001815f1c8a2bc2032c0651e5e00e437a8af300cf333c06b406580060364572835f15c501060018435007e1db40328040801b003413640659596000c0f9825701fe39144d289aa80af000c0578e4515f501060228aee807f00240018419006a2ba401f808d15fa3cbc01186fb0de62c2c3818e4507a62c4c0208d0b158d00fe004803515d21324001887b158e00fc09e8e450cea2c4a02acdb504060582025c009017901166a68002807f002407a4031812a3cba004c435006202b4004403180060534004802d87ba07cc2d78c73207240746534021847a0082004c0090102008c0048003005a21ec1c88031008a000c06c815f099200fa022c009000600b443d8c11162a000c14e84c709ea15fa01fc40f004e0f7c6868047008a3c5c248852b111100c62cd85970062304a01ac0d9000500b600480ab010200b40048023063630f2018c0030b3604c2016cddd000500361b9902480171bcc09e811e801300b4001c009001a2abc0188003006a003411d8ad68007000c00681108007106402a8009000600d4011800b001a167400e8edb007e1bd437d83e9199e1b1438185570ab217dc55f804b04423b0455940558012000c005800d0b3a015c07986f280970024001802300161674128833d15d900fe004800300163e7476d4035807e003401a403f801a) (ReplayFast.packedGroup 5 0x16540118001170e000a000c595048a00b40248fad0822321402d802701b2021443b83e700a6010c1ad81b10002214a016c59500ee009e2168e14804700b401184cd00ed008e01880790046009c6c8802a806316542168409205100b600284cd0005005600a8029899a00d200ac00500522a2401a802d002a2a02016c42d08161122014c5c10069006600c806c800b396c01486950d7200146bd80568053001468480568037004c00ac035003e2abc00d83d51525003601e808e8013045c04140058012001400684cf013d0036006800504760022002c00906b2014c00a8005005100ae00e800e800b0054002809d00961a8c3458ed6800b00240068d9907e211b400a8061140e0012014c0130069008e00d805c802b00240068e7500f10036006801500b9003601a80ad0012053401640099cb6002400f806c801300a40068023099e16440048f4b07c202545888019150500a600680090052008c2678f4b00c200dc2b04029801a134c011c0ad0012003406880790246077a006c02300520034587402380da003600c800d004600a40158aef163a2c041118e890d2a1ae4733402b80462a04122824f01320022011c0ad006a122c004400d800e0f84635800680130024003800d07c20252006c009099a001a004c009001a2dca004c0150011003600c800980122abc00f800d004600a62058a2c80470024540400d806a00260158c35004600ac0068009185a024c00d8b64801300241ec8b0e801b00ac0188009815a0034033801b00110036031806507ce16bc0f980291402003402a402b803e00ac2d68b86806316d421583e318d20fcc122817903e640e406f80cb0e5a40ca015c0c1006200a612280890b5e07cc1f38a0100d639a40158029031500c6122808900f2196c10183ed07e607942d78e1b04963b8400640238046028c5af40238062028401140319c8a2a02011c0a31c8a01fc0378023011a00c403986b2811b02440468a5c814703147228abd02022a9a050c3cb06e1026e04d806c813f101c1eb40378b5a0f341f9842b0a2a00dc627409d820e012a026c08f010a1b44026400d8402003204dc025001d026604c85b503ca10ac1f28c6d0b7a2914015802901a60fcc81940998b6a0f940f990010336388a04bc3e50895010e18f804280d30a9403440958886001a000c001019d02460008996811f0004623408d80022662043c00114c502160008c26810700045ec40818002299a03fc001157501f60008bd680f7000460b407980022c6a03bc001188501d60008a6080df0004556406d800230c2033c00116e101960008a4880c70004525405d80022df202bc0011889))) (q (q (ReplayFast.packedGroup 4 0x8cc6a7819302a2001a00bc0031ac6396c00b80210842020200bc003004e008c00c8e5b000209140448c871b0e005c1178c51057a0114016853b1db217846c0402d892a123c7fd8774802f000c6b18e5b002d00660018d631cb6000412280890032008c0138c870d0200b47d480179d82005a016c0030466198402c40118006358c72d8245011200442078e37005210cc0454029802e000a006c00d0005009e0018d631cb601c40348431002d008e0018d631cb600bc0a78d6d189a005a00cc5d30bba3f7c4c38dc2800f321c02c4001800e376c00c8000802f015c210803e8007396c001400f802e003a010c993007100767c8806c800b00d401d8001000621ec0564003800a000a000c0570002007472d807a803b001400e887b08ee000a00ec03500022a9c014805e8003005400080050b3209142b8801d000608f41128a3c803b16641f382251cca1af436082510396345a000c005002a000400e800316a216e412285710041007600a800107ce345c0e581aa800316540008023003a34cc03b401d8b2a009c1f380f7001e00b4208801c805b16540138571048a0f9c06c808700ea00b402488771a2e016c021818703c207d47d48d43025500b62ca802707ce03dc007801d803a01e2013c40913d5008e00280010006025c5a84001800a) (ReplayFast.packedGroup 3 0x1e0018009000e10c40348245011200cc0284009800600441228089001205a40144009800600441228089000e0024006804f00fa10cc6a78d6d00e2006401782bd04d20634103853d010a0b9435480ea8013000c00380210012002c0368c83040e02140268421003d002e0128003001610840204021800600441228089000e08cc6a78d6d00e2006401782bd03120d5c13583fb0a4a14a462e809a803f083c368804680330a9c6814017800201e2003ce5b000e01e400f806d20b200aa003c5c3000d0046001802108420abc04040079cb6000400383db1906132c008901d04c226e2003c003048a02240118027002e)) (q (ReplayFast.packedGroup 1 0xc0618003000e21ec00d40079cb6170c00b8245011201e400380090cb6080c6a483ed000601a4134838513723a5c0f18dc68013000c43d800f0029) (ReplayFast.packedGroup 0 0x396c00380790002000c72d800f0009000e72d80030039001e00980048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23185 : (runProg 6 (evenMask 217) (s23185,get4 s23185 0) p23185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h47 h52 h72 h85 h108 h110 h116 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s23185 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4764 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,Z6224,Z1132,Z1132⟩,⟨(R u101 Z1899 101),(R (R Z7554 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z455,(R (R Z4876 u8 8) u72 72),Z455,Z455⟩,⟨Z1331,(R (R Z6725 u46 46) u110 110),Z1331,Z1331⟩,(R Z2222 u111 111),(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z670,Z5199,Z670,Z670⟩,⟨Z1512,(R (R Z6976 u46 46) u110 110),Z1512,Z1512⟩,(R u116 Z2582 116),Z3716⟩,⟨⟨Z826,Z5955,Z826,Z826⟩,⟨(R u128 Z1650 128),(R (R Z7281 u46 46) u110 110),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2830,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R (R Z4785 u8 8) u72 72),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1148,Z6362,Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R (R Z7691 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z3105⟩,⟨⟨(R u27 Z522 27),Z5065,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1378 91),(R (R Z6800 u46 46) u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2276,Z3434⟩,⟨⟨Z705,Z5329,Z705,Z705⟩,⟨Z1543,Z7034,Z1543,Z1543⟩,(R u116 Z2674 116),Z3824⟩,⟨⟨Z924,Z6022,Z924,Z924⟩,⟨Z1773,Z7362,Z1773,Z1773⟩,(R (R Z2881 u52 52) u64 64),Z4156⟩⟩,⟨⟨⟨Z176,(R (R (R Z4812 u8 8) u22 22) u72 72),Z176,Z176⟩,⟨Z1199,Z6522,Z1199,Z1199⟩,⟨(R (R Z2037 u8 8) u38 38),Z7794,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3158⟩,⟨⟨Z592,(R Z5098 u22 22),Z592,Z592⟩,⟨(R u27 Z1395 27),Z6886,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u47 Z2395 47),Z3545⟩,⟨⟨(R u47 Z739 47),Z5401,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1566 27),(R (R Z7112 u46 46) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨⟨(R u91 Z977 91),Z6065,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1842 u44 44) u52 52),Z7425,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u128 (R u116 Z2902 116) 128),Z4424⟩⟩,⟨⟨⟨Z300,(R (R Z4843 u8 8) u72 72),Z300,Z300⟩,⟨Z1238,(R (R Z6606 u46 46) u110 110),Z1238,Z1238⟩,(R (R Z2138 u44 44) u46 46),(R u128 Z3246 128)⟩,⟨⟨Z612,Z5164,Z612,Z612⟩,⟨(R Z1446 u124 124),(R (R Z6926 u46 46) u110 110),(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2541,Z3620⟩,⟨⟨Z781,(R Z5469 u22 22),Z781,Z781⟩,⟨(R Z1630 u64 64),Z7207,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2797,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u116 Z1025 116),(R (R Z6145 u46 46) u110 110),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7502,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2939 121),(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4768 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1136,Z6254,Z1136,Z1136⟩,⟨(R u101 Z1934 101),(R (R Z7646 u46 46) u110 110),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z478,(R (R Z4885 u8 8) u72 72),Z478,Z478⟩,⟨Z1348,(R (R Z6742 u46 46) u110 110),Z1348,Z1348⟩,(R u108 Z2254 108),Z3341⟩,⟨⟨Z674,(R Z5282 u124 124),Z674,Z674⟩,⟨Z1527,(R (R Z6986 u46 46) u110 110),Z1527,Z1527⟩,Z2594,Z3775⟩,⟨⟨(R u65 Z859 65),Z5970,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7297,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2853,(R (R Z4036 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4797 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1164 21),(R (R Z6378 u46 46) u110 110),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1974 37),(R (R Z7720 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z548 91),Z5072,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),(R (R Z6833 u46 46) u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u37 Z2294 37),Z3447⟩,⟨⟨Z714,Z5345,Z714,Z714⟩,⟨Z1547,Z7071,Z1547,Z1547⟩,(R u116 Z2683 116),Z3830⟩,⟨⟨(R Z933 u66 66),Z6035,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1801,(R (R Z7371 u46 46) u110 110),Z1801,Z1801⟩,Z2889,(R Z4180 u124 124)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4816 u8 8) u72 72),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1208,Z6538,Z1208,Z1208⟩,⟨(R Z2061 u72 72),(R (R Z7840 u46 46) u110 110),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u108 Z598 108),Z5103,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1399 27),Z6892,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u47 Z2444 47),Z3564⟩,⟨⟨Z753,(R Z5418 u22 22),Z753,Z753⟩,⟨(R u91 Z1585 91),(R (R Z7131 u46 46) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u101 Z2732 101),Z3875⟩,⟨⟨Z985,Z6070,Z985,Z985⟩,⟨Z1848,(R (R Z7447 u46 46) u110 110),Z1848,Z1848⟩,(R u57 Z2915 57),Z4512⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z4847 u8 8) u72 72),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1251 u72 72),(R (R Z6662 u46 46) u110 110),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2152,(R u128 Z3293 128)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5172,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1476,Z6936,Z1476,Z1476⟩,(R Z2563 u52 52),Z3658⟩,⟨⟨Z793,(R Z5484 u22 22),Z793,Z793⟩,⟨Z1635,(R (R Z7232 u46 46) u110 110),Z1635,Z1635⟩,Z2801,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z1029,Z6158,Z1029,Z1029⟩,⟨(R u37 Z1885 37),Z7510,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2944 121),(R (R (R Z4748 u8 8) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4772 u8 8) u72 72),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1140,Z6312,Z1140,Z1140⟩,⟨(R u101 Z1941 101),(R (R Z7654 u46 46) u110 110),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z498,(R (R Z4894 u8 8) u72 72),Z498,Z498⟩,⟨Z1355,Z6755,Z1355,Z1355⟩,(R u108 Z2262 108),Z3380⟩,⟨⟨Z682,(R Z5316 u22 22),Z682,Z682⟩,⟨Z1533,Z6998,Z1533,Z1533⟩,(R u116 Z2621 116),Z3786⟩,⟨⟨Z883,Z5990,Z883,Z883⟩,⟨Z1712,Z7311,Z1712,Z1712⟩,Z2857,(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1183,Z6454,Z1183,Z1183⟩,⟨(R u101 Z1997 101),(R (R Z7742 u46 46) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z557 91),Z5077,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z6846,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2325 u110 110) u111 111),Z3475⟩,⟨⟨(R Z722 u110 110),Z5352,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1551,(R (R Z7076 u46 46) u110 110),Z1551,Z1551⟩,(R (R u116 Z2694 116) u124 124),Z3854⟩,⟨⟨(R u27 Z941 27),Z6044,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,Z7395,Z1814,Z1814⟩,(R u128 Z2893 128),Z4312⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4826 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1224 u8 8) u22 22),(R (R Z6547 u46 46) u110 110),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,(R u57 Z2076 57),(R u128 Z3197 128)⟩,⟨⟨(R u108 Z604 108),Z5114,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1403 27),Z6902,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u128 (R u108 Z2480 108) 128),Z3579⟩,⟨⟨Z764,(R Z5423 u22 22),Z764,Z764⟩,⟨(R u91 Z1592 91),(R (R Z7160 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2748 u85 85),Z3881⟩,⟨⟨(R Z1011 u52 52),Z6094,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z1853 108),Z7458,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2929 57),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R Z349 u72 72),(R (R Z4857 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6713,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2163,(R u128 Z3300 128)⟩,⟨⟨Z645,(R Z5180 u124 124),Z645,Z645⟩,⟨(R Z1498 u85 85),Z6944,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u116 Z2568 116),Z3670⟩,⟨⟨(R Z802 u8 8),(R (R Z5507 u22 22) u124 124),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u128 Z1642 128),Z7249,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2806,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u116 Z1033 116),Z6178,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1891 101),Z7523,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2948 57),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R (R (R Z4781 u8 8) u72 72) u124 124),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R Z1144 u85 85),(R (R Z6328 u46 46) u110 110),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R (R Z7675 u46 46) u110 110),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z509 u66 66),(R Z5058 u22 22),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1363 27),Z6794,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R u108 Z2272 108) u124 124),Z3386⟩,⟨⟨Z699,(R Z5325 u22 22),Z699,Z699⟩,⟨Z1537,Z7007,Z1537,Z1537⟩,(R u116 Z2630 116),Z3816⟩,⟨⟨Z914,Z6000,Z914,Z914⟩,⟨(R Z1761 u66 66),(R (R Z7337 u46 46) u110 110),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2863,Z4134⟩⟩,⟨⟨⟨Z139,(R (R (R Z4807 u8 8) u22 22) u72 72),Z139,Z139⟩,⟨(R Z1195 u85 85),Z6494,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2032 u38 38),Z7766,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z576,(R Z5090 u22 22),Z576,Z576⟩,⟨(R u91 Z1391 91),(R (R Z6857 u46 46) u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u47 Z2388 47),Z3519⟩,⟨⟨(R u47 Z728 47),Z5362,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u27 Z1559 27),Z7086,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R u116 Z2698 116) u124 124),Z3861⟩,⟨⟨(R u91 Z967 91),Z6056,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1819,Z7403,Z1819,Z1819⟩,(R u116 Z2897 116),(R Z4356 u22 22)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R Z4836 u8 8) u72 72),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨Z1229,Z6570,Z1229,Z1229⟩,(R u121 Z2102 121),Z3211⟩,⟨⟨Z608,Z5150,Z608,Z608⟩,⟨(R u91 Z1423 91),(R (R Z6911 u46 46) u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2523 121),Z3613⟩,⟨⟨(R Z774 u111 111),(R Z5445 u22 22),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1606,Z7192,Z1606,Z1606⟩,(R (R Z2777 u22 22) u38 38),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z1018,Z6114,Z1018,Z1018⟩,⟨Z1857,Z7466,Z1857,Z1857⟩,(R u121 Z2933 121),(R (R (R Z4736 u8 8) u22 22) u72 72)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z4864 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6719,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2198 108),(R u128 Z3310 128)⟩,⟨⟨Z665,(R Z5190 u124 124),Z665,Z665⟩,⟨Z1504,Z6956,Z1504,Z1504⟩,(R u116 Z2578 116),Z3692⟩,⟨⟨Z813,Z5839,Z813,Z813⟩,⟨Z1646,Z7262,Z1646,Z1646⟩,Z2819,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z6200,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1895 101),(R (R Z7533 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2952 57),(R (R Z4758 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4765 u8 8) u72 72) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,Z6226,Z1133,Z1133⟩,⟨(R u101 Z1901 101),(R (R Z7555 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z459,(R (R Z4879 u8 8) u72 72),Z459,Z459⟩,⟨Z1344,Z6728,Z1344,Z1344⟩,(R u108 Z2250 108),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z671,Z5206,Z671,Z671⟩,⟨Z1513,Z6979,Z1513,Z1513⟩,(R u116 Z2583 116),Z3756⟩,⟨⟨(R Z827 u72 72),Z5958,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u128 Z1651 128),Z7290,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2841,(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R (R Z4786 u8 8) u72 72),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u21 Z1151 21),Z6366,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1971 37),(R (R Z7699 u46 46) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z541 91),Z5066,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),Z6804,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u47 (R u37 Z2287 37) 47),Z3441⟩,⟨⟨Z708,Z5338,Z708,Z708⟩,⟨Z1544,Z7043,Z1544,Z1544⟩,(R u116 Z2676 116),Z3825⟩,⟨⟨Z927,Z6030,Z927,Z927⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7364 u46 46) u110 110),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u116 Z2886 116),Z4168⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z4813 u8 8) u72 72),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨(R Z1200 u85 85),Z6526,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2058,(R (R Z7805 u46 46) u110 110),Z2058,Z2058⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z593,(R (R Z5099 u22 22) u124 124),Z593,Z593⟩,⟨(R u27 Z1396 27),Z6887,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u47 Z2398 47),Z3546⟩,⟨⟨(R u47 Z742 47),(R Z5415 u124 124),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u27 Z1571 27),Z7115,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨⟨(R u91 Z979 91),Z6066,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z7428 u46 46) u110 110),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u128 (R u116 Z2903 116) 128),Z4428⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R (R Z4844 u8 8) u72 72),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1242,(R (R Z6608 u46 46) u110 110),Z1242,Z1242⟩,(R (R Z2140 u44 44) u46 46),Z3252⟩,⟨⟨Z618,Z5165,Z618,Z618⟩,⟨Z1447,Z6932,Z1447,Z1447⟩,Z2547,Z3642⟩,⟨⟨Z783,(R Z5477 u22 22),Z783,Z783⟩,⟨(R Z1631 u64 64),(R (R Z7209 u46 46) u110 110),(R Z1631 u64 64),(R Z1631 u64 64)⟩,Z2798,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩,⟨⟨Z1026,(R (R Z6146 u46 46) u110 110),Z1026,Z1026⟩,⟨(R u108 Z1862 108),Z7503,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2941 121),(R (R Z4743 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,(R (R Z6270 u46 46) u110 110),Z1137,Z1137⟩,⟨(R u101 Z1935 101),Z7649,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R Z2998 u124 124)⟩,⟨⟨Z488,(R (R Z4888 u8 8) u72 72),Z488,Z488⟩,⟨Z1350,Z6746,Z1350,Z1350⟩,(R u108 Z2256 108),Z3372⟩,⟨⟨Z676,(R Z5313 u22 22),Z676,Z676⟩,⟨Z1528,Z6992,Z1528,Z1528⟩,Z2606,Z3776⟩,⟨⟨(R u65 Z866 65),Z5974,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7301 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2854,(R (R (R Z4038 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z6380 u46 46) u110 110),Z1180,Z1180⟩,⟨(R u101 Z1987 101),(R (R Z7721 u46 46) u110 110),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z550 91),(R Z5073 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z6839,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u37 Z2296 37),Z3449⟩,⟨⟨Z718,(R Z5349 u124 124),Z718,Z718⟩,⟨Z1548,Z7072,Z1548,Z1548⟩,(R u116 Z2686 116),Z3833⟩,⟨⟨(R Z934 u66 66),Z6037,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1811,Z7374,Z1811,Z1811⟩,(R u128 (R u116 Z2890 116) 128),Z4260⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z4820 u8 8) u72 72),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1210,Z6540,Z1210,Z1210⟩,(R Z2062 u72 72),(R u128 Z3186 128)⟩,⟨⟨(R u108 Z600 108),Z5107,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1400 27),(R (R Z6895 u46 46) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3566⟩,⟨⟨Z755,(R Z5419 u22 22),Z755,Z755⟩,⟨(R u91 Z1586 91),Z7135,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u101 Z2734 101),Z3876⟩,⟨⟨Z989,(R (R Z6078 u46 46) u110 110),Z989,Z989⟩,⟨(R u108 Z1849 108),Z7451,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2916 57),Z4548⟩⟩,⟨⟨⟨Z343,(R (R Z4848 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1252 u72 72),(R (R Z6663 u46 46) u110 110),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u108 Z2157 108),(R u128 Z3294 128)⟩,⟨⟨(R Z642 u5 5),(R Z5175 u124 124),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1494 u85 85),Z6937,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z2564 u52 52),Z3661⟩,⟨⟨Z796,(R (R Z5503 u22 22) u124 124),Z796,Z796⟩,⟨(R u128 Z1636 128),Z7238,(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2802,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R u116 Z1030 116),Z6162,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z7512,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2945 121),(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R (R Z4776 u8 8) u72 72),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1141,Z6314,Z1141,Z1141⟩,⟨(R Z1957 u110 110),Z7657,(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z501,(R (R (R Z4898 u8 8) u72 72) u124 124),Z501,Z501⟩,⟨Z1356,(R (R Z6758 u46 46) u110 110),Z1356,Z1356⟩,(R u108 Z2264 108),Z3382⟩,⟨⟨Z683,(R Z5318 u22 22),Z683,Z683⟩,⟨Z1534,Z6999,Z1534,Z1534⟩,(R u116 Z2623 116),Z3787⟩,⟨⟨Z898,Z5994,Z898,Z898⟩,⟨Z1726,Z7312,Z1726,Z1726⟩,Z2858,Z4052⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1184,(R (R Z6470 u46 46) u110 110),Z1184,Z1184⟩,⟨(R u101 Z2000 101),Z7745,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z558 91),Z5081,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1388 91),(R (R Z6850 u46 46) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u47 Z2383 47),Z3508⟩,⟨⟨(R Z723 u110 110),Z5354,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1553,Z7079,Z1553,Z1553⟩,(R (R u116 Z2695 116) u124 124),Z3858⟩,⟨⟨(R u27 Z945 27),Z6046,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,Z7399,Z1815,Z1815⟩,(R u128 Z2894 128),(R Z4332 u22 22)⟩⟩,⟨⟨⟨Z247,(R (R Z4827 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1225 u8 8) u22 22),(R (R Z6548 u46 46) u110 110),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u121 Z2093 121),(R u128 Z3199 128)⟩,⟨⟨Z605,Z5117,Z605,Z605⟩,⟨(R u27 Z1404 27),Z6903,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u128 Z2481 128),Z3589⟩,⟨⟨Z771,(R Z5425 u22 22),Z771,Z771⟩,⟨(R u91 Z1596 91),(R (R Z7161 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2753,Z3882⟩,⟨⟨(R Z1013 u52 52),Z6102,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1854 116),Z7459,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2930 121),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R Z350 u72 72),(R (R Z4861 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6714,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2168 u110 110),(R u128 Z3304 128)⟩,⟨⟨Z647,Z5181,Z647,Z647⟩,⟨Z1500,Z6947,Z1500,Z1500⟩,(R u116 Z2570 116),Z3689⟩,⟨⟨(R Z803 u8 8),Z5634,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1643,(R (R Z7251 u46 46) u110 110),Z1643,Z1643⟩,Z2811,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u116 Z1034 116),Z6194,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1892 101),(R (R Z7525 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2949 57),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R (R Z4782 u8 8) u72 72),(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R Z1145 u85 85),Z6338,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z7676 u46 46) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z510 u66 66),Z5059,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u27 Z1364 27),Z6795,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R (R u108 Z2273 108) u124 124),Z3388⟩,⟨⟨Z700,(R Z5326 u22 22),Z700,Z700⟩,⟨Z1538,(R (R Z7010 u46 46) u110 110),Z1538,Z1538⟩,Z2632,Z3817⟩,⟨⟨Z918,(R (R Z6006 u46 46) u110 110),Z918,Z918⟩,⟨(R Z1762 u66 66),(R (R Z7347 u46 46) u110 110),(R Z1762 u66 66),(R Z1762 u66 66)⟩,Z2869,Z4136⟩⟩,⟨⟨⟨Z141,(R (R (R Z4809 u8 8) u22 22) u72 72),Z141,Z141⟩,⟨(R Z1196 u85 85),Z6498,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7770 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z582,(R Z5093 u22 22),Z582,Z582⟩,⟨(R u91 Z1392 91),Z6860,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u47 Z2389 47),Z3522⟩,⟨⟨(R u47 Z731 47),(R Z5370 u124 124),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u27 Z1560 27),(R (R Z7089 u46 46) u110 110),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R u116 Z2699 116) u124 124),Z3862⟩,⟨⟨(R u91 Z970 91),Z6058,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1822,(R (R Z7405 u46 46) u110 110),Z1822,Z1822⟩,(R u116 Z2898 116),(R (R Z4360 u22 22) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R (R Z4838 u8 8) u72 72),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1231,Z6572,Z1231,Z1231⟩,(R u121 Z2106 121),(R Z3233 u64 64)⟩,⟨⟨(R u108 Z609 108),Z5156,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1425 91),Z6914,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2529 121),Z3614⟩,⟨⟨(R Z775 u111 111),(R Z5450 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1620,(R (R Z7196 u46 46) u110 110),Z1620,Z1620⟩,(R (R Z2778 u22 22) u38 38),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u116 Z1019 116),Z6126,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7476 u46 46) u110 110),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2934 121),(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R (R Z4865 u8 8) u72 72) u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1324,Z6721,Z1324,Z1324⟩,(R u108 Z2200 108),(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z666,(R Z5191 u124 124),Z666,Z666⟩,⟨Z1506,Z6957,Z1506,Z1506⟩,(R u116 Z2579 116),Z3694⟩,⟨⟨Z815,(R Z5847 u124 124),Z815,Z815⟩,⟨(R u128 Z1647 128),Z7263,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2824,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z6202,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1896 101),Z7537,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2953 57),(R (R Z4759 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4766 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,Z6238,Z1134,Z1134⟩,⟨(R u101 Z1904 101),(R (R Z7637 u46 46) u110 110),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z471,(R (R Z4882 u8 8) u72 72),Z471,Z471⟩,⟨Z1345,Z6729,Z1345,Z1345⟩,(R u108 Z2251 108),Z3326⟩,⟨⟨Z672,(R Z5208 u22 22),Z672,Z672⟩,⟨Z1516,Z6980,Z1516,Z1516⟩,Z2586,Z3762⟩,⟨⟨(R Z828 u72 72),Z5962,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u128 Z1652 128),Z7295,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2849,(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R (R Z4787 u8 8) u72 72),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u21 Z1152 21),Z6370,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z7703,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z544 91),Z5067,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),Z6821,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u47 (R u37 Z2290 37) 47),Z3443⟩,⟨⟨Z709,Z5340,Z709,Z709⟩,⟨Z1545,(R (R Z7047 u46 46) u110 110),Z1545,Z1545⟩,(R u116 Z2677 116),Z3828⟩,⟨⟨(R Z930 u66 66),Z6033,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1788 u3 3) u33 33),Z7367,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,(R u128 Z2887 128),Z4172⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z4814 u8 8) u72 72),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1201,Z6534,Z1201,Z1201⟩,⟨(R Z2059 u72 72),(R (R Z7806 u46 46) u110 110),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u108 Z595 108),(R Z5100 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1397 27),Z6889,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u47 Z2401 47),Z3550⟩,⟨⟨Z751,(R Z5416 u124 124),Z751,Z751⟩,⟨(R u91 Z1580 91),(R (R Z7122 u46 46) u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3873⟩,⟨⟨(R u91 Z980 91),Z6067,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1846 108),Z7431,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u116 Z2904 116),(R Z4460 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R (R Z4845 u8 8) u72 72),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1249,Z6618,Z1249,Z1249⟩,(R u108 Z2145 108),(R Z3263 u111 111)⟩,⟨⟨Z621,(R Z5169 u124 124),Z621,Z621⟩,⟨(R u21 Z1455 21),Z6934,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2558,Z3644⟩,⟨⟨Z787,(R (R Z5478 u22 22) u124 124),Z787,Z787⟩,⟨(R Z1632 u64 64),Z7228,(R Z1632 u64 64),(R Z1632 u64 64)⟩,Z2799,(R (R (R Z3992 u8 8) u22 22) u72 72)⟩,⟨⟨Z1027,(R (R Z6147 u46 46) u110 110),Z1027,Z1027⟩,⟨(R u116 Z1863 116),(R (R Z7506 u46 46) u110 110),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2942 121),(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4770 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1138,Z6294,Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z7650,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z492,(R (R Z4890 u8 8) u72 72),Z492,Z492⟩,⟨Z1353,Z6750,Z1353,Z1353⟩,(R u108 Z2258 108),Z3373⟩,⟨⟨Z677,(R Z5314 u22 22),Z677,Z677⟩,⟨Z1530,Z6993,Z1530,Z1530⟩,(R Z2616 u52 52),Z3780⟩,⟨⟨(R u65 Z872 65),Z5982,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7308,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2855,(R (R (R Z4040 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,Z6390,Z1181,Z1181⟩,⟨(R u101 Z1988 101),(R (R Z7735 u46 46) u110 110),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z554 91),Z5075,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z6840,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2320 101),Z3469⟩,⟨⟨(R Z720 u110 110),Z5350,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1549,Z7073,Z1549,Z1549⟩,(R u116 Z2689 116),Z3835⟩,⟨⟨(R Z935 u66 66),Z6038,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1812,Z7375,Z1812,Z1812⟩,(R u116 Z2891 116),Z4300⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4822 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1219,(R (R Z6545 u46 46) u110 110),Z1219,Z1219⟩,(R Z2063 u72 72),(R u128 Z3188 128)⟩,⟨⟨Z602,Z5108,Z602,Z602⟩,⟨(R u27 Z1401 27),Z6898,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u128 (R u108 Z2478 108) 128),Z3570⟩,⟨⟨Z758,(R Z5421 u22 22),Z758,Z758⟩,⟨(R u91 Z1590 91),(R (R Z7139 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u101 Z2738 101),Z3879⟩,⟨⟨Z995,(R (R Z6080 u46 46) u110 110),Z995,Z995⟩,⟨(R u116 Z1850 116),Z7453,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2923 57),Z4568⟩⟩,⟨⟨⟨(R Z347 u72 72),(R (R Z4853 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1253 u72 72),(R (R Z6664 u46 46) u110 110),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 Z2158 108),(R u128 Z3298 128)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5177,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1495 u85 85),Z6938,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2565 u52 52),Z3663⟩,⟨⟨(R Z799 u8 8),(R Z5504 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1640,(R (R Z7242 u46 46) u110 110),Z1640,Z1640⟩,Z2803,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R u116 Z1031 116),Z6170,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1889 101),(R (R Z7516 u46 46) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2946,(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R (R Z4777 u8 8) u72 72),(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨(R Z1142 u85 85),Z6318,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,Z7658,Z1958,Z1958⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z506 u66 66),(R (R Z4899 u8 8) u72 72),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1357,(R (R Z6773 u46 46) u110 110),Z1357,Z1357⟩,(R u108 Z2267 108),Z3384⟩,⟨⟨Z685,(R Z5319 u22 22),Z685,Z685⟩,⟨Z1535,(R (R Z7003 u46 46) u110 110),Z1535,Z1535⟩,(R u116 Z2626 116),Z3810⟩,⟨⟨Z910,Z5996,Z910,Z910⟩,⟨Z1759,(R (R Z7314 u46 46) u110 110),Z1759,Z1759⟩,Z2859,Z4126⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R (R Z6472 u46 46) u110 110),Z1193,Z1193⟩,⟨Z2011,(R (R Z7756 u46 46) u110 110),Z2011,Z2011⟩,(R u121 Z3142 121)⟩,⟨⟨Z560,Z5086,Z560,Z560⟩,⟨(R u91 Z1389 91),Z6853,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u47 Z2385 47),Z3512⟩,⟨⟨Z724,(R Z5360 u124 124),Z724,Z724⟩,⟨(R u27 Z1554 27),Z7080,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2696 116),Z3859⟩,⟨⟨(R u27 Z954 27),Z6048,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1817,Z7401,Z1817,Z1817⟩,Z2895,(R Z4348 u22 22)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4828 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6558,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u121 Z2096 121),Z3202⟩,⟨⟨(R u108 Z606 108),Z5131,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1421 91),Z6905,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2490 57),Z3593⟩,⟨⟨(R Z772 u111 111),(R Z5429 u22 22),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u91 Z1597 91),Z7170,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2764,Z3883⟩,⟨⟨(R Z1014 u52 52),Z6106,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z1855 108),(R (R Z7462 u46 46) u110 110),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2931 121),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨Z352,(R (R Z4862 u8 8) u72 72),Z352,Z352⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6716,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2170,(R u128 Z3305 128)⟩,⟨⟨Z648,Z5182,Z648,Z648⟩,⟨Z1501,Z6950,Z1501,Z1501⟩,(R u116 Z2571 116),Z3690⟩,⟨⟨Z806,(R Z5677 u124 124),Z806,Z806⟩,⟨Z1644,Z7255,Z1644,Z1644⟩,Z2813,(R (R Z4010 u8 8) u72 72)⟩,⟨⟨(R u116 Z1035 116),Z6196,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1893 101),Z7529,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2950 57),(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R (R Z4783 u8 8) u72 72),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R Z1146 u85 85),Z6354,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1962 37),Z7685,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z511 u66 66),Z5063,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u27 Z1371 27),Z6797,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R (R u108 Z2274 108) u124 124),Z3390⟩,⟨⟨Z702,Z5327,Z702,Z702⟩,⟨Z1539,(R (R Z7024 u46 46) u110 110),Z1539,Z1539⟩,Z2639,Z3820⟩,⟨⟨Z920,(R (R Z6008 u46 46) u110 110),Z920,Z920⟩,⟨(R Z1763 u66 66),Z7353,(R Z1763 u66 66),(R Z1763 u66 66)⟩,Z2875,Z4140⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z161,Z161⟩,⟨(R Z1197 u85 85),(R (R Z6510 u46 46) u110 110),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7784 u46 46) u110 110),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z589 u44 44),(R Z5095 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1393 91),(R (R Z6871 u46 46) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u47 Z2392 47),Z3524⟩,⟨⟨(R u47 Z733 47),Z5371,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1564 27),Z7093,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2700,Z3863⟩,⟨⟨(R u91 Z971 91),Z6062,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1825,Z7408,Z1825,Z1825⟩,(R u128 Z2899 128),(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z4840 u8 8) u72 72),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1232,(R (R Z6578 u46 46) u110 110),Z1232,Z1232⟩,(R u121 Z2109 121),(R u128 Z3239 128)⟩,⟨⟨(R u108 Z610 108),Z5158,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1426 91),Z6915,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2532 121),Z3616⟩,⟨⟨Z777,(R (R Z5451 u22 22) u124 124),Z777,Z777⟩,⟨(R Z1628 u64 64),Z7199,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2788,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1021,Z6130,Z1021,Z1021⟩,⟨(R u108 Z1859 108),(R (R Z7477 u46 46) u110 110),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2935 121),(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z4867 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,Z6722,Z1329,Z1329⟩,(R u108 Z2205 108),(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z668,Z5192,Z668,Z668⟩,⟨Z1507,Z6972,Z1507,Z1507⟩,(R u116 Z2580 116),Z3696⟩,⟨⟨Z822,Z5953,Z822,Z822⟩,⟨(R u128 Z1648 128),(R (R Z7266 u46 46) u110 110),(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2827,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z6210 u46 46) u110 110),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1897 101),(R (R Z7540 u46 46) u110 110),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2956 57),(R (R Z4760 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4767 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,Z6250,Z1135,Z1135⟩,⟨(R u101 Z1932 101),Z7643,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z475,(R (R Z4883 u8 8) u72 72),Z475,Z475⟩,⟨Z1347,Z6739,Z1347,Z1347⟩,(R u108 Z2253 108),Z3339⟩,⟨⟨Z673,(R Z5218 u22 22),Z673,Z673⟩,⟨Z1519,Z6983,Z1519,Z1519⟩,Z2592,Z3763⟩,⟨⟨(R Z829 u72 72),Z5966,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1653,Z7296,Z1653,Z1653⟩,Z2850,(R (R Z4034 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4788 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z6372,Z1158,Z1158⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z7706 u46 46) u110 110),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z546 91),(R Z5070 u124 124),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),(R (R Z6823 u46 46) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u47 (R u37 Z2291 37) 47),Z3446⟩,⟨⟨Z711,Z5341,Z711,Z711⟩,⟨Z1546,(R (R Z7062 u46 46) u110 110),Z1546,Z1546⟩,(R u116 Z2680 116),Z3829⟩,⟨⟨(R Z932 u66 66),Z6034,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R (R Z1791 u3 3) u33 33),Z7368,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,Z2888,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z4815 u8 8) u72 72),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1206,Z6536,Z1206,Z1206⟩,⟨(R Z2060 u72 72),Z7815,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z596,(R Z5101 u22 22),Z596,Z596⟩,⟨(R u27 Z1398 27),Z6891,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2435,Z3551⟩,⟨⟨Z752,Z5417,Z752,Z752⟩,⟨(R u91 Z1584 91),Z7128,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u101 Z2729 101),Z3874⟩,⟨⟨(R u91 Z982 91),Z6068,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u116 Z1847 116),(R (R Z7438 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u128 Z2905 128),Z4472⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R (R Z4846 u8 8) u72 72) u124 124),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1250 u72 72),Z6624,(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R u108 Z2147 108),(R u128 Z3292 128)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5171,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1470,Z6935,Z1470,Z1470⟩,Z2560,Z3645⟩,⟨⟨Z789,(R Z5480 u22 22),Z789,Z789⟩,⟨Z1634,Z7229,Z1634,Z1634⟩,Z2800,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R u116 Z1028 116),(R (R Z6148 u46 46) u110 110),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7509,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2943 121),(R (R Z4747 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4771 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1139,Z6310,Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z7652,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z497,(R (R Z4892 u8 8) u72 72),Z497,Z497⟩,⟨Z1354,Z6754,Z1354,Z1354⟩,(R u108 Z2260 108),Z3378⟩,⟨⟨Z679,(R Z5315 u22 22),Z679,Z679⟩,⟨Z1531,(R (R Z6995 u46 46) u110 110),Z1531,Z1531⟩,(R Z2618 u52 52),Z3784⟩,⟨⟨(R Z878 u85 85),Z5986,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7310,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2856,(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1182,Z6394,Z1182,Z1182⟩,⟨(R u101 Z1996 101),Z7739,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z555 91),Z5076,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),(R (R Z6842 u46 46) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2322 101),Z3472⟩,⟨⟨(R Z721 u110 110),Z5351,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1550,Z7074,Z1550,Z1550⟩,(R u116 Z2692 116),Z3839⟩,⟨⟨Z936,Z6039,Z936,Z936⟩,⟨Z1813,(R (R Z7385 u46 46) u110 110),Z1813,Z1813⟩,(R u116 Z2892 116),Z4308⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1223 u22 22),(R (R Z6546 u46 46) u110 110),(R Z1223 u22 22),(R Z1223 u22 22)⟩,(R u57 Z2067 57),(R u128 Z3195 128)⟩,⟨⟨Z603,Z5113,Z603,Z603⟩,⟨(R u27 Z1402 27),Z6899,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2479 108),Z3572⟩,⟨⟨Z761,(R Z5422 u22 22),Z761,Z761⟩,⟨(R u91 Z1591 91),(R (R Z7146 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u101 Z2740 101),Z3880⟩,⟨⟨Z1001,Z6092,Z1001,Z1001⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z7455 u46 46) u110 110),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2924 57),Z4616⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z4855 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6666 u46 46) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 Z2159 108),(R u128 Z3299 128)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5179,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1496,(R (R Z6940 u46 46) u110 110),Z1496,Z1496⟩,(R Z2567 u52 52),Z3666⟩,⟨⟨(R Z801 u8 8),(R Z5505 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u128 Z1641 128),Z7248,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2805,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1032,Z6174,Z1032,Z1032⟩,⟨(R u101 Z1890 101),Z7522,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2947 57),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R (R Z4778 u8 8) u72 72),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R Z1143 u85 85),(R (R Z6326 u46 46) u110 110),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1959 37),(R (R Z7661 u46 46) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z507 u66 66),(R (R (R Z4901 u8 8) u72 72) u124 124),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1358,(R (R Z6787 u46 46) u110 110),Z1358,Z1358⟩,(R (R u108 Z2270 108) u124 124),Z3385⟩,⟨⟨Z688,(R Z5323 u22 22),Z688,Z688⟩,⟨Z1536,Z7006,Z1536,Z1536⟩,(R u116 Z2627 116),Z3811⟩,⟨⟨Z911,Z5998,Z911,Z911⟩,⟨(R Z1760 u66 66),Z7334,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2862,Z4128⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1194,Z6488,Z1194,Z1194⟩,⟨Z2028,(R (R Z7757 u46 46) u110 110),Z2028,Z2028⟩,(R u121 Z3143 121)⟩,⟨⟨Z565,(R Z5088 u22 22),Z565,Z565⟩,⟨(R u91 Z1390 91),Z6854,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u47 Z2386 47),Z3517⟩,⟨⟨Z726,Z5361,Z726,Z726⟩,⟨(R u27 Z1558 27),Z7085,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R (R u116 Z2697 116) u124 124),Z3860⟩,⟨⟨(R u91 Z964 91),Z6054,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1818,Z7402,Z1818,Z1818⟩,(R u128 (R u116 Z2896 116) 128),(R Z4354 u22 22)⟩⟩,⟨⟨⟨Z293,(R (R Z4834 u8 8) u72 72),Z293,Z293⟩,⟨Z1228,Z6562,Z1228,Z1228⟩,(R u121 Z2100 121),(R Z3209 u110 110)⟩,⟨⟨(R u108 Z607 108),Z5136,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1422 91),Z6907,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2516 121),Z3596⟩,⟨⟨(R Z773 u111 111),(R Z5430 u22 22),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1598 91),(R (R Z7182 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2776 u22 22) u38 38),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z1016,Z6110,Z1016,Z1016⟩,⟨(R u116 Z1856 116),Z7465,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2932 121),(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4863 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6717,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2194 u44 44),(R u128 Z3306 128)⟩,⟨⟨Z656,Z5188,Z656,Z656⟩,⟨Z1503,(R (R Z6953 u46 46) u110 110),Z1503,Z1503⟩,Z2574,Z3691⟩,⟨⟨Z809,Z5770,Z809,Z809⟩,⟨(R u128 Z1645 128),(R (R Z7259 u46 46) u110 110),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2815,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z1036,Z6198,Z1036,Z1036⟩,⟨(R u101 Z1894 101),Z7531,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2951 57),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1147,Z6358,Z1147,Z1147⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7688,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u27 Z518 27),Z5064,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1377 27),Z6798,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R u108 Z2275 108) u124 124),Z3432⟩,⟨⟨Z703,Z5328,Z703,Z703⟩,⟨Z1540,(R (R Z7025 u46 46) u110 110),Z1540,Z1540⟩,Z2646,Z3823⟩,⟨⟨Z922,Z6018,Z922,Z922⟩,⟨Z1765,(R (R Z7356 u46 46) u110 110),Z1765,Z1765⟩,(R (R Z2880 u52 52) u64 64),Z4154⟩⟩,⟨⟨⟨Z175,(R (R (R Z4811 u8 8) u22 22) u72 72),Z175,Z175⟩,⟨(R Z1198 u85 85),(R (R Z6512 u46 46) u110 110),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7785 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3155⟩,⟨⟨(R Z590 u44 44),(R Z5096 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1394,(R (R Z6872 u46 46) u110 110),Z1394,Z1394⟩,(R u47 Z2394 47),Z3525⟩,⟨⟨(R u47 Z737 47),Z5372,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u27 Z1565 27),Z7108,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 Z2703 37),Z3864⟩,⟨⟨(R u91 Z973 91),Z6064,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1831,Z7409,Z1831,Z1831⟩,(R u128 Z2900 128),Z4374⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4842 u8 8) u72 72),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1236,Z6590,Z1236,Z1236⟩,Z2112,(R u128 Z3241 128)⟩,⟨⟨(R u108 Z611 108),Z5159,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1428 91),Z6923,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2537,Z3619⟩,⟨⟨Z780,(R Z5453 u22 22),Z780,Z780⟩,⟨(R Z1629 u64 64),Z7205,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2794,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u116 Z1022 116),Z6134,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1860 116),Z7486,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2936 121),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z4874 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1330,Z6723,Z1330,Z1330⟩,Z2211,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z669,Z5195,Z669,Z669⟩,⟨Z1510,Z6973,Z1510,Z1510⟩,(R u116 Z2581 116),Z3708⟩,⟨⟨(R Z824 u72 72),Z5954,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1649,(R (R Z7280 u46 46) u110 110),Z1649,Z1649⟩,Z2829,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z6222,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1898 101),Z7544,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2977 121),(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23185 ok23185)
