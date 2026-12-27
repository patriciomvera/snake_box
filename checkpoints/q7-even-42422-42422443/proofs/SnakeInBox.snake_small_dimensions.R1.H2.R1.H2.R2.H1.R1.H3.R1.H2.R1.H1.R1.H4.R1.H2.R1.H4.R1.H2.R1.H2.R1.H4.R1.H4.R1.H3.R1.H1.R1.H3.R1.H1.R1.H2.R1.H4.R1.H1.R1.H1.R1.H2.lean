import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s24637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021519816441908) (lf 57349) (lf 57349)) (node (lf 7315234853) (lf 1112485875721568288) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785941) (lf 9445624759837960749076) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 1071978764487606340) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525703317) (lf 8486258964412544385052) (lf 117108525703317) (lf 117108525703317)) (node (lf 466983) (lf 130853897093188) (lf 466983) (lf 466983)) (node (lf 140202699612319) (lf 999883785980477466) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162371) (lf 8781713149551467921500) (lf 3162371) (lf 3162371))) (node (node (lf 10537361557) (lf 98967589650476) (lf 10537361557) (lf 10537361557)) (node (lf 8388976669) (lf 6051225688587089690638) (lf 8388976669) (lf 8388976669)) (node (lf 9076870068535266394310) (lf 1071944679627030560) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293509)) (node (node (lf 11208532131) (lf 8486511196778003169364) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 120955809267726) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696787118) (lf 8781650068370359042084) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 1035937878545055816) (lf 4764852231) (lf 4764852231)) (node (lf 4228243471) (lf 1112519960582537248) (lf 4228243471) (lf 4228243471)) (node (lf 1794139) (lf 8781641052375011262484) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 130855172161606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429659287) (lf 9150539909450900865052) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 135804450734160) (lf 2023591) (lf 2023591)) (node (lf 12987084341976450695200) (lf 8781650062872800903194) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227927)) (node (node (lf 52228882915343) (lf 126455380754476) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325103) (lf 8117288046444081840142) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659657) (lf 8781695102167609573408) (lf 128108608659657) (lf 128108608659657)) (lf 3490133)) (node (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695939) (lf 9445795893325266255886) (lf 1695939) (lf 1695939)) (node (lf 1859763) (lf 8117459201921619902512) (lf 1859763) (lf 1859763)) (lf 878304192388087836))) (node (node (node (lf 113811198828687) (lf 1117015865977405536) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719401) (lf 1062947929356861476) (lf 3288719401) (lf 3288719401)) (node (lf 1810525) (lf 9445453626350655242266) (lf 1810525) (lf 1810525)) (node (lf 140203773386943) (lf 15972810832) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416458905) (lf 9298275991627431346204) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 16577839214) (lf 12416622745) (lf 12416622745)) (node (lf 55531981545509) (lf 9445471644047699640352) (lf 55531981545509) (lf 55531981545509)) (lf 3375401)) (node (node (lf 8191210140627843104918) (lf 9298023803242437673012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 9445471634152094990350) (lf 141300197695665) (lf 141300197695665)) (node (lf 909419) (lf 11006410788) (lf 909419) (lf 909419)) (lf 3359079)) (node (node (lf 1035923583082487970) (lf 806232304161914900) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1695823) (lf 8117288049742616723476) (lf 1695823) (lf 1695823)) (node (lf 16980549845) (lf 8560280138883256778800) (lf 16980549845) (lf 16980549845)) (lf 13087522846))) (node (node (node (lf 10134659219) (lf 7822194189957278826520) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 1044933531652653104) (lf 417811) (lf 417811)) (node (lf 139103053717661) (lf 8560081968405024210970) (lf 139103053717661) (lf 139103053717661)) (node (lf 14167680482238421270592) (lf 122060555403356) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 981886983818403986) (lf 8412553059507934543912) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362559533) (lf 1153051258992459884) (lf 4362559533) (lf 4362559533)) (node (lf 1062977070778040484) (lf 1062937480237973536) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3408183)) (node (node (lf 88521357631641) (lf 126456320278586) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926090784102505085681668) (lf 1152999578522910734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139104127590573) (lf 1062939679261327396) (lf 139104127590573) (lf 139104127590573)) (lf 3359091)) (node (node (lf 12416589993) (lf 806241100657721370) (lf 12416589993) (lf 12416589993)) (node (lf 16040714383) (lf 96766955749396) (lf 16040714383) (lf 16040714383)) (node (lf 113643749955258445950943288) (lf 120952453726276) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1116999921515298860)))) (node (node (node (node (lf 548871) (lf 13087752250) (lf 548871) (lf 548871)) (node (lf 7315267629) (lf 1112497970349654048) (lf 7315267629) (lf 7315267629)) (node (lf 1098999269653364884) (lf 1044916484390387732) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372081034554964132026) (lf 1153049056546455620) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 954848893111279762) (lf 8412499009715336232988) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1515699) (lf 13289021510) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161129118) (lf 1153006175592775706) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3318163) (lf 8781713156148537688168) (lf 3318163) (lf 3318163))) (node (node (lf 14832378013) (lf 9297996777246626889772) (lf 14832378013) (lf 14832378013)) (node (lf 4362592315) (lf 693632413309550606) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 127554087092256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162443)) (node (node (lf 29140078370853) (lf 9298185950421209350228) (lf 29140078370853) (lf 29140078370853)) (node (lf 876621) (lf 130851414065166) (lf 876621) (lf 876621)) (node (lf 2056437) (lf 9445795905419894161444) (lf 2056437) (lf 2056437)) (lf 878288798956634136))) (node (node (node (lf 1638552) (lf 1008922877850550356) (lf 1638552) (lf 1638552)) (node (lf 105015240155279) (lf 891811143516471332) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586587) (lf 8781695095570539806740) (lf 6107586587) (lf 6107586587)) (node (lf 1139548161054703836) (lf 8707854103567829532742) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 963857191877664914) (lf 123155772080156) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362543157) (lf 129754385449040) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490593) (lf 8781713113267584204826) (lf 141302345490593) (lf 141302345490593)) (lf 3195163)) (node (node (lf 88521357582479) (lf 102266258800686) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325167) (lf 8781370833098833657870) (lf 17114325167) (lf 17114325167)) (node (lf 128108608430249) (lf 9445804910420125663264) (lf 128108608430249) (lf 128108608430249)) (lf 3195229)) (node (node (lf 1026919682631073957) (lf 136354877866086) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1925339) (lf 693635711844433940) (lf 1925339) (lf 1925339)) (node (lf 8121131109) (lf 11811815472) (lf 8121131109) (lf 8121131109)) (lf 1008913529384468508))) (node (node (node (lf 113261375897743) (lf 15301640259) (lf 113261375897743) (lf 113261375897743)) (node (lf 11215908654132681343016) (lf 98418102403120) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 68725987057749) (lf 738675006653104154) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445881518900173848766) (lf 1062970465587003472) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 50031738724379) (lf 8412526032412612132894) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 1112516666074136668) (lf 16711688377) (lf 16711688377)) (node (lf 64328745918533) (lf 96767761055776) (lf 64328745918533) (lf 64328745918533)) (lf 3162411)) (node (node (lf 2214846493) (lf 123157382692916) (lf 2214846493) (lf 2214846493)) (node (lf 1153027620231119024) (lf 96766553096206) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16846266603) (lf 1153011673150816292) (lf 16846266603) (lf 16846266603)) (lf 3309929)) (node (node (lf 57728185999397) (lf 98416223453204) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465167) (lf 8781370836397368541204) (lf 5436465167) (lf 5436465167)) (node (lf 16443416757) (lf 8781650074967428808752) (lf 16443416757) (lf 16443416757)) (lf 878304193193394216))) (node (node (node (lf 7748434236364146507923) (lf 6862900449926877265948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 108863664209988) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811278492) (lf 10335322138) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304358969569) (lf 140752253354076) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 2214830107) (lf 8265096200508301541416) (lf 2214830107) (lf 2214830107)) (node (lf 3959857181) (lf 6493920524759159963662) (lf 3959857181) (lf 3959857181)) (node (lf 1892455) (lf 108862389141536) (lf 1892455) (lf 1892455)) (lf 3277117)) (node (node (lf 123708011454623) (lf 9298276008120105762874) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768226848834) (lf 8191246159524894654478) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135037413930401964) (lf 122056797306916) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3252619)) (node (node (lf 3959808045) (lf 98416626106394) (lf 3959808045) (lf 3959808045)) (node (lf 5839167571) (lf 81369229721620) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185273) (lf 140746078945348) (lf 141303956185273) (lf 141303956185273)) (lf 1008913530592428078)))) (node (node (node (node (lf 9518817198302440767492) (lf 954870336271843392) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906250925) (lf 135800424103968) (lf 15906250925) (lf 15906250925)) (node (lf 12618104422856248672278) (lf 120956211920916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658067549) (lf 999907975236288582) (lf 8658067549) (lf 8658067549))) (node (node (lf 1237015) (lf 8412553052910864777244) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 1112511167039520838) (lf 2023609) (lf 2023609)) (node (lf 53332690051153) (lf 129752707727386) (lf 53332690051153) (lf 53332690051153)) (lf 3383707)) (node (node (lf 18144022454287) (lf 8412616112101741101100) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341791) (lf 8559982882616152113166) (lf 4228341791) (lf 4228341791)) (node (lf 57731273498665) (lf 8560280130087163756576) (lf 57731273498665) (lf 57731273498665)) (lf 3293515)) (node (node (lf 88255274414894044026257412) (lf 125359358771296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 745539) (lf 8707854072781503954958) (lf 745539) (lf 745539)) (node (lf 2056439) (lf 11811717168) (lf 2056439) (lf 2056439)) (lf 878307490654584856))) (node (node (node (lf 1671324) (lf 1144030866671910996) (lf 1671324) (lf 1671324)) (node (lf 131404458745999) (lf 12013830180) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853203) (lf 6493974574551758274586) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634747966) (lf 8781650087062056714310) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10330428900450345598996) (lf 125354795368476) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543145) (lf 140754065293392) (lf 4362543145) (lf 4362543145)) (node (lf 140752589668512) (lf 7305649331493499338784) (lf 140752589668512) (lf 140752589668512)) (lf 3326235)) (node (node (lf 122608365609119) (lf 9150611976940543574062) (lf 122608365609119) (lf 122608365609119)) (node (lf 8657575985) (lf 7305649321597894688782) (lf 8657575985) (lf 8657575985)) (node (lf 136904835670185) (lf 96768029491236) (lf 136904835670185) (lf 136904835670185)) (lf 3342685)) (node (node (lf 6912598055) (lf 891811142040076302) (lf 6912598055) (lf 6912598055)) (node (lf 6241787981) (lf 8707556838504631844884) (lf 6241787981) (lf 6241787981)) (node (lf 8389566517) (lf 1071953475720052784) (lf 8389566517) (lf 8389566517)) (lf 1144021518205829148))) (node (node (node (lf 5436219407) (lf 15436636262) (lf 5436219407) (lf 5436219407)) (node (lf 106114751766697) (lf 98418102501424) (lf 106114751766697) (lf 106114751766697)) (node (lf 105180088500219139439820828) (lf 8781388854094412939290) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70927023841377) (lf 1062971565098647632) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10404369013426366930962) (lf 8486403080700132130846) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1531963) (lf 1153042462899437660) (lf 1531963) (lf 1531963)) (node (lf 107598382910851810972958756) (lf 8707655924293503942688) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3309867)) (node (node (lf 6509830175) (lf 9298023806540972556346) (lf 6509830175) (lf 6509830175)) (node (lf 1597507) (lf 8781442890692871716878) (lf 1597507) (lf 1597507)) (node (lf 68726792429613) (lf 8191246171619522560036) (lf 68726792429613) (lf 68726792429613)) (lf 3260781)) (node (node (lf 10920940896786848227366) (lf 1112511163684077588) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449862223) (lf 90169885884436) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 108857020432452) (lf 974951) (lf 974951)) (lf 1008913530189774888))) (node (node (node (lf 83418980732527781374738436) (lf 9150296715071022415900) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7852171301) (lf 2023492) (lf 7852171301) (lf 7852171301)) (node (lf 69825498701911) (lf 1071941381092048922) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224751809) (lf 129757942218856) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 6241361947) (lf 125355600674856) (lf 6241361947) (lf 6241361947)) (node (lf 8389091357) (lf 81373390077966) (lf 8389091357) (lf 8389091357)) (node (lf 108203214782563847118798886) (lf 8707755003485306273824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375425)) (node (node (lf 123708011454617) (lf 138551351017536) (lf 123708011454617) (lf 123708011454617)) (node (lf 963883583378350274) (lf 9445624756539425865742) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 13503516619794991923246) (lf 140748495257636) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251)) (node (node (lf 1342130966965370924) (lf 999897533902471194) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698586323) (lf 1044916484390289428) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521933496) (lf 15838576708) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 878304193998700596)))) (node (node (node (node (lf 13020446866) (lf 1116999922857476160) (lf 13020446866) (lf 13020446866)) (node (lf 3288719375) (lf 1112511164489383968) (lf 3288719375) (lf 3288719375)) (node (lf 1108007568553951382) (lf 130851816718356) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180253) (lf 120959567364166) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838725143) (lf 9298023790048298139676) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 1071965574978715718) (lf 1564839) (lf 1564839)) (node (lf 53332689952801) (lf 8707854079378573721626) (lf 53332689952801) (lf 53332689952801)) (lf 3391763)) (node (node (lf 52229017165839) (lf 8486529189186280128556) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575611) (lf 720654010268516366) (lf 12953575611) (lf 12953575611)) (node (lf 66527500738601) (lf 8560289137286418513952) (lf 66527500738601) (lf 66527500738601)) (lf 3244369)) (node (node (lf 125906229436579) (lf 136354475212896) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695949) (lf 8781650056275731136526) (lf 1695949) (lf 1695949)) (node (lf 2056419) (lf 1062946276330995760) (lf 2056419) (lf 2056419)) (lf 1116999920173121560))) (node (node (node (lf 3154370575) (lf 1144031966183538774) (lf 3154370575) (lf 3154370575)) (node (lf 1071961176731410574) (lf 999897534573559844) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070875) (lf 87971265249306) (lf 14967070875) (lf 14967070875)) (node (lf 141304358887647) (lf 14764703824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268893333) (lf 9150620974244193681436) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 16577708126) (lf 8120639529) (lf 8120639529)) (node (lf 15369789603) (lf 8191093047033168429088) (lf 15369789603) (lf 15369789603)) (lf 3227941)) (node (node (lf 122606218043535) (lf 7822257255745224917044) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691323553) (lf 8191093037137563779086) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117020815994978472) (lf 8707655926492527198244) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3514795)) (node (node (lf 15503532199) (lf 1062947927880466446) (lf 15503532199) (lf 15503532199)) (node (lf 7315628109) (lf 720657308803399700) (lf 7315628109) (lf 7315628109)) (node (lf 16712114405) (lf 129754184122416) (lf 16712114405) (lf 16712114405)) (lf 878304192522305566))) (node (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944616) (lf 990890336124108848) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103053766869) (lf 792718202181648410) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023611969) (lf 1071984262045827152) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 120407194837147) (lf 125354929586206) (lf 120407194837147) (lf 120407194837147)) (node (lf 137451705688242) (lf 1071978769118249054) (lf 137451705688242) (lf 137451705688242)) (node (lf 134706081112293) (lf 10737975328) (lf 134706081112293) (lf 134706081112293)) (lf 3391797)) (node (node (lf 4362346521) (lf 9298167921729048674362) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 990869989521653774) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845393964) (lf 11006509092) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3244399)) (node (node (lf 15637749927) (lf 1071955127537877012) (lf 15637749927) (lf 15637749927)) (node (lf 16040714439) (lf 9445471637450629873684) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 1044943972181000260) (lf 2023655) (lf 2023655)) (lf 878300894926897196))) (node (node (node (lf 86321931657363) (lf 6862945485923151052828) (lf 86321931657363) (lf 86321931657363)) (node (lf 828761849185206420) (lf 127555362160708) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025195679) (lf 8191246166121964421146) (lf 123710025195679) (lf 123710025195679)) (node (lf 1157564759124410560) (lf 8707863122861712195676) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 6241361941) (lf 7822203208151649861676) (lf 6241361941) (lf 6241361941)) (node (lf 8389140525) (lf 8707529813608332689422) (lf 8389140525) (lf 8389140525)) (node (lf 131407277777095) (lf 990879885126402080) (lf 131407277777095) (lf 131407277777095)) (lf 3178821)) (node (node (lf 1008911880453079192) (lf 125357748158536) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 1044913185855504398) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 8781641061171104284708) (lf 140203773452463) (lf 140203773452463)) (lf 3187075)) (node (node (lf 3288703013) (lf 1071955127940530202) (lf 3288703013) (lf 3288703013)) (node (lf 8043744303020015894674) (lf 108861583835156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523833435) (lf 1044956066809086020) (lf 8523833435) (lf 8523833435)) (lf 1008913530995081268))))) (node (node (node (node (node (lf 155653) (lf 878307492936286266) (lf 155653) (lf 155653)) (node (lf 892973) (lf 98417028661280) (lf 892973) (lf 892973)) (node (lf 134155184283858) (lf 9932767252) (lf 134155184283858) (lf 134155184283858)) (node (lf 17114816731) (lf 1153043558988234820) (lf 17114816731) (lf 17114816731))) (node (node (lf 117110136316053) (lf 92369446043676) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 135805658841156) (lf 466967) (lf 466967)) (node (lf 9371954918371161194702) (lf 1044919782925271066) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227907) (lf 9445804943405474496604) (lf 3227907) (lf 3227907))) (node (node (lf 14832345243) (lf 9297969755648862617644) (lf 14832345243) (lf 14832345243)) (node (lf 11658630516849915559964) (lf 6493947546356924235790) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 9076870068535266394278) (lf 1153009474127659040) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162439)) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (node (lf 15638012103) (lf 122055320911886) (lf 15638012103) (lf 15638012103)) (node (lf 958563) (lf 8781695104366632828964) (lf 958563) (lf 958563)) (lf 3441023))) (node (node (node (lf 4764917767) (lf 13423370312) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 1153057305031344160) (lf 7449468943) (lf 7449468943)) (node (lf 6376104027) (lf 8560289130689348747284) (lf 6376104027) (lf 6376104027)) (node (lf 1153060609606975724) (lf 140750776959046) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10671546515) (lf 9298113862040845713436) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 122057803939920) (lf 2023575) (lf 2023575)) (node (lf 12987084341976316379168) (lf 9445732849527552720922) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3424537)) (node (node (lf 88521357615247) (lf 9150620983040286703660) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325087) (lf 8191075022739054264334) (lf 12819325087) (lf 12819325087)) (node (lf 128108608659625) (lf 9445777888822361391136) (lf 128108608659625) (lf 128108608659625)) (lf 3359063)) (node (node (lf 810742502202319010) (lf 136354743648356) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1794255) (lf 6051225691885624573972) (lf 1794255) (lf 1794255)) (node (lf 1728691) (lf 8191246178216592326704) (lf 1728691) (lf 1728691)) (lf 878307490923020316))) (node (node (node (lf 11678236815) (lf 1135030264486920288) (lf 11678236815) (lf 11678236815)) (node (lf 4362477615) (lf 1112518861339328548) (lf 4362477615) (lf 4362477615)) (node (lf 53332555817045) (lf 6493992588950267789338) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445881521099734106334) (lf 17180917840) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 828750302635278484) (lf 9372062967922403770396) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 999920075568562268) (lf 16711622837) (lf 16711622837)) (node (lf 59930430971973) (lf 792721499911225376) (lf 59930430971973) (lf 59930430971973)) (lf 3424553)) (node (node (lf 8191210140627843104910) (lf 8412616116499787612212) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695649) (lf 792711604306575374) (lf 141300197695649) (lf 141300197695649)) (node (lf 876643) (lf 990882084149559332) (lf 876643) (lf 876643)) (lf 3424615)) (node (node (lf 1384489) (lf 806241100255068180) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 8191075026037589147668) (lf 5436465223) (lf 5436465223)) (node (lf 16980549813) (lf 8707854091473201627184) (lf 16980549813) (lf 16980549813)) (lf 1135014319085289502))) (node (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 1062947930162167856) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344076) (lf 8781442897289941483546) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304359002361) (lf 127558113624156) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 981886983952621714) (lf 102265856147496) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362559517) (lf 5682263785514463297550) (lf 4362559517) (lf 4362559517)) (node (lf 1099005867797004452) (lf 1071944679626932256) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3522871)) (node (node (lf 106113677910173) (lf 9298194943326812946490) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 891790796914212878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135037413930598604) (lf 1071946878650286116) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3391859)) (node (node (lf 15637815465) (lf 1112485875318915098) (lf 15637815465) (lf 15637815465)) (node (lf 6510223439) (lf 8117360107336654782484) (lf 6510223439) (lf 6510223439)) (node (lf 13872528070710259515448) (lf 122052099571780) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878300895061114926)))) (node (node (node (node (lf 286739) (lf 1116999922454822970) (lf 286739) (lf 286739)) (node (lf 7315234853) (lf 87966299349024) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283796) (lf 1062930883168305172) (lf 134155184283796) (lf 134155184283796)) (node (lf 2072701) (lf 1153051255569743940) (lf 2072701) (lf 2072701))) (node (node (lf 954862087250813074) (lf 95667980976156) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564857) (lf 16577511494) (lf 1564857) (lf 1564857)) (node (lf 9371954918370892693662) (lf 120956614574106) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326211) (lf 9445795942803289505896) (lf 3326211) (lf 3326211))) (node (node (lf 14832345237) (lf 8412580083304722071596) (lf 14832345237) (lf 14832345237)) (node (lf 4362592303) (lf 84671925010446) (lf 4362592303) (lf 4362592303)) (node (lf 1908841) (lf 129753110380576) (lf 1908841) (lf 1908841)) (lf 3195211)) (node (node (lf 55528894308389) (lf 138552693194836) (lf 55528894308389) (lf 55528894308389)) (node (lf 647235) (lf 140747018862606) (lf 647235) (lf 647235)) (node (lf 2007267) (lf 9445804912619148918820) (lf 2007267) (lf 2007267)) (lf 878294296514854936))) (node (node (node (lf 1638568) (lf 1026937276360065108) (lf 1638568) (lf 1638568)) (node (lf 131404458762415) (lf 1112497970618089508) (lf 131404458762415) (lf 131404458762415)) (node (lf 8255135771) (lf 9445777882225291624468) (lf 8255135771) (lf 8255135771)) (node (lf 1153060609204256988) (lf 9445723866517553774662) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1253401) (lf 9150593952646429409308) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 135805524607056) (lf 3825639465) (lf 3825639465)) (node (lf 141302345474209) (lf 9445804907121590779930) (lf 141302345474209) (lf 141302345474209)) (lf 3244315)) (node (node (lf 122606352326807) (lf 105564793733166) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325151) (lf 9445453619753585475598) (lf 17114325151) (lf 17114325151)) (node (lf 136904835899593) (lf 792723698934480932) (lf 136904835899593) (lf 136904835899593)) (lf 3244381)) (node (node (lf 1368103) (lf 806232303759261710) (lf 1368103) (lf 1368103)) (node (lf 1053962173398220994) (lf 84672327663636) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8121131093) (lf 990888681219424304) (lf 8121131093) (lf 8121131093)) (lf 13087506460))) (node (node (node (lf 113261375897743) (lf 15302418532) (lf 113261375897743) (lf 113261375897743)) (node (lf 97318524526761) (lf 891811144321777712) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332555767837) (lf 90170288537626) (lf 53332555767837) (lf 53332555767837)) (node (lf 9408965512754617893054) (lf 1071977664975962192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10404224882845128286226) (lf 8264979101420431556638) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416524441) (lf 1062970470351863900) (lf 12416524441) (lf 12416524441)) (node (lf 59930162274341) (lf 8117360113933724549152) (lf 59930162274341) (lf 59930162274341)) (lf 3195179)) (node (node (lf 2214846489) (lf 125356405981236) (lf 2214846489) (lf 2214846489)) (node (lf 1153027620231119008) (lf 8117360104038119899150) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943843) (lf 891802891542118436) (lf 16040943843) (lf 16040943843)) (lf 3178861)) (node (node (lf 10920724719606218145828) (lf 135799618797588) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6375989319) (lf 6493992585651732906004) (lf 6375989319) (lf 6375989319)) (node (lf 9298276040562678857908) (lf 8707908134668730171440) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 878307491728326696))) (node (node (node (lf 1220629) (lf 8264852999531353325596) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 135802974158916) (lf 1482805) (lf 1482805)) (node (lf 9298167940976408625308) (lf 990876586591420442) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358969537) (lf 129757271130206) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 51129505521691) (lf 8412670153098246389800) (lf 51129505521691) (lf 51129505521691)) (node (lf 8389091381) (lf 666610814739972110) (lf 8389091381) (lf 8389091381)) (node (lf 61029942616135) (lf 8117459193125526880288) (lf 61029942616135) (lf 61029942616135)) (lf 3309885)) (node (node (lf 106113677893785) (lf 123158187999296) (lf 106113677893785) (lf 106113677893785)) (node (lf 98530627489893313900199942) (lf 8560181040999756775438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1135037413527748780) (lf 127554355527716) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3375481)) (node (node (lf 7181131823) (lf 135800021450778) (lf 7181131823) (lf 7181131823)) (node (lf 6107603027) (lf 9932668948) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284712) (lf 14764703812) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 13087653934)))) (node (node (node (node (lf 1335443) (lf 963877535526600768) (lf 1335443) (lf 1335443)) (node (lf 15906218149) (lf 16577200160) (lf 15906218149) (lf 15906218149)) (node (lf 122609976631495) (lf 122055723565076) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389501021) (lf 1062958370958999622) (lf 8389501021) (lf 8389501021))) (node (node (lf 2080579607) (lf 102265050841116) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 1044943977214443590) (lf 1564851) (lf 1564851)) (node (lf 70925010329693) (lf 130852219371546) (lf 70925010329693) (lf 70925010329693)) (lf 3211535)) (node (node (lf 52229017165851) (lf 109962706092076) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 8781343811501069385742) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755017) (lf 8707854082677108604960) (lf 66527500755017) (lf 66527500755017)) (lf 3342667)) (node (node (lf 95119098552483) (lf 9298185957018279116896) (lf 95119098552483) (lf 95119098552483)) (node (lf 876611) (lf 8781641049076476379150) (lf 876611) (lf 876611)) (node (lf 2023651) (lf 990888681219326000) (lf 2023651) (lf 2023651)) (lf 963877532842246168))) (node (node (node (lf 1671340) (lf 1008923977362178134) (lf 1671340) (lf 1671340)) (node (lf 855780697969049742) (lf 16577232932) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16846135515) (lf 720660607338283034) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634616894) (lf 8707908146763358076998) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1261038684137005078) (lf 9150611967044938924060) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543129) (lf 14765416540) (lf 4362543129) (lf 4362543129)) (node (lf 140752589652128) (lf 738678305187987488) (lf 140752589652128) (lf 140752589652128)) (lf 3178785)) (node (node (lf 87421577519247) (lf 138550143057966) (lf 87421577519247) (lf 87421577519247)) (node (lf 8657575969) (lf 738668409583337486) (lf 8657575969) (lf 8657575969)) (node (lf 1117020816129425576) (lf 8117360116132747804708) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 1112497969141694478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315529805) (lf 8781343814799604269076) (lf 7315529805) (lf 7315529805)) (node (lf 7852564533) (lf 120958090969136) (lf 7852564533) (lf 7852564533)) (lf 878294296917508126))) (node (node (node (lf 5436219425) (lf 1135033563021803622) (lf 5436219425) (lf 5436219425)) (node (lf 864788446912544936) (lf 96765009854512) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105181121531399715726917660) (lf 9445471640749164757018) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70927023841345) (lf 1071978764487606352) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10404369013426501148690) (lf 8265096195010743402526) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 516155) (lf 1153057309057876060) (lf 516155) (lf 516155)) (node (lf 107598678076773038304034852) (lf 8781442900588476366880) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3326251)) (node (node (lf 2214830105) (lf 116560715481146) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 891790796243107854) (lf 565315) (lf 565315)) (node (lf 13429788191944845590604) (lf 8560181053094384680996) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3309933)) (node (node (lf 10920940896786848227364) (lf 1044933529773604884) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6375989263) (lf 8117306064141126238228) (lf 6375989263) (lf 6375989263)) (node (lf 974935) (lf 13288128580) (lf 974935) (lf 974935)) (lf 13087604776))) (node (node (node (lf 83418980840614172431630340) (lf 9297870667660967264284) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568007182266614972436) (lf 120958292295748) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332690001951) (lf 1153006175592677402) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224555201) (lf 130857722298476) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 2214830101) (lf 126455112319016) (lf 2214830101) (lf 2214830101)) (node (lf 4362510381) (lf 8117234003248553295886) (lf 4362510381) (lf 4362510381)) (node (lf 108203214755541699262988326) (lf 8781541979780278698016) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3440961)) (node (node (lf 864779649745649816) (lf 139650862661696) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1035941177416278210) (lf 9530114062) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 13503584176538449985582) (lf 8191345250811324891172) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473785)) (node (node (lf 1342130966965354530) (lf 999883787658313754) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698602707) (lf 1071938082557165588) (lf 14698602707) (lf 14698602707)) (node (lf 1153058410315186360) (lf 15972810820) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 878307492533633076)))) (node (node (node (node (lf 2483200005) (lf 1135014321366990912) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 1044933530578911264) (lf 7449485359) (lf 7449485359)) (node (lf 1108003719927611542) (lf 140747421515796) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719085) (lf 122059079008326) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84023517438318590189256710) (lf 109961632350236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564823) (lf 1466448) (lf 1564823) (lf 1564823)) (node (lf 70925010313297) (lf 8781641055673546145818) (lf 70925010313297) (lf 70925010313297)) (lf 3227925)) (node (node (lf 17044242358287) (lf 125355869110316) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575599) (lf 7305631307199385174030) (lf 12953575599) (lf 12953575599)) (node (lf 57731139051561) (lf 8707863089876363362336) (lf 57731139051561) (lf 57731139051561)) (lf 3260753)) (node (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679555) (lf 8707908115977032499214) (lf 1679555) (lf 1679555)) (node (lf 2056403) (lf 1071953475719954480) (lf 2056403) (lf 2056403)) (lf 1144021517937393688))) (node (node (node (lf 5301854223) (lf 1026943873429831776) (lf 5301854223) (lf 5301854223)) (node (lf 8781505959783715618958) (lf 1112511164757819428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569883) (lf 8560009910810986151962) (lf 14698569883) (lf 14698569883)) (node (lf 141304358887615) (lf 14898937936) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805780631) (lf 136349911810076) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 15839158380) (lf 8120639513) (lf 8120639513)) (node (lf 15504007331) (lf 8560027928508030550048) (lf 15504007331) (lf 15504007331)) (lf 3309861)) (node (node (lf 122608365592719) (lf 9297996781644673400884) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197744817) (lf 8560027918612425900046) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925227) (lf 8781442902787499622436) (lf 1925227) (lf 1925227)) (lf 3375461)) (node (node (lf 11745419427) (lf 693635709898276884) (lf 11745419427) (lf 11745419427)) (node (lf 15906611405) (lf 7305631310497920057364) (lf 15906611405) (lf 15906611405)) (node (lf 16712114389) (lf 130853695766576) (lf 16712114389) (lf 16712114389)) (lf 878307491057238046))) (node (node (node (lf 1812111379) (lf 1135043458626453624) (lf 1812111379) (lf 1812111379)) (node (lf 434227) (lf 1112510066051481648) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 96767358402586) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889590881) (lf 1153049056546455632) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 837756402579759250) (lf 138549069316126) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004372998078618) (lf 1153057309192093790) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307766132901) (lf 990879885126303776) (lf 130307766132901) (lf 130307766132901)) (lf 3473717)) (node (node (lf 6509830169) (lf 8486529196882861523002) (lf 6509830169) (lf 6509830169)) (node (lf 1859779) (lf 1044913185855406094) (lf 1859779) (lf 1859779)) (node (lf 110016824868412175078228012) (lf 990882084149657636) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3285391)) (node (node (lf 11879653541) (lf 806232304564568090) (lf 11879653541) (lf 11879653541)) (node (lf 13893165199) (lf 792714902841458708) (lf 13893165199) (lf 13893165199)) (node (lf 2023639) (lf 1062958370958917700) (lf 2023639) (lf 2023639)) (lf 878307491996762156))) (node (node (node (lf 99516071190675) (lf 7822176177757792567324) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 135805256138820) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862871) (lf 9445624763136495632410) (lf 140202833862871) (lf 140202833862871)) (node (lf 1157564759124213952) (lf 8781650099156684619868) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 88521223397525) (lf 6862999537914772619308) (lf 88521223397525) (lf 88521223397525)) (node (lf 8389140509) (lf 8781316789903305113614) (lf 8389140509) (lf 8389140509)) (node (lf 131407277777063) (lf 999887084515360800) (lf 131407277777063) (lf 131407277777063)) (lf 3195205)) (node (node (lf 1008911880453062808) (lf 126457259802696) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 44535120453701) (lf 1062927584633421838) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773255855) (lf 9445723847825856102436) (lf 140203773255855) (lf 140203773255855)) (lf 3219847)) (node (node (lf 401453) (lf 806234503990509600) (lf 401453) (lf 401453)) (node (lf 1744981) (lf 8191246162823429537812) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 1062970465587003460) (lf 8523833403) (lf 8523833403)) (lf 13087703092))))) (node (node (node (node (node (lf 286725) (lf 954870335869190202) (lf 286725) (lf 286725)) (node (lf 3288703013) (lf 135800424005664) (lf 3288703013) (lf 3288703013)) (node (lf 120960574963860) (lf 990873288056635412) (lf 120960574963860) (lf 120960574963860)) (node (lf 17114816699) (lf 1062977062656868420) (lf 17114816699) (lf 17114816699))) (node (node (lf 117110136348821) (lf 9150341751067296202780) (lf 117110136348821) (lf 117110136348821)) (node (lf 516135) (lf 108863664291910) (lf 516135) (lf 516135)) (node (lf 8265145767599913156766) (lf 1062934181703188506) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260675) (lf 8707908159957497610334) (lf 3260675) (lf 3260675))) (node (node (lf 10805813397) (lf 7084387488397454164012) (lf 10805813397) (lf 10805813397)) (node (lf 11658900736126495326236) (lf 693632412504244238) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 9076843046387410583718) (lf 120957017227296) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211591)) (node (node (lf 1017911383462019235) (lf 9150593983432754987092) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15570903238) (lf 127552879132686) (lf 15570903238) (lf 15570903238)) (node (lf 111830139851395718072385586) (lf 9445777891021384646692) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3178881))) (node (node (node (lf 13490266265) (lf 1135017070347386952) (lf 13490266265) (lf 13490266265)) (node (lf 97318524477583) (lf 806241101328810020) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241869851) (lf 8707863083279293595668) (lf 6241869851) (lf 6241869851)) (node (lf 1153060609606975708) (lf 8191345269503022563398) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 135804584968272) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 141302345490653) (lf 8707908122574102265882) (lf 141302345490653) (lf 141302345490653)) (lf 3490073)) (node (node (lf 105014166282395) (lf 136350985551916) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325179) (lf 8560009904213916385294) (lf 17114325179) (lf 17114325179)) (node (lf 136904835915977) (lf 8781713116566119088160) (lf 136904835915977) (lf 136904835915977)) (lf 3490139)) (node (node (lf 1026915284316102818) (lf 138553766936676) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1794243) (lf 6493947549655459119124) (lf 1794243) (lf 1794243)) (node (lf 9224480056518695862450) (lf 8560181059691454447664) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954870333855924252))) (node (node (node (lf 13825720463) (lf 1144037463741677664) (lf 13825720463) (lf 13825720463)) (node (lf 4362477613) (lf 1071955128611618852) (lf 4362477613) (lf 4362477613)) (node (lf 68725987057755) (lf 738675005847797786) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445881521099734106302) (lf 999920069864292432) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269787) (lf 9372080982320913285148) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 1112511168515915868) (lf 12953526441) (lf 12953526441)) (node (lf 59930430971941) (lf 7305703374689027883040) (lf 59930430971941) (lf 59930430971941)) (lf 3457321)) (node (node (lf 8191210140627843072142) (lf 8412670159695316156468) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197630113) (lf 7305703364793423233038) (lf 141300197630113) (lf 141300197630113)) (node (lf 1007723) (lf 999889283538518052) (lf 1007723) (lf 1007723)) (lf 3178857)) (node (node (lf 26940786663461) (lf 98416223354900) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 8560009907512451268628) (lf 6376005711) (lf 6376005711)) (node (lf 16443547861) (lf 8781641067768174051376) (lf 16443547861) (lf 16443547861)) (lf 1144021518340046878))) (node (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 1112518862144634928) (lf 1532083) (lf 1532083)) (node (lf 8265136760400524181660) (lf 891797393312874522) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304359002337) (lf 129757136912476) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1286173) (lf 9297996775047603634216) (lf 1286173) (lf 1286173)) (node (lf 8389140539) (lf 5903624714399380570126) (lf 8389140539) (lf 8389140539)) (node (lf 1099008066820260004) (lf 1153009474127560736) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178813)) (node (node (lf 123705863954589) (lf 136351925076026) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115943859833552900) (lf 108861181181966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135037413930598572) (lf 1153011673150914596) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3424627)) (node (node (lf 15637881001) (lf 98416626008090) (lf 15637881001) (lf 15637881001)) (node (lf 6510223433) (lf 8560081965106489327636) (lf 6510223433) (lf 6510223433)) (node (lf 13872496543863466164280) (lf 129749620490308) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 878304193596047406)))) (node (node (node (node (lf 548883) (lf 1144021520219095098) (lf 548883) (lf 548883)) (node (lf 11879686309) (lf 98417028759584) (lf 11879686309) (lf 11879686309)) (node (lf 1761367) (lf 1071938082557263892) (lf 1761367) (lf 1761367)) (node (lf 70926889492573) (lf 13288210502) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 954862087519248530) (lf 9150368772665060474908) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515687) (lf 990900781685899334) (lf 1515687) (lf 1515687)) (node (lf 9371950412022486253726) (lf 122056126218266) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3514795)) (node (node (lf 990879889489084564) (lf 105564659515436) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8523358271) (lf 8117261024846317568014) (lf 8523358271) (lf 8523358271)) (node (lf 66527500755045) (lf 130852622024736) (lf 66527500755045) (lf 66527500755045)) (lf 3244363)) (node (node (lf 88253503491431971867082756) (lf 9298167937122211463254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 745551) (lf 8191345238716696985614) (lf 745551) (lf 745551)) (node (lf 2007251) (lf 891809487940780080) (lf 2007251) (lf 2007251)) (lf 878297595049787416))) (node (node (node (lf 13423149208) (lf 14228676692) (lf 13423149208) (lf 13423149208)) (node (lf 131403519221903) (lf 98417297195044) (lf 131403519221903) (lf 131403519221903)) (node (lf 104576584825608357357961242) (lf 8781713109969049321492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2089087) (lf 8560289158177139441734) (lf 2089087) (lf 2089087))) (node (node (lf 18143619768341) (lf 9298167905236374257692) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825639449) (lf 130853897093200) (lf 3825639449) (lf 3825639449)) (node (lf 140752589668572) (lf 6493992592248802672672) (lf 140752589668572) (lf 140752589668572)) (lf 3277083)) (node (node (lf 105014166282383) (lf 116559910174766) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 6493992582353198022670) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 7305703376888051138596) (lf 136904835899561) (lf 136904835899561)) (lf 3277149)) (node (node (lf 3154452519) (lf 806234502782550030) (lf 3154452519) (lf 3154452519)) (node (lf 1679437) (lf 8117261028144852451348) (lf 1679437) (lf 1679437)) (node (lf 8121131061) (lf 999895880608383024) (lf 8121131061) (lf 8121131061)) (lf 1116999920441557020))) (node (node (node (lf 3288604687) (lf 1117018065000661092) (lf 3288604687) (lf 3288604687)) (node (lf 106114751783085) (lf 1112497971423395888) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725718556701) (lf 8191093043734633545754) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 1153042459476590672) (lf 2105473) (lf 2105473))) (node (node (lf 10404368998033204142098) (lf 102265185058846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622825) (lf 1112518865097424988) (lf 16711622825) (lf 16711622825)) (node (lf 64328208785445) (lf 8191147090228696973344) (lf 64328208785445) (lf 64328208785445)) (lf 3244331)) (node (node (lf 35736342749209) (lf 9298185932829023305780) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231053472) (lf 8191147080333092323342) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16846282987) (lf 108862657576996) (lf 16846282987) (lf 16846282987)) (lf 3195245)) (node (node (lf 10920940892388331929636) (lf 12013699092) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731143) (lf 738671707312914452) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 8781695110963702595632) (lf 991351) (lf 991351)) (lf 954870334661230632))) (node (node (node (lf 46732801155093) (lf 8412426952121298173980) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639461) (lf 12013142084) (lf 3825639461) (lf 3825639461)) (node (lf 1826911) (lf 999883785980379162) (lf 1826911) (lf 1826911)) (node (lf 141304358772929) (lf 130856782774366) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1946378261) (lf 123156577386536) (lf 1946378261) (lf 1946378261)) (node (lf 3959791645) (lf 7305577264003856629774) (lf 3959791645) (lf 3959791645)) (node (lf 57731273252903) (lf 8191246169420499304480) (lf 57731273252903) (lf 57731273252903)) (lf 3326269)) (node (node (lf 123705863938201) (lf 125357211287616) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217785703672605851654) (lf 8707754993589701623822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999)) (lf 3408249)) (node (node (lf 1342104577880981538) (lf 990890334647713818) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5839151123) (lf 990873288056537108) (lf 5839151123) (lf 5839151123)) (node (lf 9445854497302812360888) (lf 14898937924) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1116999921649516590)))) (node (node (node (node (lf 1597587) (lf 1008913531800387648) (lf 1597587) (lf 1597587)) (node (lf 129754184655012) (lf 990879885126164512) (lf 129754184655012) (lf 129754184655012)) (node (lf 122609976533143) (lf 127553281785876) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224768237) (lf 1071965570347958342) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 5838675991) (lf 9150422815860589019164) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 1062958375723958342) (lf 1466535) (lf 1466535)) (node (lf 53332690051105) (lf 8191345245313766752282) (lf 53332690051105) (lf 53332690051105)) (lf 3440913)) (node (node (lf 52229017165847) (lf 9298113870836938735660) (lf 52229017165847) (lf 52229017165847)) (node (lf 8523341871) (lf 9445426598155821203470) (lf 8523341871) (lf 8523341871)) (node (lf 66527500754985) (lf 8781641058972081029152) (lf 66527500754985) (lf 66527500754985)) (lf 3178833)) (node (node (lf 99517145063587) (lf 126458870415456) (lf 99517145063587) (lf 99517145063587)) (node (lf 876635) (lf 9445723835731228196878) (lf 876635) (lf 876635)) (node (lf 2023635) (lf 999895880608284720) (lf 2023635) (lf 2023635)) (lf 1008913529116033048))) (node (node (node (lf 13691617436) (lf 14362894422) (lf 13691617436) (lf 13691617436)) (node (lf 1071961176731410598) (lf 990890335318802468) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14832853147) (lf 7305631313796454940698) (lf 14832853147) (lf 14832853147)) (node (lf 141304358985967) (lf 8781695123058330501190) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1261038684137005076) (lf 9298185919634883772444) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8120705081) (lf 16577691740) (lf 8120705081) (lf 8120705081)) (node (lf 6913040483) (lf 90170691190816) (lf 6913040483) (lf 6913040483)) (lf 3326241)) (node (node (lf 105014032031887) (lf 139649654702126) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862469153) (lf 90169483231246) (lf 70922862469153) (lf 70922862469153)) (node (lf 1049465172316979368) (lf 8191147092427720228900) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440993)) (node (node (lf 11342766243) (lf 98415820800014) (lf 11342766243) (lf 11342766243)) (node (lf 6241755205) (lf 6051252713483388846100) (lf 6241755205) (lf 6241755205)) (node (lf 7852433461) (lf 122057602613296) (lf 7852433461) (lf 7852433461)) (lf 878297595452440606))) (node (node (node (lf 149536802865166) (lf 16644595832) (lf 149536802865166) (lf 149536802865166)) (node (lf 97318457409704) (lf 135801497845808) (lf 97318457409704) (lf 97318457409704)) (node (lf 105181121517887267174711324) (lf 792718201376342042) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70927023808609) (lf 1153043558988234832) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 87421711769747) (lf 116558836432926) (lf 87421711769747) (lf 87421711769747)) (node (lf 483355) (lf 1044957171353976926) (lf 483355) (lf 483355)) (node (lf 130307766132963) (lf 891800691847757856) (lf 130307766132963) (lf 130307766132963)) (lf 3178801)) (node (node (lf 4362346525) (lf 117660227125306) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 78070694838286) (lf 581699) (lf 581699)) (node (lf 13429788191944845590572) (lf 8707755005684329529380) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342701)) (node (node (lf 11342766245) (lf 1062947928283119636) (lf 11342766245) (lf 11342766245)) (node (lf 7449731087) (lf 8191093040436098662420) (lf 7449731087) (lf 7449731087)) (node (lf 2040055) (lf 990900775847247940) (lf 2040055) (lf 2040055)) (lf 1135014319756378152))) (node (node (node (lf 83418980840616371454885892) (lf 9371657643955939688476) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973625493) (lf 135804450734148) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701855) (lf 891797393983979546) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956119745) (lf 140753327095916) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 51129505521685) (lf 136350717116456) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362510365) (lf 8191020979543525720078) (lf 4362510365) (lf 4362510365)) (node (lf 131407277777123) (lf 9445624766435030515744) (lf 131407277777123) (lf 131407277777123)) (lf 3522881)) (node (node (lf 1008894837821505688) (lf 8412670170690432434248) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1035945575462789314) (lf 990869989521752078) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407411994799) (lf 8560280132286187012132) (lf 131407411994799) (lf 131407411994799)) (lf 3506553)) (node (node (lf 1342130966965370914) (lf 1062947928685772826) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14430134419) (lf 1153002877057794068) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 17180917828) (lf 2056315) (lf 2056315)) (lf 954870335466537012)))) (node (node (node (node (lf 4630683653) (lf 1144021520621748288) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 1062947929088426016) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553853078) (lf 8191345242015231868948) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719069) (lf 127556637229126) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268893331) (lf 8412670146501176623132) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 2023504) (lf 2023615) (lf 2023615)) (node (lf 53332555735073) (lf 8560289133987883630618) (lf 53332555735073) (lf 53332555735073)) (lf 3277077)) (node (node (lf 52228882915351) (lf 9150611975841031946284) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575583) (lf 720654011073822734) (lf 12953575583) (lf 12953575583)) (node (lf 66527500509225) (lf 8781650066171335786528) (lf 66527500509225) (lf 66527500509225)) (lf 3293521)) (node (node (lf 125905692598437) (lf 139653010145376) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794253) (lf 8781695092272004923406) (lf 1794253) (lf 1794253)) (node (lf 2056371) (lf 891809488611885104) (lf 2056371) (lf 2056371)) (lf 878294296783290396))) (node (node (node (lf 5301985295) (lf 15033172035) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664227982) (lf 1044933530847346724) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846119067) (lf 8707583863400931000346) (lf 16846119067) (lf 16846119067)) (node (lf 141304358756543) (lf 15570108496) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805780629) (lf 138548935098396) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 16577822828) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 8707601881097975398432) (lf 15772442787) (lf 15772442787)) (lf 3326245)) (node (node (lf 7010483411371519295630) (lf 7822284277342989189172) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744801) (lf 8707601871202370748430) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449976939) (lf 891802890871013412) (lf 7449976939) (lf 7449976939)) (lf 3391845)) (node (node (lf 15503515811) (lf 806229005626982420) (lf 15503515811) (lf 15503515811)) (node (lf 1810637) (lf 720657309608706068) (lf 1810637) (lf 1810637)) (node (lf 16712114357) (lf 140749300564016) (lf 16712114357) (lf 16712114357)) (lf 900827138461597726))) (node (node (node (lf 5570256915) (lf 1144050657881211000) (lf 5570256915) (lf 5570256915)) (node (lf 483379) (lf 999897535378866224) (lf 483379) (lf 483379)) (node (lf 123709890928797) (lf 8117360110635189665818) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889590849) (lf 1071986461069115472) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 981871590655615122) (lf 94569274638376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 137451504287898) (lf 1062977067421630568) (lf 137451504287898) (lf 137451504287898)) (node (lf 134706081079461) (lf 999887084515262496) (lf 134706081079461) (lf 134706081079461)) (lf 3522869)) (node (node (lf 6510092321) (lf 125356808634426) (lf 6510092321) (lf 6510092321)) (node (lf 55531042054213) (lf 1062927584633323534) (lf 55531042054213) (lf 55531042054213)) (node (lf 13429788191944442740780) (lf 999889283538616356) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3342703)) (node (node (lf 12416524453) (lf 806234503587856410) (lf 12416524453) (lf 12416524453)) (node (lf 16040845519) (lf 7305703368091958116372) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 1153030364848504900) (lf 2039929) (lf 2039929)) (lf 1008913530458210348))) (node (node (node (lf 99516339626131) (lf 8264898035527627112476) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098979476296319124) (lf 129754385449028) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862815) (lf 10335420442) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564758855778496) (lf 8707908158857985982556) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10805813403) (lf 7084360466799689891884) (lf 10805813403) (lf 10805813403)) (node (lf 8389042221) (lf 9445399576558056931342) (lf 8389042221) (lf 8389042221)) (node (lf 128108608413863) (lf 1044923081460154400) (lf 128108608413863) (lf 128108608413863)) (lf 3227973)) (node (node (lf 1335331) (lf 136352864600136) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1071934784022380558) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144045712696983758) (lf 8560289139485441769508) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3416479)) (node (node (lf 7315267629) (lf 792721498770374688) (lf 7315267629) (lf 7315267629)) (node (lf 51132995510293) (lf 8560181044298291658772) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114833147) (lf 1071977664975962180) (lf 17114833147) (lf 17114833147)) (lf 1116999922052169780))))) (node (node (node (node (node (lf 286727) (lf 1008913531397734458) (lf 286727) (lf 286727)) (node (lf 59926672416805) (lf 891811143248035872) (lf 59926672416805) (lf 59926672416805)) (node (lf 134154714497172) (lf 999880487445594132) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846250171) (lf 1071984262045827140) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733705035423890) (lf 9297915703657241051164) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93696104730989123072213014) (lf 135802974240838) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9371954918371161194654) (lf 1071941381092147226) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293443) (lf 8781713150650979549278) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 102266124582956) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658900736126092673052) (lf 7305604285601620901902) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 9076870068535266164902) (lf 122056528871456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975)) (node (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (node (lf 647245) (lf 129751902421006) (lf 647245) (lf 647245)) (node (lf 2023669) (lf 8781713118765142343716) (lf 2023669) (lf 2023669)) (lf 3211649))) (node (node (node (lf 1376408) (lf 1144024269602144328) (lf 1376408) (lf 1376408)) (node (lf 131403519221927) (lf 98417297096740) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376087579) (lf 8781650059574266019860) (lf 6376087579) (lf 6376087579)) (node (lf 1153060609606910172) (lf 8560280150977884684358) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429708439) (lf 8412724189696705167388) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 127555362160720) (lf 1515577) (lf 1515577)) (node (lf 123710025212065) (lf 9445777885523826507802) (lf 123710025212065) (lf 123710025212065)) (lf 3162395)) (node (node (lf 122606352326811) (lf 138550008840236) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819226783) (lf 8707583856803861233678) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915945) (lf 9445795903220870905888) (lf 136904835915945) (lf 136904835915945)) (lf 3178845)) (node (node (lf 1026919682362613922) (lf 9298276031209849946212) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1925315) (lf 693635711039127572) (lf 1925315) (lf 1925315)) (node (lf 8389599349) (lf 8781541988576371720240) (lf 8389599349) (lf 8389599349)) (lf 963877533110681628))) (node (node (node (lf 13825851535) (lf 1035953271707844708) (lf 13825851535) (lf 13825851535)) (node (lf 4362477609) (lf 1112519960850972708) (lf 4362477609) (lf 4362477609)) (node (lf 68725718605909) (lf 7305649328194964455450) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445881521099733975230) (lf 1044956066809086032) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 32437673631771) (lf 6862999530218191224862) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 1044956071842349148) (lf 12953526425) (lf 12953526425)) (node (lf 57731139018789) (lf 792721500716531744) (lf 57731139018789) (lf 57731139018789)) (lf 3506473)) (node (node (lf 1318945) (lf 9298113875234985246772) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 792711605111881742) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040960235) (lf 1071946878650187812) (lf 16040960235) (lf 16040960235)) (lf 3228009)) (node (node (lf 57727649128485) (lf 891811142442729492) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 8707583860102396117012) (lf 7449747535) (lf 7449747535)) (node (lf 16443547829) (lf 8560289146082511536176) (lf 16443547829) (lf 16443547829)) (lf 878300894658461736))) (node (node (node (lf 14161240211) (lf 6198817663272125448220) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 1112519961656279088) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344028) (lf 84667764604954) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304359002305) (lf 130856648556636) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 18143888236565) (lf 109962437656616) (lf 18143888236565) (lf 18143888236565)) (node (lf 3959857197) (lf 6051198666989325418510) (lf 3959857197) (lf 3959857197)) (node (lf 1099008067021611172) (lf 891800692518862880) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3244349)) (node (node (lf 106113677910169) (lf 138550948364346) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 8117459183229922230286) (lf 1630279) (lf 1630279)) (node (lf 1067481769849749676) (lf 120957285662756) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3506547)) (node (node (lf 8560118009301034123428) (lf 891811142845382682) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12396644407632502292552) (lf 8781442893991406600212) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 141303956283625) (lf 130849266335812) (lf 141303956283625) (lf 141303956283625)) (lf 878307492130979886)))) (node (node (node (node (lf 548899) (lf 900827140743299136) (lf 548899) (lf 548899)) (node (lf 130304007577765) (lf 87968916832288) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 1153002877057892372) (lf 52232641372183) (lf 52232641372183)) (node (lf 8658067565) (lf 990900775847329862) (lf 8658067565) (lf 8658067565))) (node (node (lf 954862087519273109) (lf 9297942725255005323292) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1515671) (lf 999907980940656710) (lf 1515671) (lf 1515671)) (node (lf 1843297) (lf 127553684439066) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 1302559) (lf 9298023798844391161900) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 8191048001141289992206) (lf 4228341807) (lf 4228341807)) (node (lf 57731273498697) (lf 8191345248612301635616) (lf 57731273498697) (lf 57731273498697)) (lf 3260747)) (node (node (lf 88255274378863047984037892) (lf 125358687682646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876623) (lf 8560280120191559106574) (lf 876623) (lf 876623)) (node (lf 2007219) (lf 96762392510512) (lf 2007219) (lf 2007219)) (lf 878304192119652376))) (node (node (node (lf 1409180) (lf 1135023667417153620) (lf 1409180) (lf 1409180)) (node (lf 131403384938639) (lf 135800692539428) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967087323) (lf 9445804903823055896596) (lf 14967087323) (lf 14967087323)) (node (lf 70927023726687) (lf 8707863110767084290118) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1261025489527685140) (lf 8486529180390187106332) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8120639541) (lf 140749501890640) (lf 8120639541) (lf 8120639541)) (node (lf 123709958095008) (lf 738678304382681120) (lf 123709958095008) (lf 123709958095008)) (lf 3293467)) (node (node (lf 122606352326799) (lf 125356003328046) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362477601) (lf 738668408778031118) (lf 4362477601) (lf 4362477601)) (node (lf 128108474212521) (lf 792723699739787300) (lf 128108474212521) (lf 128108474212521)) (lf 3293533)) (node (node (lf 6912548903) (lf 98415820701710) (lf 6912548903) (lf 6912548903)) (node (lf 5436448837) (lf 8559982885914686996500) (lf 5436448837) (lf 5436448837)) (node (lf 8389566549) (lf 1044931877553176624) (lf 8389566549) (lf 8389566549)) (lf 1135014318951071772))) (node (node (node (lf 5436088335) (lf 1135032463510175844) (lf 5436088335) (lf 5436088335)) (node (lf 106114751783081) (lf 96762392371248) (lf 106114751783081) (lf 106114751783081)) (node (lf 105181121531399715726983244) (lf 8707601877799440515098) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70927023841401) (lf 1044957166320730192) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10404369013426501156891) (lf 9297996769550045495326) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 1071977669606621276) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076773038304280612) (lf 8560081971703559094304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260715)) (node (node (lf 4362346527) (lf 138550545711156) (lf 4362346527) (lf 4362346527)) (node (lf 1153027619828400288) (lf 8560081961807954444302) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1941613) (lf 8117459195324550135844) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 10920940896786378440740) (lf 990890334245060628) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5302181903) (lf 738671708118220820) (lf 5302181903) (lf 5302181903)) (node (lf 1040503) (lf 8781713125362212110384) (lf 1040503) (lf 1040503)) (lf 963877533915988008))) (node (node (node (lf 83417800140907063963435012) (lf 86871887822876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557072917) (lf 1466436) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701915) (lf 1044919782925172762) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224751841) (lf 140752387571806) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 51129237069845) (lf 9298167911833444024360) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389091373) (lf 666610815545278478) (lf 8389091373) (lf 8389091373)) (node (lf 61029808365639) (lf 8560181050895361425440) (lf 61029808365639) (lf 61029808365639)) (lf 3350935)) (node (node (lf 123708011454621) (lf 9298185939426093072448) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023060679) (lf 8781541969884674048014) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438291503) (lf 130852890460196) (lf 69826438291503) (lf 69826438291503)) (lf 3424633)) (node (node (lf 1342130966160048162) (lf 999883785980239898) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430150867) (lf 999880487445495828) (lf 14430150867) (lf 14430150867)) (node (lf 1153058410315284664) (lf 15570108484) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1135014320159031342)))) (node (node (node (node (lf 1597603) (lf 13087801408) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 999887084515123232) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 129752305074196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224768221) (lf 1153030364848586822) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 5838659603) (lf 105563585773596) (lf 5838659603) (lf 5838659603)) (node (lf 1466519) (lf 1112518863621029958) (lf 1466519) (lf 1466519)) (node (lf 70925010329681) (lf 8560280126788628873242) (lf 70925010329681) (lf 70925010329681)) (lf 3490065)) (node (node (lf 34636831121423) (lf 123156845821996) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523341855) (lf 6051252710184853962766) (lf 8523341855) (lf 8523341855)) (node (lf 66527500738633) (lf 9445723845626832846880) (lf 66527500738633) (lf 66527500738633)) (lf 3211601)) (node (node (lf 99517413499043) (lf 9298194964217533874272) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175328519692063703106) (lf 8560289127390813863950) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 2023603) (lf 1044931877553078320) (lf 2023603) (lf 2023603)) (lf 13087473688))) (node (node (node (lf 1171471) (lf 1117010368419266646) (lf 1171471) (lf 1171471)) (node (lf 1071953480082833550) (lf 1112510065246175268) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967070931) (lf 720660608143589402) (lf 14967070931) (lf 14967070931)) (node (lf 141304358985919) (lf 9445777909713082318918) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88520954929301) (lf 126454307012636) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825541145) (lf 14899634270) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 8117306070738196004896) (lf 15504023779) (lf 15504023779)) (lf 3178789)) (node (node (lf 122606218076303) (lf 7084387492795500675124) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788228421268019740704) (lf 8117306060842591354894) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 9150634525732254580904) (lf 8560081973902582349860) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490145)) (node (node (lf 11745435815) (lf 135799216144398) (lf 11745435815) (lf 11745435815)) (node (lf 7315497029) (lf 6493974571253223391252) (lf 7315497029) (lf 7315497029)) (node (lf 16980582645) (lf 127555160834096) (lf 16980582645) (lf 16980582645)) (lf 878300893987373086))) (node (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 105564995961000) (lf 12013928496) (lf 105564995961000) (lf 105564995961000)) (node (lf 105181121531399715324264476) (lf 7305703371390492999706) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 70927023808577) (lf 1062977062656868432) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 102815008792731) (lf 9298167906335885885470) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 1112518865231642718) (lf 104466155454618) (lf 104466155454618)) (node (lf 130307497681061) (lf 87966299488288) (lf 130307497681061) (lf 130307497681061)) (lf 3211569)) (node (node (lf 6509830173) (lf 123157785346106) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 9530015758) (lf 1630403) (lf 1630403)) (node (lf 13429720636300764741676) (lf 8781541981979301953572) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3211631)) (node (node (lf 11879653543) (lf 1112518860265586708) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 8707601874500905631764) (lf 14966972615) (lf 14966972615)) (node (lf 2089207) (lf 999907975236206660) (lf 2089207) (lf 2089207)) (lf 1144021519011135528))) (node (node (node (lf 83418980840616371656237060) (lf 6420223628153316507676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 122057803939908) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364418591) (lf 108861986488346) (lf 69825364418591) (lf 69825364418591)) (node (lf 1157564759124410592) (lf 8560289170271767347292) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 6241394717) (lf 138549740404776) (lf 6241394717) (lf 6241394717)) (node (lf 8389140533) (lf 8559955861018387841038) (lf 8389140533) (lf 8389140533)) (node (lf 128108608643271) (lf 10738073632) (lf 128108608643271) (lf 128108608643271)) (lf 3547567)) (node (node (lf 1008911880453079196) (lf 116561655005256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035945575865442498) (lf 999877188910710798) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 140203773485231) (lf 8707854084876131860516) (lf 140203773485231) (lf 140203773485231)) (lf 3539321)) (node (node (lf 1417261) (lf 1112518860668239898) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 891794095449096212) (lf 14698569875) (lf 14698569875)) (node (lf 8523849851) (lf 999920069864292420) (lf 8523849851) (lf 8523849851)) (lf 963877534721294388)))) (node (node (node (node (lf 4630814725) (lf 963880284506996808) (lf 4630814725) (lf 4630814725)) (node (lf 3154436111) (lf 1112518861070893088) (lf 3154436111) (lf 3154436111)) (node (lf 9076798001593970114710) (lf 8560280123490093989908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653533) (lf 129755660517446) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671562903) (lf 116558702215196) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 120958292295760) (lf 1368215) (lf 1368215)) (node (lf 70925010313249) (lf 8707863086577828479002) (lf 70925010313249) (lf 70925010313249)) (lf 3293461)) (node (node (lf 34636696870927) (lf 9298185928430976794668) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114341567) (lf 87970459942926) (lf 17114341567) (lf 17114341567)) (node (lf 13282128667113555558440) (lf 8707908125872637149216) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342673)) (node (node (lf 125906229469349) (lf 9298276029010826690656) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925325) (lf 8781713106670514438158) (lf 1925325) (lf 1925325)) (node (lf 1859795) (lf 108863462883376) (lf 1859795) (lf 1859795)) (lf 878300893853155356))) (node (node (node (lf 9961593105864873598982) (lf 15033983072) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1450033) (lf 1112516662316040228) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675162) (lf 8781370839695903424538) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578824415) (lf 15838576720) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12416393365) (lf 139648446742556) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 15973376110) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 8781388857392947822624) (lf 1876069) (lf 1876069)) (lf 3227943)) (node (node (lf 8191075032088930599054) (lf 8412580087702768582708) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115288670369) (lf 8781388847497343172622) (lf 106115288670369) (lf 106115288670369)) (node (lf 893035) (lf 90165322743844) (lf 893035) (lf 893035)) (lf 3539301)) (node (node (lf 15503581351) (lf 693635714461679636) (lf 15503581351) (lf 15503581351)) (node (lf 1941709) (lf 87970862596116) (lf 1941709) (lf 1941709)) (node (lf 16980549861) (lf 8191345257408394657840) (lf 16980549861) (lf 16980549861)) (lf 1008913529518686238))) (node (node (node (lf 82814444134824463330082835) (lf 1144052856904466556) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417827) (lf 1112511165563125808) (lf 417827) (lf 417827)) (node (lf 139103322218653) (lf 8191147086930162090010) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926620958785) (lf 1153051255569743952) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 981886983952629915) (lf 8412499016312405999656) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362559541) (lf 1112518865902731368) (lf 4362559541) (lf 4362559541)) (node (lf 1099008067021611234) (lf 1044923081460056096) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3359031)) (node (node (lf 87046201075363972919820312) (lf 9150611983537613340730) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 97926681115943860034904130) (lf 1071934784022282254) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104127639725) (lf 1044925280483409956) (lf 139104127639725) (lf 139104127639725)) (lf 3482023)) (node (node (lf 15637749925) (lf 1112479278249050138) (lf 15637749925) (lf 15637749925)) (node (lf 14966972559) (lf 792714903646765076) (lf 14966972559) (lf 14966972559)) (node (lf 13872528070710259515496) (lf 655428) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 13087637548))) (node (node (node (lf 99516339658901) (lf 8412471988117571960860) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 135805524607044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245099679) (lf 990876586591518746) (lf 122610245099679) (lf 122610245099679)) (node (lf 1157563659344150720) (lf 9445777921807710224476) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 121506840682651) (lf 8412526040109193527340) (lf 121506840682651) (lf 121506840682651)) (node (lf 8389042205) (lf 5903651735997144842254) (lf 8389042205) (lf 8389042205)) (node (lf 131407143297191) (lf 1062937480238071840) (lf 131407143297191) (lf 131407143297191)) (lf 3260741)) (node (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 1152999578523009038) (lf 57729796874311) (lf 57729796874311)) (node (lf 1076488969238724782) (lf 8707863092075386617892) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3359103)) (node (node (lf 368677) (lf 792721503333777440) (lf 368677) (lf 368677)) (node (lf 12544308438262509879316) (lf 8707754996888236507156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 1153042459476590660) (lf 16980599003) (lf 16980599003)) (lf 1135014320561684532))))))
set_option maxRecDepth 524288 in
private def p24637 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183c1de8a871c220f4c5b18f4d19ce0cbc0228047006200cc193810302823b5410a8c7516cf0a3c04f80a305aa0d1c01388031d192a1e70b83bd078210bc252846308d20394085810317ee31d45438b1b808a011c08782171e321abc39986d11ec12a1e252842f150e0f045b183d51c2a3d4431c8f168c7f0f8c1e083c9078a18fc5b38e251ef6014c58d4f7b825e0112712ce250c2638ba58dccf10c2633aa31fcf4d077a0f141e383c907c6182c1e0805319e22c6c6798ced0c7e183c09c854d19e91ad637786b49ef33d4431c84631e2f3c5c2414f158a960eaa2a6c42f094a18e423184830bb63c522a5c54d0a9616925b6ce130c26383a5b3cb6d0c262d9a7bbcf6105aa3dd636786ad019d3dce7188e1507a23842718c3c7078a38c279dc4a91e75190632084889ee318e42c04f6f8b6e18a27b6c60105b13dae1ad85a49ed30b5418243e387c638327b3c2c7068d3d9624984529ec70b141a44f61871e3d627a7ced10e953d2e05f82a49e330e3478c4c358ab21d2c3bc86a717f70b540674b07817a00a2576c751060a129e3ad86e887c70e3c1c383c9078a07ec253810f17f62db45b485590e961d443bc875b0d4e1cb41f180531636049c5838aed01ca03c401883bd16cd2bb61c68387019a114c02d8b671dba2bb25fdc4a7021e0f1461a812f02463d3c63c874b0ef21a9c1c682d5019e03c40768e251dba2fea61ac4a703f60f141e080531e9633b461a874b0ef2011c3648f5a880318e421783bd02161294232840109051ca63bd87288803100420d44a787920f1c0fd83c507820e3c1c68387094e3d5c5b78b6d16d22dc47a886390ab22d9c3a8875b0e5a3d8458d84a9091210e458380f107c6114a7b0c38d070e12747aa4f5f8ea23d7676584529eb70e3c10b8f5985aa07c27a8c42f0c72129424444a78c9a0f141e383c907820e3c1c683871ea215643a8875b0e5a0f8c029863f1eae2dbc5b484a716ce114c07c80e501e22bb40188b07073a3b9a7abc3c1008918fe0228b1a894f129c1de8109085e122423284690c7e17043114f5581ee114a7a9c0631dd53d461e483c1008a2db27a7c38f070e3d247174f4d877a04240184f4b871e0e1c6788f49841215627a3c5db0bae12327a2c39d07323d0e2ed85d709053d0626184c71b0d140e14a85a10a053cfe3448362986b04bc09b8c348d5b1d6c3564f3d893a336279dc63909113ce62628d409e6f156479ac48b0e5d3cce19e834305493cc61cd8f2f84d2099c00c4f2d9cc212746834f2b805600a416580c28ea704a409682a489171ccc3a9448789160e8c2434f29814a106277fc5d7064a3bfa323c5d70c8d0b5e300862284f7099413e827b05ae065c03180189e4f098c03f82c104f93c8e1328f228e271c4c1cb4f258df61c5a791c32305ad17be2ea85ee88171754205477f858a009a3b0c7610efd3c863bd874c9d73175475c4f1f859e3ae23c0c7810efd3c76213812101993c6e0b7834c9e33016c06646fb8ef61bea205c53108153c5e0538f1587de106a10fc21f0dbd36966d78da506f6365a789c1b90a093c3e18d8f0e9e2313542d24f0f836e093c1194f0d8baa14b42f64ef98baa3be2785c3290afd3c2604184648e4717342d584110bca1b763b087228d1f1a3c36e4f078bae17f43214f0584c60af42e1827c8ec31e043b5475f857217343b046d98db20742362c75f0d893c0e119828d06913c06379876f8ee21dba346c68d0ee91d860e885e50db31b143af877282871b643b6413f827e0a6c0a146f58d1e1bd2351c7710d451a4634887610b091b663be86d89dff181432346df8d221b7c1434efd8de61b0e3b886c28e831e043a04efb8d461dc43794ef98b6e17b277bc5fd0b491a962fe86248d1b1a343524ef584ca175c30285a49de7098c13d427f84c609fa778c5d1035e0adc74781d10e821e043604eef8f021c8a11cc5fd0c8908de11b829904713bb60c081c08d3b1d6c34e4eeb886a0372315c26505b21644152427984c609e2313c62b0b12189a774c2650c020b7276ac26505ad139e2ea8ed489c317640de84bb0a050d3e270858b09cd0d361a7828b06993b9e03180dc8e930414018434186820cec15246898e02147c34487489dcb084c1df80329dc71d3c770c7690df93b7e14c83489dbb0ef408580308be70b242f9437386ae0dca205c2cd0be51016202858d0815166e2c4859b08053b6e10680328a0f06e42834ed9859a17c276bc2cf0be53b5616785f09da716e42f54e9f808a011c0158029014e0c9c1658e9e9da31de43644ecf876e130c2ab4ecd857a0d2a765c75b0e593b261a983b70996007c1b14ec78d121b42762c54707553b0e05e80869d83007c1a9836303223afe38086bb8e661aea365c77b0d953a9e75386ca9d7b10e41d54ebb8a82086c0f74eb98b6e17ba75bc01f038e131c0c74eb583c600aa759c2cb03cd1c0e3bc87029d6314fc2ab4eaf83b600aa756c1df00553a8e19585fd1d453aae05d82a49d531de43534ea78ef61a4a35cc7690d713a9626285568e6f1ce439b441187d21042751c5d708fa19943234ea180f2006274fc5d903720a9274ec3250c0a0b6a025c3e100953a6e163816b018515e62eb85791d3306fc2844e979352144447a4e958a1e25f2749c1b90a053a4605084189d1f12d42784e8d832600622efc5cd0bbd) (q (ReplayFast.packedGroup 6 0x1d4c78c81729eaf08941524f538c5e15ca78cc753049e010a78ac0bd004d3b5e19c822b04ad3a7629e85729c4b0d8c68bcee30aad30de3098452871b0e347bb4c35845e011a5fdc13305492db621885a496cf3dcc1e583cd1ca52c6e0f282a495c70b3c33e4aa583e22a8e76386ae8def09bc03a46e3850e1bdc3714a118cf63dbc33e46a98ef61aa24dbc9b701e203dc61b49b799f203a463f48998026022a3c3c13700891d8e1ac83aa8eb71d6c07880f915c51d6e57980ed16190e2e1328e9c870f00741c6838b070e0ff422a83610e5b1cb43ad86fe8e9b0ff457847438c261562364cb6d0d911ba614582348da312fc0d342db84ca0c8c16d410b871e0e341c3861302151a9e2ea8ed68a9b099416d42d984ca0b621f1c60f0c26345a032c3e3079e0f0c5b9806507c60f2c1e1854d1eae04bc0918c811e9a03c4722454d80ca0f8c1e583c3071e0e341c38f57021e04bc0918e5119023d340fd8e450c2630d220dc5db083512c63b8874288d3077422cc0bf004d042e7af855881a71d8c2c2406587c60f2c1e18e3b07c60f0c06983cf16f601940858137190a043c0fd8cff1c9203dc1e0838f071a0b5406786af0e661b44023821703e1042e1e183cf1eae2dea069c06507c60f3c1e180d302162dca200c10100c60232085c401078604dc08580e901ee31fa085c401026e043c197820907860e3c1c38459021615643a8875b0dd22c6a085c32f041208fc1e0838d0c16183c3098e4d18fe042c06786a70ef21b543598e25091e057c0558047004e085c0e1824888b30f341e18e4088030f3c1e18f5716e50b5e16a8c8882170b5463f40d3841201941f183cf07860e3c1c6838719f22c7430985590e961de435380d3021e04dc61b80f117f5034e1f183c3079e3d5c58e406788b20342032c10b080212c41f183c31c7e0f8c1e783c316e60f8c085840101a6123c1e182d700ca04dc78a406581e603a40728209065e10bc1f183c307820e3c1c38f4708d2183c2ac874d0ef61e1c330862d091a3b747c18eeb00ce019420d4469981e3d4c64442d787c6042c200823f069a034c19788970786117c721860f12e1034e1e783c307820e3c1c6838719fe340c58e82090c1e15643a587790d4e1b2416b8045021e04dc61b80d308b3002c0f942d7885e0b4416a8c37026e0b5a200c3e302160f0c1e584a51c75042e1f183cf07960f0c11f838f070e10041a683bd02162ddc5bd8b1d16fe10bc104832f0c1e15643a8875b0dd2116407280e901e611a42328b0915de170403186230c02038222cc3cb07860f3c5bb842f079a2df44da89b7077a0f0418282d105aa284458442d78206037a085c3bd047e0d341e583c307820e3c1c3854d1caa394467d860f066208242ac874b0ea21de43ad86a70dd20114087810b01ca03a40798f7f1902301c21a806308ca03842e082d682170f2c1e683c31ca60f041c68305060e09ac551843519023c640668c0700ae042c046845911312a8e1688aa515460ef416a8c811423040c44c87a301c211941d580670b82152a2a6c23f069a0f0c2a68cff065e07ec1e183cd1cba10bc1de83c1071a28440878137190a03a45b3860b05aa0c140678ea90dc92d9e07483c3077a0f04234810b18163c6435787330da23d6c0234a11891201242bb88170755153621783c307820e3c1c382090a9a28442ac87510eb61ba4022813716ce3c5676e8f8296cf0cbc1e18b1b860a0b5463e4a11877a0f0c1e0860b0c1e11a4072810b0206303c58d8c888a9b08241e183c1071e0e1c681860f0ab21d2c3bc86a7008a043c09b8c371dba3de2200c3e3079a0f3c1e583c3078228445558e5116f6397467f8f51065e043c09b8139190a03a41de84010a9a302c3058f190d4e1de437281fb1ed128461f183cd079e0f2c1e183c1071e0e1c1048b670ab21d2c3a887790eb61a9c37483bd142226dc4da8b7716fa2c7421786391ea20cbc241810f014e100457780f31e320c1458482d102060384234801500ce187478a4a11870e0e3c10485590e961de435383cb078628445518cfb1f0a185c7be80e501d203cc6408c07086a018c0708eeb06460b627bec3bd07823df27c2c3c3079633ec1de83c11efe3df676e8c07008a043c0188f1902063202508c387071e08242ac87510eb61ba43a6877b0dae1d2c3bc86a7079a0f0c1e0842f14220cbc7be86391ea2120c09d81370272176c2008f83060a0b544f48047042e08bc12482a50386009c16782c70cf93e0e07480f317513df61e08edd181a0114079810f026e3c646434a11879a0f0c1e08a111a023d440878137027230dc2008f79977a03b478c4b6787c60f341e783cb07860f0430583bd1ef20ef430583e307960f0c11f83c11efa33ec1978045008e00c40198327020608540a08ed516ce32027c0c4bf0aad3dfe07280e908d210d46404f7d877a08241e683c3078210bc2a6846901ca042c0818c0d1636321a7bcc9b716ee2df42178f789c4b18e47124f7b813e3caa7b0c7290e2d3c5e3a6877b0e2d389633d867705920d1c09d823109120ea42c0454d9ea204e42a646fd871e0e2c1c38ecf09861d2c3a787790ed21b2437e81ef000a0d8a2e5c5cb0b49339e0db82348d371da434d47358ede1cd25fbc6a716db1de437c4a87818618fe146823487c70f8c305823f078218fc7098b6d0412) (ReplayFast.packedGroup 6 0x4146118812d0091413e10d81f0a09b108c1d88698a0970e0c3b34109877a042423250498cfa19ec2db8e98a08f16b42f2504582de0d2a821c5c31e4d0b6e06b82da8c8f17f43234f6588463d92820c42f07ba0eaa80ac355202940fe24883e6806b083401a503d89360f9a222c4450aa540ee342874b0ab11b6e36286da86470c8c7735039894a3e4a81bc1011dcd3e4e1ee8f92a06b0e5c765844ea06703ec0938ee6a0631754299502f842e01220bbc12702ed40b61a28258a0571a1438a468b80b61094345475584020ecc29f84c50aae40a435ec6bd0ea940565b3853d2029017e02f8286a05305fc0c74fa580b63e92813c439028940962a38580a023171c808502383ba07547468061054940867d380d08a9b18042a6501f840e407a75bc01f1d6d407e29e8f7f1fe1400629f87130d621b4c8004ebf9d7e063a7f3c1fd1fcd40767ab901b82720112800d0010199406629f81fd1efe155a1b2c01f09960d9280bc53f0d093fae7fd80031fd5405638386bea0270404018501183423bca807c53f0d41403631c857ca01701141938046a0130f7c09d8044a00f14fc0fe81eea00b14fc0f75003821a00c27fdc3b51ff60d8274fc3db1d3d400600581ee9fff0ef408180309ffb0ed41fe8fab1ff71cb47cf4ff9855e178275bcfb71d7e3ada712c4c31c493fde36483629fa7016c7e94323864603827d5c01d1f551e1e1ef87869feb08440194ff39d960e5a7bdcf7b0051004635680109fe3132c7e64fef9eae1d9422c4fed88b20a9258dc1d916353fae2128fd3092a3fa67548f7c9fcf14fc7674fe5884e3f8e1e886849d3f0dc474f83729eaf01147ab80469fc30e147574fdf858209f27eec22f04620a927edc13902760a927abc3271ead3f661fa841a9f3f12547cf4fd780c603827eac3ab01c2181c16c4199833200627e9c1131fa3109c0664bfb8a8207ba5b3c3cd16cd1c3609a8bfa87ff10a421583ff0e1a1612302c3250c0a0b627e7c6df0d8207427e6c53d0aad1d9e1ec87669f973b1c3434213877e084c01a4fc9877e084401a4fc78d361aaa7dec5bd1f793f1604385c901113f0e0978fc187be01127dfc3e10b2e3da63a98044845b0f841164073810e02242e48ef280af004c02b81a304d601ca2a4c54102fe3da2219c4330b4a15241d54f9d879a3e727dec2c30bdd1d8e00981a48c430eec2b186198c42186421987630b490c8619087208d3f3b1c34f4fab876a3eaa7ddc3e100893ee61ed80469f6f0df47d64fb5800e0db27d9c161025a04a47d8c765004d3ebe30d85a48c3f0eec30f85629f5b131c1b14fab87fa0d82325c67f0cfa17f43254f1189b23c427d4c69d00e93e9e35683969f4b109c38986b101993e8e1138fa19d56009a7cfc42308a13aae0608eaa9f3b131c1be836309d61be4381836c9f3717043124f99841a00ba7cbc1df004d3e56265817f0ab63d3c0f74f79803a3de239cc7390c720ea27c9c63909053e4602d80ef01993e3e1528f8d814600627c5c17f03dd3e2637c84250d093af61ee8ebc8ef31b2c29f82190ef21a82345c53f02fe1a2c3894f8785823bca7c2c0ab00e13e0e1cc80309eff1a143a54f779eee07ba7bec72708a13de62ab8ee31e7d3dde369871287530ea42be4f7381f63b9a7b7c37900553db60f182569ed3088c0f74f5f830200627a8c425019d1dc607d87709ddb13fc7764f3f87fa0d9279dc6390cf53a56754842501a200343424e8f884a38c602d80d096cf13ac1b6477d83b609623bdc1db004d08b611680468ef3003c0f7477180c6022227dc4fb03811da629f821903e11d9e27c83728ecb075c0f082a48e8f0f6c022473d86a63cfa39cc3dd1e7519061ee86408e67174474744f38ba213ca278c5d109e10d861a9836086cb0d4c1b2435f86a60d7a1b1c35306c510462e984108bc717342f145e18b9a17822f2c5cd0bc918ce2e786328c63173c318436986aa0da21b6c35506d91c962868e9484e7096c139436b86aa0daa390c2651ed91c465b3870f878638c2377c3dd1ea11b863b886e08d171bbc34546ed8dde1bb2369c6ef0da51af637786bc8d631bbc35846a18ef61a82216c73908591c3639c87208d2f1ce434b40d38efa034a02fc77d00bd1c2e3be873c8dd71ccc37541b38ed206ca04dc76901351a0e3b486828e131da43a347078ed21c1a342c7790d091a063bc86808b0b1d9c2c246e18eca1612216c72508590e5e38783968d7f1c341cb46a18e160e5a34cc711072d1a163848396850f1b8414341b38d7e06ca04dc6a10135017e34c805e80231a14008468b8d160042343c68700211a0e34180108d031a040084e25876e3892794c0fd00620e7406e4f1f8baa3c7a789c5d91e253c361fa8f288473175c11c4ed9859a3c32769c5d51da517ce2ea85f29d33175476c45078bb2141a1bbc35706ed190e2eb864285bb099416e464b8bae192a322c5d70c890fe61ac83f88be317542f845ed8baa17b22f5c5d50bd519262eb864880d309a4034427d84c609f2282c5d90a093a4e2ec8e988a13176428445018bb21402748c5d91d250dd61ab837486e30d5c1b8418584ce061261ac5db1d21105e2ed8416883f176c20f44198bb6106220ec5db0839165e1f08c348a07165c281427584ea021a5b6c3d9075510ce2198b6c9eb703040f080269e3302f401381e103ae))) (q (ReplayFast.packedGroup 6 0xfbc201513d845204b40214bf79f562fdc7c84c35878e0f1473d42839f7208a4112828307b644441c1837306e200b42ec8c350b463aaa56dc49109362b6a713c38106f6389a89dcab307fa273289cc3c7078633ca694cd29092e347289bcd150922347289ac17f1d7d44ce5df8fab1a09444e8888fb9045208943a383db06ae44340138f2f017e3fbc88985d906ed44460f081e31f7208a4112874707b60d5c1168f2f22260ddc2ec84e1222144c61c0837b19dd44be1c2802a97f705fc5fd4433877610ca896c3c707cd3f9672c8c830a823f92895c3c52253109c3424fe3884615047f15127884a108c640501d87be4072892c4270226033a891c26904ca0382890c3c71831447e051809f010d44760ee8026a2370f7c0978048a2330c6439051178b8e3bca88ac5890b32138a889c5db014e0a92818c5d920613d4e1e88f52a2233e343b2510f8b7e138a886c0b9004d442e04f8f56a213027c0614ebf803e3afa21dc0fb08753a560788e948ef307f43bc4f7987723de27cac3b71f2942be0fd90aea0ef0ecc83b504d878a41327cec01f1f391ce61ee8738a1231094848400d801e0032822c2bd20893ede00f8fb69fe30edc7f8476983fa1da279fc01d1e7d438618e90e088d70f3c23550c38626430a1b2c3b706c9411e1579046a0a30f848284e8f81de3a3a68bc3b71a2e0d8a78fc66f1e3d3c362ed8f0c9db316e476c51078a8207ca882c09f0289440e18d823a888f111c2a94f0b8b8e137a3b8c0bd0ee13a46785857c896f12dc2918e908d3f1a7c0374ff1840e3fc2880c3af078e3edc7fecf2507cd07d607a8ffc8193016c38086f90dfe3b1c342869d03ea032403850ff817a1dea87ec327046943ee16785eea1f313ac39e50f7817a009c0ee8fbea1eb07dc1de8032a1e700c47c1839921e342cc02250ef86f63b22876c6b90d9943ae03d8018a1d3108c2294f6b86b23daa7e9c0e71fa5439e1aa842307961a12819c43920653afe75f8362a1cb108c7f14e2586a63892871c37f16cd43860b38b3aa0430b542a090209ebf018c06d457b86ae3d7a2bbc5770af60eaa86fc473016917262e480831fbd43762d4851921b70ae42f050d98ada18c285fc313217d15ae2dd856aa1af0af486ac5c31de5434e33882c91d71434603f80c2a0df16b483750cf83b60692866c45f0c4d432e1948648a19317dc31950c78b6e1a92345c01b0d1503467688ea903e207b41ca800b01a13bee77d80aea0e341c401350c5853e08f2861c5fb0c65430608c8c8ca17f17ec23a86328be316f42f850bd858609f22f8c2c30be142ee16185bd1de53e56100854104463e52683cd07163e044c5c14d078242044468350b982fe3b0285bc5c304f91afe77086be921f0d5c1ac890e8247048c07e8031216b0e6402250b3864e00a401590751ef602fc0db82a4a16300ac83a8b1aa15f109416a90911546413a856c29f046942ae16582a48d4f102c35380268cc30cc43088660a153048c7dd50a782fe3aea2a5c5a50a960d6c820502f884a0b54848800b205d0c161988304a09f150482750a5858209e2851c05319c142860c280188d430ec4350509f9f0605840214e9585aa150474a414d81960534181502b9ec2114a7b9d02b07cd3bae2de8f268877018c7b9843b1dd63f142018088a13b13841b9509b8ae21d76369875ca13302ac2478178a12f0e64019439183c2075c3a98042860b1844182400d872200341c9909105aa425635790939d8e07ca848c2d501e20342847c2bf04f142360ea81810345137603080b90115135e26e84d70b49422e1e383c51c01422612e83110dc513ce25a84f2872f14fc10182d5072e1a643568ec701a2002c8304c3781ee125421183b9186d40be7548ed1019e07b4087902e88330c6c11a4411814e1062141c12f0e8d02d604c8410815f02d414180aea0df0abc2f14e1f8db609ca5b6c5190ebd2cf61ab8b6c96770b1c1a5490f8142106a0a1c14304e524261e7906e920b16ac2f1490392062cbc59d84c31679240e48184c709962e6a481cb5d098a2d6a47ece1f1be20dec71f48fb91f6243c48182df121123ee47d890505d623f247dc2e505ee23ea2aec09d003115562aa83890ab9421e00e90828e371ab438d508584de2baa841c3b709860e041b15081814a006283fce3d170a01446db507d80420f3c01f48e7803a418a28dc51b11cd3fe62d68ff8a0f717642eb857ca0f30dfc1be8dde8def016c37b46d78df61b5a4bec4c3098a289a47ac9a512ba0bac4a5451d87020dfc6e9451b8a3a23d428d89a28a3b147428b88f091cf239c4bc851912f941de29e83c70d091a8621183c50d4111ae010836c88cf119c1ce846aa0eb027c01442db8c020b6a759c029005606dc75950739d96115a838c13102561d9207fc0ff1dd541be010836aa0db3a3c03a82eb08a941ae30984549f2310947c8403d8e5a115201dc03d00760e32376c6ed0e6141a63588730a0cf0d843968450a0cb0f9c7d8d00f0e2d0cfe05e8339067e01cc0308fb0a0c70ebc1b050618a7e07ca82fc0290056027c3b2505d884e40027c1cf83008d3bf61588efca0b7114c80b87269feb0efc7fa4e9987c2011a321c6490c860a2c2c485ee8ad714c474c45658aca0e7c2b550598872037a82bc0191e5e06ec1524efd83a23bf419b5055862a18c2829c50d0e65) (q (ReplayFast.packedGroup 6 0x1ba2264d173231e077c0c3850b01560ebc7c18047008603941cc83a1021e00cc0fb853f231a01ac76e807f1d42456c25791590302060c38b871f0a123c8435a855702be13244768949132a0ac40d78e1f03a14636061828b231a05028c7c3e11f76165c805809f028211a48c6cfff1b6a2f840fa8db2a2eb014c8c2809d07be1e1c804901b008a011c0879175231a463c76e8217046a14fc0dd919103ee00bc019839b1d4146461d783532322007c2658d16a32334b46218d33078610940759000a31f45948c7468989961a228c6c59722ca463c05f918d0549463e62d8db317ee2f828bac3df008e085c80d9009075e077c8ba8a8722f608d414a908d204607dc25f853f1f02345c3a59181800a3b44802517587be011c2cb8217008a043c804878718b6295c87a853f17c22fdc073805b1b660ef401981f720eb0b54552caa50195408e1ef8047008a406c8048a872302453a543c3df008e406c8048a869a6f0f7c0238045203640248a7917b22e90b2e0fb817d200902761c29023013a0d3c69b8978813b00ac165907507320e8401880331d1a01e404e80c2a0eb00ac0ea900b008a41d40a084691ef5408e01582cb07be406c02380c31d663b74811518580a600a48c28384a31b3cc48ae51858052009c2978f97230a461c8b983af1a623b242658ee110ca1c640ad83e6a317402c8c4c39922b9461e1ef900920362c6a8c2cf2f144a132c4255183846a010a8c0d17b0376069a8bfc01f0996081c68b517d9f56359a8bdc0bf00fe01ec8bcc0310736415a8bbc26322eb099c0d35149875e0d4c8a48ec9003e132c7708d170e3214f48aa8dc8a29334d469d8c4322aa14f48a4517387860f146d14d378996130c69b5171808e45b40db828f03cd45661f39155093a36fa811d1590b1e16742d08f2f14c2296426f86290986184c4274e2d87820f0c1e28047204638b28b7c19b211d45b68058141008945a68b48d0a9f531bfc137805b1f5111a6234916b82023cc4018516980a636e28b3cfab1cc945961de915d842a00ca8acc3df2012406c02c440f803e3eb20cac385228502b60ca819b0032026e1cd803280b307740ea82a48047016401180ad081e026a8a6c2171f153e060c0908d034e07dc7c050f5a29e11a48ac5087813e0a925b3c70316cd018605c80610151408e10b8f588af704ec1ab83db0af6011c7978e9f0706408c6dc83db008e0d5c7978e9f0706421c811d023042e34c4841cec90e023b1c7c5c53f04023e2a811c053042e0ebc8118f5989863d62811c2171c2632ea7acc53f03fa45740028d168dfb3b24265914c8d1314f468b457b82763d646dc8f5907b6011c10b83571e5e450c1c1804520160ebc1a990831dba408c344914f03aa15ec0138079005e07dc87a8ccf1862332c37e9163884a45860788396a1eb0ebc1a98db71b66316c37e8863884a43f2344c3db008a3d6484190231dba402c2578141051e02e41a3868922b6218c0ac896aa0470d5c7979022a1070f6c022810f06ae3cbc8a1838321061e1c87a515f81a21d2a87acdb717c2316c29f84c3003a2fdc68b90f51b65420e66483af1b6e36d45f09155003a1c5c37d90829eb33d648435159a21a0502843c0531a153d661ed8047042e0d5c79791430706011480583af22b23d648a781d5030215ec013807b034e12fc0299087229b4534380508786c600148ae8d089eb30f6c3c38047042e0d5c79791430706014c843870109163b1c7f38c3b0a7e07f47ac515d9fce3d3c803515987b601141ab8f2f22860e0c8ac80530d12408e031857b08d11a2676e83db201601141ab8f2f22860e0c1d783530282029c051910d06ee00640e19023032a13a401784dd01ca0fec8ae84c30d120d7a8aecd111a3230ec21183c5072d456e24c8f2ca2b3014c843870109163f9c68450879a12421c5df51578a7e080c7675155878a12641f3514f8272453a234c4690e19454e1c1915186ae3cbc74f40138026068a8a7c46905490dd61ed9140827704ec54e85db0bb20de41ba837b1412014c526514d89163ac28a5c2090e85451e1ae84549d6307f475850f3950a0df4553413b82762a6c1bd903b1496014c503503b86ae3cba7f9c6bd0ab53cae29e903a95db08243078aed0ab130de35b81908ecf002c03a46d580ca43f2118cff3186d063e031839b073a006481b81810e1904ee3b386d506f200ac87991430052070c0ef839907420f8401981f71c7e39046d48d59031e05f400c8ea1013a3caa025c2310276012a709c2070a7e384a80fc353203d3fc68738727186d3df68738423092a03d41fe8f7c9c27451c709476786f61d9c6cf805319d1063e00f84cb1fe21af40c75149a2521c527f2c21b03fa3f928a3cf4f1f1545160fd80e905aa413c5519124a263122c2ad4fa7884e3e9c7e94f37986e184c79b50fd81d20e5a7cfc0f507fa3e7a3b3c7670da93f965fd8f4f1fe1384e26582070aad1d9e1ed837906e613f43b38e118e8e43f47dc46d586f245141e0839907b60f7c1f09131005643cc0e186d498eb050406a80188dab0d4c36a837d1b3a384c70883b709864064213842318ea040c70746d5806607dc1a98da519fa395c7278e590a7e086c1db8fe50daa0cbc1244fe59cb243947f281031c8d44c61c0913100a636928a2c379228701148598046a28317642ed8376a27f) (ReplayFast.packedGroup 6 0x415c0df8f0d06ed225e4328f81004e0d5c1ed837503aa3cbc7b4486581824472374cf170aa91b5e21283968dab0c6c1a441dd9e2a02f40ea81dd1f021d4c3a34649876e0d8c771855a8c7f3f8c37c4607863e19222c2c6ed060d155e29e85568af7124421190648aeb0404017442d885a16122abc4cb1a6d152e30b861d0a951326078902e88d312746d944599f560ff407a90730dfd111e30382dc878313fc1bb429f81d207be16a9124832b0ff4682418f8c26341209dc53f1e9104e61988aec826f14f42ac4135888e0d7a051c1011fad01060208a9d008204ec1d780a314ca04d4533853d05420a7411a8a01053a0a8c023804307320f7c0198a5f028207dc79b8fff14b504d61d7835314ca080c29f8e99042e3eec1f08375149a0f0c5008135026e3ffc52f8f3714b504d61018a010bae0a7415185db13c6050407482d521fa034421087150906123c1f340a380a6284a04ec6290cf1010604e8da9013a04ec2bd80a3008202b429e917f1ab102b61db86fd1ac5010609c80a3076e0d4c09a8cf7187e3e5c0ef855701863b7410b802b070602b4388818f07320e841d18041006200cc81b80e51d4207dc0be84590a7a07bc768874b0ab2184c722914518fd02b661f8f970aae030c76e8787201208d40dd8347015a0cbc40b8ea0826b33dc02381391f2e010c1ef8f8307420a7c79783c101ca028c1db8353065e065418e813508b2086c4954459990e394c124c427072d065604f82a5028202fc7ff84688273028c0ca81391d62085c2ba41959a0233f410d8f58827304e40518459042e132431f839907420e8c1ed8041006200cc897903719ce3a340ce8195063601e4124463f987e402c31f818e899344cc7ac8e4f032a07d47ff90ac88b33e0c02380430742116414fc29f0532060463a4459808e0e641d08f2f0066010c22c81dd033a1c3450d8195098623b222ccfb9225d065672c8e4f228a320a09cc3df008e085c09c81948493130c432815912d904e61ef8047203640243c380a3046a0a340db81bb004e030c76e912f06ae3a84056c347065e26dc44b40a3827202b4051824919ed028e1f0900b0b2e3eec76e84c922ba0e6c79880a30dd22c6c22c40a3851e028c68e90a08993132405c8f96849302b409c8e99042e3eec1f0824922ca11a671d8c0303ea38e2124c1df1f2e027c06182c122da3ffc23487010492300a234c1fd0a7e0edc76381ef02fa45240d342499f5638e2056ce99042e02b40cacf5919f902b674c821702723eec1f08195015a09240808215005d09268b69171221902b676e8e99042e408c1f0900b0b2e3eec1db8469099243d405181c3015a137488f83fb01ca082419786d509860d7c36b82488dab393c7238feb19050656899810f076e0d4c0fe8f591c9e07d472383bd1ffe00c464180e5071a417209cccf71d320f8480585971f760edc1a98195226e1b5409c86fd145904e67dd813907c2402c2cb82a5230e116236ad04b1dba1e1c1f0900b0b2e3eec8a789e9153e109436a5137842e408c8a78575876e384c7ac8d5e832b3a6410b8195209615d2899cf59181115d67ac8e3c832b06543c38fbb021e15d48b28c0318fa2fdc71c45759f7604e43c3810f1d32085c1f083b703be3e5c0618c0318fa0b3c160801d03fa039c5fb8e39077a10bc2ba84bf05aa0d8c06886f8832b3a6410b83e120460652856cf591c8d408e7ac8aa684eb02fc13a46d189860edc00e83630e02122c7f3457b9c7e027609d857b22d202743688cc8a00f109483b4d378416345a368c09d0da234dc65a8d0d1d7714f48bf4eb1a312011a69bc6d1013a0ebc74c82171c2632d268ec59f0b16100c543cef309b91ba60a0916b05491b4604e83af06a63e0436891390dd22a1c2ab8217187e030c76e818f07320e8401880331d4207dc0be853f1a39063e805916d046a040414a818f006130fe14d90ac950f085c1ef900920362a1c673917b046a423414a81f72292408a374d139075e0d4c7c18047008603941cc83a107be027c01981f70dd2030c76e81011d4205f429f8c3f1a3b401c7bb8ec70d961c743ab83e7226e3cb42378572987f086c68e8c3f1a2a108c1cb46e9813e0a2c05f81411ffe0354899801902fa3aec68646d19f020ebc1f08e991f76085c04f86e903be1b44264916d01863ffc16081fd1d6212fc8ac81a68da31ba40ef8fbb1f02027c74c82170b2e0ebc36880c31a6e12fc0fe8eb08da3077c74c83e11f0202fc16082cf042e1b4401981a3077a45660be9133200d1b4610b83af03ee1b441de842f0aea452625f8eb0a2871c0424585549d6314fc7588d170e96001476890068aeb069c00b83ab0aea14ca368c53f2266401c002817d0da2345a899c6cd1dc244ca374ce99042e0f841c286e922853e060148e1f9f2e0e1250dc31d068d265626584c3197525267fe8ec8925f109c81048ed925e090c4b646e99eb2286a264c3e11f76165c234916c859710947bb409da30a014c1d78353013a45d48b982cb2316132437491590e2e1c5437d8ec91a6a34cc69d842320ed1ba61de8fff006607dc8a444c99d323eec04f8141231a040403180bf22f10b2e8c782cb05360a7c04f9182859745cc8c781df075e132410b855701863b748ac87171e421b2c374900b07320e84018803305963a82374d17b046a14fc7c04557851a)))) (q (q (ReplayFast.packedGroup 6 0x1da227c423089d371e26584c31ad534e608780ca98eb1c04763854898273b246ac4bff8996450c7644ad583c63c52564cac506f63872562ce3d06fa3832561c5d50bae19f255acf2f1d552a861138eec950f0b547a844458a7a44b4222907694cb38e41fe8c0294bb2dcc1bd8b6493d70e6424247218e42181433d49d1870600aa4e5c53f0c9123b68a68257038640a2432c4cb0ab50fbe3a3812910c9018603084170b1a0fbc543486590ca3f0c1ab83751e5e23b244bc49521d11bf616a80d08d7f21947df43ff9ce2131c6b641dd8a7a3b3a0c1c42507fd04ee1fe842320d502b60568e58825f0d6c0c18018825b132c2618d5e815b0df470a4065857a0a92020c4c71d7d001e032837922a2001c6d4800700ca01040918c7d025e38fc7e180ad1c7e0edc1bc802b1e9a0d4c0ef812d06fa38f2097c0410b2e0f840328379000e3eec01480c102c200c47988a9d1ed104b60978e0e819b0f6c1b98fb9037e3842032c007008201940668123190a31644f589e9190e0edc29e917f18923d3463f8a6503ba2ea2066c065000e01040918c8518b20edc06686fd1891033609186bf1e9a31fc2118fc3190102b644b84271c7501960038da9019a001c02080ad0e8e31d41db8f4d06a60194096812f884a03c4564412d876e0d4c725853d04120b5410d904f1d8e3b4436586990e961d5c2108427027615cc722860f0c5a0f7c4e88e4c819b3eec056cc7500823d34003810f025e03340968a5d182610945fb8ac5020a00bc0fb80ac912f0edc6ac8e3b15863902096c0071b52043c00380411e9a31d4066812d112e2fdc2cb83e10252011c10b8215005e00cc0828f3113962ffc8994897876e1bf46ad40cd8082001c44b8007008204a4097810f18ea0edc7a68353019a10945fb80f10c262ad43a48ad506ea3844798828d11d9225e2cb83e1021e3d3444b8865017a05840188f311ed22a845fb89ca98eb001c71f4c139ab6392c75d8daa95ab2b246d88d9d079a0e5a564c065072d1afe7a68c7f13d227ac1db853f0c261afc87b8ba88d7f0d4c7d580f9070e1afa52ec3b706a636b46978db107a22972056c425076e0d4c056853d22fe35741e890e504363cac37c90011eee11340028360958b0edc6038bcf181a2b0e1e8901e956b2f7c6038c0d04120f4479540cd876e0d4c6d58e451c96109c29e83d10d321c4c76386b1019a3014082802f03ee2a4616a904e819b016c07680cc9517002c7bb4a658a7a3eac771914a800f0104003837b1f8629941bc81231e9a2a2c5839151075e0d4c70d8e191c4231dc5fc8491200e1c9c1b54a8b86f223f455d8e9e94cf0dac8348f9094cb0dec1bc8fbb005203040b080311e623efc74f8a8a94bf3cd42aa4a5d884e14f453349d1895212223aac4910af73eac396836a88a33b24265820b1d610e3e082817a86d710941fe80ef08a1001e020838f0eaa3f0c7a68123000e36cc6da83af06a6293438a8c5b200e36ea003c123000e3f0c2bd8e6d191a0f1c10d842513a1001e0918f4d14ba0d4c1d78ab51f8630d47338ab3191614f421381fd1fca086c895900f1eee359c38a87050eae001c44b886507ce3a7405d88ed08e20dac70c4a5d9e9a3f0c7304755871e3d347e18e651cd612441e283af07ce0ebc1a987151fc639ca1c7c3af071e1d545324a5b842e420a3aad0510b2e3eec09487551e9a15ec52d8a591d562ffc7c080268eab3f0c52f8a5d1d562ffc44b80271b8e34d40e1875494cb165c8288a6514c63eec7558129112e009c5ff8d390386372c0bf89f5898e07fc75f438f871e27d2547cf1707cd27460fe853f075e0d4c80786851eee1c5c3a586f9000a0f9c7a4813a871f165c8288f4d1f7604a41c7857b13a22ad45598bfe8af70f141d783530af527c67d88a4c93a33a6410b8f4d13a23d6456349d19e9a3a6410b8ac90b2e41447558897075e384a1c7cfbb02523a6410b8fc30b2e41444e883c3071e412c5488a8f17fd0e3e1c7917f1f8638b456a837511da21947ac8d7c93a341442cb8fc31e9a3a6410b8fbb02522b0c08790a9075e0d4c4e88ab917fe3cc44f881fd00621094072900093a341442cb8fc31e9a3a6410b8fbb02522b0c08790a9075e0d4c56a8e4f17ee10944e8838506ea23b47558027058a4194247817b020a304a4e8cfc30b2e4144583802913a23aaa561cac51586391c5ffceab15af2c6c01349f59e9a3eec854810f025227d47f583af15ae12441e2905107ce1c5c37d9167204631d48258a9717fe2c6c78a4c75875e2b5c1e28feb09220f9c38b86fb22ce408c7e1859720a240bc1ba88ed1d56219401381c31ada31d4738502f97fe0e1458350238b2e41441b38abd182e0a9478a8b0703ca0e1256bcfc30b2e414456b8eab054a225c0138d7f038607945768e849fd7165c8288acd1d560a9444b80271aee070c0f28c751cf93f5e6e08da109d637123a2c7450a3d3e060e18a5b14b2370402c87551a653d2622490629d63184c8a14e8d80024052047c19b011d2b267ac8ac89c273d647098d749c9f3d6464e4ad59eb22b523aac01f0ea9391e7ac8e769a6f086c2a0817f1eed3476275885093eb27d45658f3117ee1d244ea4c75875e2bb626381f92269299e35f8ec8949b0f1481f42398cce08e2500cffd1f55278e2e4827d0b86119a476c35707b63ee43a3812d0ea6) (q (ReplayFast.packedGroup 6 0x1c261d78cf11a3d147e7fa8abb157a0a0e03881e3004e02fc886901d1eae0e641d0803100f204042228283008511161149056850701c40f1910d207e050203bc51f22aa1c2438c4071930208b403880c900ee35ba064c3791d5e00ac88881e30192357c1be8d4a81930dec1c08d5280ef01dc0648f991db61dec0b090b4819301dc0918f4d1f8601c47fa8353045a03241db8283179e44845ea8ba317a6109c8b042839fea01c403b8fc31e9a048c064828308890e460eb81e1052e0a8c1c88f690496425a222c3b706a611146098d5b0c7e3572222c3b706a60f1c8be89850e021be47708d7d1ae6122c38c84c308890a0e7fa807100ee3f0c7a68123019244f411681e30506009c388909f044a23a44c2c53d076e0d4c8be86f92252312a474ca3914763aaa064cd6117ae35fc627809d1aed01de03880771302356203bc07100ee03244c088e917a1260676d8399008a08347cc877b013e076c74d825891d323a41ef8787008a043c4c0473d808e070c0f0824b006635ac7988dc71eae1cf42758a2a930300746b58e5903ee00cc1de8bf691d314f41e38a5a89c3265465890f9197503267fa8c1700ee01c47fa822d13ae3e6476d877b03b60e641cd83bd008a402c06487870219032604f80e5003a0ebc064814101aa006427083af06a610148b38dcb221212bc8ad86f9059e26044c288e90a2a3f7a4ebcff51ad901de03889d700ee2f4255ac2031d3901de03b853d13ae0f1c0388a5b07be1e1c0228047021e085c65a8c4b00b6039c101907494b70ebc1a98d69196a07d47d38d671ffe312a03bc9d700e23fd403b8bd693af078c0138f991db60e64022809f1d361d5203bc1e3004e01c47fa807707be406c06182c71ada1d56106825880ef01c47fa8e6b1ada342c0fa8edb077a3992038cff5045a007c03b8fc31e9a048c68d80710eaa132c76487010d763b1c8418201042e23b47c1816300851d5672e8c2d1d023a1c654809d875e1d52038c55700ee048c7a68fc31fea0d4c0388c0b1ca2392464280ed07a20ed4211805b204101c64eb8077227a0ebc0388225013a0d5c1ba9111156902761128f4d1f86007c7fa912f03c2093c125803307323cc47b485d515be2a5c566809d15b64402038c07702463d3489e801f1fea3e0c0238fb9008603940b183a1225e04a479781e103ae0e444ea8acd00e227da4ebc0771e9a44f47fa81e3004e030405d909f042e089483289d593ae27541524077845a01dc52d8379005644440f180ad815a0dec1c08e3494b739e483b8a5b1cf201dc00f822d073200cc0fb853f1d0a38946144e8589960edc8134a5b9cf2296c8274e7980ee39ce7fa822d1ce501de03b8d1b86f200ac0f19111158901de2ab807691d70f7c80d46c99d0a417473c40c99a36344c24883fd0846419a03bcff50d9201dc7f290a11ef60e14888802722120b0410b81871fea08b406481ff1fd5032601380ab030e3fd41a78353045a0f1c60b80c90f0e3ffc20291671b961c0437c8ee11d8e3f7c38c84c707ce2514475915b031240ba064cc1702fe15041e3801f06a642a40fb8033077a459c6e580c9192142a680f8e70a14301143a38399070a00cc125802aa1333f941148f7b02820e1404f9111004d3f967dc8043070a3dea03bc1e300ee296c7f240779fea01dc364c3af1c7d01de7fa8077042e38fc0f1802701563fd43648787182e007c6488d0b01ce016c0ff826f0d3e2fea364cff5182e3fd436483bd20cb41948b346c9878e00c401981f72132040c3649166a13339ac1a9854102fe3ddc2138c9080ef078c01380ab003e3fd47c18047008603941ef809f22120a2c0a08103182e372c1b086ff0d3a09bc03b507794b6011a839c4c70e7941ae8308ec105d61922344c01f0d11155e00f8556a0d31be420750658e023b1c0ff8bfa9fef0d6c1cd83a70ad2443c2b34f259e4a103a564c01f1fee2fea0c8c26f03212b16562838115911c567f187152259417624e9100a09f078c7f2402da14a00b281fc22900860c7412b4bf798962fdc6b3503784de3b0255acab5004d3fb68868feca05f32f45fd8d248acb445c86a8564832b06545df502784de42e27f2cfe5004d33c665e84c71a4a43e46785023817200a280fc6c9081d3fae72e8d610d9235842078e568a6f17542ec85870b2614da7f2c04304ae027c16380c295130dec5444fdf9d123a147f18e7c819f032c067800b072a07ca7dfc0391ea13ec681380e09b970ff4732436b83b606a43bd826b1b9501c67d586ff1d961a741fe8bf700b60dac087909900e13e461468f909f0f3e1c0444f91851608f2312c5b70c493e2603180fb01c13e063088f64936726c44d985a49edb02f43bd833e88af184422b4ebba0f63aea7a4c06301f6021a79ac38306e116562ca84029e573afc12a825906360d0459d4ebb854a3aec12b8eed863e1602771c1e313a13aee1138eba9d9f444c8974ebf84c6099c0d14ebb84560a92758d10b0089019613180649d3f1e043194e9d85aa418400580ca9cdb19bc7de4a93a1e60e041bd8a928b230d147b6409d8b0e16442eb809c9cb314f47124e4f887e0eaa723cdc71a2d1b263648bfa9c5b132c3244e1d86f6388270dce3b06f6386a6c2c4cb098636126c1c4cb0986360a70ac6ff0d3a01da29bc4e50a6d384e2e38fde9c1f3e247d54dcb8156) (ReplayFast.packedGroup 6 0x3aa47df80d08023016c00680111d1d1c56281826504c629f47fa8a4900a226bc7728123144e2794797871505aa1fc2219d04b08651c56359826f13891c262c785a304c609a4201808c8c7f10e413282690c7d1b261ee8f708d6b071c57646b3877e1d22350c5470776410234fc1e7004d1a2e03080068c9703f4018463f824e038a281c503047e0a4c144826504c6014c0288a031356001c7988f2f1dca00c44fd83470bd21fcc401826f05aa270408089da8bd3099413185938ff615c616f88088a0f158427245038ae2141c0278a030ae2141c0278a57019227ec7fa8a1d2076140c503457180c2295a2abc6b90319147e7e5906089c33b043808ec709c1141e52b85a10b3a163c2d18ff5019240ec4dc89ad136626bc281c37b21de1c0476382010996007c1d9853f02fe41aa270c2eb20c1129e0bf819180360642219ca8914dd040e0818432888b163c2d18402886b0e740714433886a448a1c8c4d90865077633f867b0bd218f415240019cb207740008b670e950b3e16c80e085970ec43508717149908c62639026845b38541b042258582278a0f7c6050919057e0ff8224829b09bc02d82d502be1b34367869b0d5a129c0a681ee844b0b540af407187721a2a030c07100c102fe29e83cd0ae21d5c3ac86cb0e0e3ed4802406180c2076c11280bf13020182112c20d1d7d0186030807180e229c203bc53f04610186030822d00e237ca030c07100c201dc81d8a6880ef01c45138355079a01dc7978f310742011c10b854102fe3b747fa8031006629cc53e810103ee0ee416589e480ef098c0388a27138a3cbc13787fa80c301c403b9113059e018476e8ff5044a33546eb8d3d1baa376c6e88201076214f479b428387660ec46fd4229884a0ee487e422580ee01848898071045a089411482831bde078c81f4225820208947c14061859e444c89e8f151e321d940f08fb300c10b3e1ef901b203a0a2c7f742838a1613ac83c8385088908a6112804707be010c889905f02820e140f1910c844b444c11282291fda078c3b28385204501de03b913d059e0a0c01342cfa27a0e443b2407780ee01c46a0407780ee3fd40388df080ef01dc28184c51fea0d3c2708fe50e8e4444114802722120b0416382cf0f0e131476a894b12da0b7c4ae42cfa222009c3a39109059e0b1c7f282291fea0d3c038822d21323ffc257899112da268c32585070cbe3392283c99102ba25b2281c0711bdd13861c28fe521664282222c02b0a0e25ea20ec54121362fea03bc1e3004e01dc89e82839d56089484f40779fea01c403b8df10402350203bcff500e201dc6f841ef803603cc141407783c6009c055807100ee0f7c3c38047042e33645f58d4118d2006c5fd80f304de016c34f407780ee01c420e81ef17d510760388dec83df0ecc29e81e313a207bc7ff8dd3078e0d5466c8fa718d10a0e137806e83df0ecc66c8f371bd5063e050841c82bf05fc8834135884e03b4096c2d500f305fc2a081ff212a38c203bcddf00e308b403b807901922b0403840c99e623b6a038c07700e202fe3bd80bf01723d5c1cc8eda80f301c403b877b017e02e40558187019243fc0ed8ff51dba3e6476d820d01ca040403f8399075a3cc43aa81a9008a402c7ab832d097e043c0a08f45091e01e454e853d078e0f9c38b871f1e421ad42a9815f031d01e650f8aab13ee2b340af83c71d2a1aca03bc07122263fd41168edd025a346c03b807903de32fc6c38a47148a355c6bc853f076e04d40f0901d1fe236020f7c01f00f201c40968d1b00ee3fd41168135038607bc6c18ec90e021aec100902883df3b747408e8902fe0ed44fa407980e204b468d8077045a35bc03881e3025a346c03b8ff5045a2afc2c98d1b03de3b243808ec70d76132c00f807103c6009c05f910d025a40747ab8399074200c4019810100f207dc222804302820c7447641ef80e204b468d80771ce504b678a81051f06092c017407780e2444c7fa822d03de0a0c1a7855700ee1384517812c89c3140c51e8a291e5e130c364412d80ee07bc141855700e23b7488981350386078480e83b706a604b46af8d5b1a9635742758fe30e8904d6767807080ef07bc1418557076e01c476e911306a60f1c76781c303c201dc1ef901b0f0e1cf400081351eae277c51f8a2b146e109480a41359dba27744fd8863146901de03b83c70a7a0edc1a9851f0986138424e83e70e2e3c8437d8135201d13861db8cb1197213842118e8c8a3f35f465d86a10e2e455203bc3b71aea32dc6a78d73098613ac03b42838a3e28c451982828a3f078c7fa851f0506164e2ec85870b26175427285328a3f07bc79783a120ed07be0388edd1fea0d4c28f8ecf03c207bc5218a411aee32f46b0901d0762127438a8d7e83df147c0389113045a3b3c28381e11fea0d3c76e8353108e07bc5558e491cae40741da840f0c7e39420f7cff500e2444c28f834f045a3b3c2838847003e070c76e870903de2b7c54b905d1599211e56e8a951e5e131c364c4eb108d07be1d781e100e23b748898ff506a640740f78e2f1c6638a431f840e83df078480e801f00e23b747fa86c90a82078480e83c7075e007c0e180711dba3fd41a9822d0932440473e8fdf08461adc37c871320c61ac41fd88e90eca08a47c180e5020207bc65248e982fe137413581ff0319))) (q (ReplayFast.packedGroup 6 0x43ac13e81b504ee16340d282ef0f5e0bb412a81a1032e146c27f87e10356061c11f85c90b1605c41b788f10572072c4c3898f11b226443608eef21bd1f862ec81b50a160b040328339018601ec09790eb06ae1412176c7af05de00d4126884d09fe171c79387e10a2a258449082ed116d1f8644188e305da23723d7c2ef0f5e213427f85c71e4e1f82426c31b0bb206fc03247e18f5e093401a892511760bb44b247af834a06d401a82c10e4a21343d785c704fa01ec3f0880b03311f861608035036a0694392884d0f5e171c13e807b112a1f840cc489b8c5604f244ac72503d20bb4446484d834a06d40cb81a1109a22cc87581a5006a257c78282f1134d21e60b590d08f5f257c49881e912390bbe0ed81b4834b06d40ed81b5034a065c27d90eb05dd13ee27d885485df0bbc2c5c2c1018506960da84bf034a0604177858b16760a74795472580fe3a6a2c5c4bf04c60d042ec84fe8acb0b04131827d0b0e3aac0c090ce8a2f09f42c6806885df06d40b58f98836b0b04779858b0b0e429403f90d72176445c2858035036a019418e831b067221e40fb85170f5e0bbc2b2895b05da22ba2b2c5650a2a23840f488de8acb257c0f489308a2f0b04779858b214a01fc85d91170a161ebc2b280250a2e25e44d085131345145e50d87250a2e226c0a488d08a2f145c4d4487985823bcc2c590bb222e4294285887904a2009448987af11da1c9428b892290f342941608ef30b1642ec88b850b09fe1ebe2828357038312ec87541b5a14a0b0488b90bb00f6098c77985870b1607040da81bd09fd0c0645c851111090bbe3d782ef060221e428c88948f5f1ebc17688870a3223023d7c9630a222392315cfb101b506f60de90ea83830a643b284ff002e0d5c28581bf0382140227dc5190fa500d61608319006a13ec77944ff91e63a5c4d1443d81ee082c3098a1c806b0b0418c82d9087a13fc2c4827d0c5643ac1608347073600d23d2c79d0f4a1ebc3d685af0ebd13fe27d8f26887b059c0b584ff063210f47738ed4887b0e8c1d2839d087913fe160831904fa13ee2c482d88383070427d84ff225d0dbe1b7841a9147184c07c83fd1145299e160827d0b8e433a315c1810c55296e0cc911694af0ec42128f1d09223fa2526cfab1dc21c644dc4a4787fa419a521ce910c8d17ae2f58ed30b6e158a342c3e10b2e00a4015900b108e42aa1afc6991ee61a1424586f90aa611241af4a418336277a0dac1b5003112e625c80188dcf05fc16a8445060609042ab86e6947f14fc8494a3d86a60ed47f1423b836e08ea51dc3e11d8928e66838c3921822c2a51bc4cb098a37e2519d07d1d4e07b2518c2d518dd28be79c8dee8b3f286c66f45998b3e166421f4a2b8a7e05fc2ad8f4f03e5287e16a8c32932b265450d8d1e943b0edc7648a0d0dfe0e547ae4a0d803e38b225ec5891419061600b81850b3e166425e8e4e91e72874478850d11e5287628c85151341286e50d8cbd098e338250dc4c3098a32ba506c59909c9281e2938f1294073b2c36749fb85aa329a25dc1bd0976061221eced505b2018c21e8fd493c3048410c89e08e63019c398412b825604c402c49f7863a0d224fac3bd006127b6010807093c703c400f8fab07fa3ea24f0cf51154607b2386c22f0e19277e15f90d493b73a2c6c28e0893af0b546204169863a05a40a2493b833642ea49bc2fd05de24da170c2e105f20bcc49d49d5876a299a000c37d000127061d98fcc826f0ecc09b457b876a15ea4dcc3b1149904560b18a1a8047045401149b3828e456a4d6c1f9214d0c8e031832284eb16d413a4283875e0a0a4d5c3b51e7d02960528fd88ef3140c506440d80222aa20f7c64b024e03f421c839903de41621d4c4e9081a18e47c983dd0751002610c83d302421de48008693001200fa4c2c22b0672094a4c0c1df13a11356772868a872313541c8497b820a00ba0e3c1c7076a2bb24b7cc551b2a04845a1494ba01608d21ffcdc707fd251e1fe8c14927f0c6c1938178927b39a46fa83fd183524e66c88db307fa2f8248cc24f058a1b52488c91112de0bcc4a6491185f20bf449f48ed92322444289891c91d30efc32545c5876a3e7a25bc373096e00aa2cac4a91e75111616a80d10dca0c0a1f8c1bd09761412167c1f91a6d0ab616485b90cea17ba13ac2ad00da09ca041c40500c609d42ca84450b360b3c04180b9054a01640c081a7003217147b542cf880a018c2cd8fc508060fc416745958b0e1652431c8bf117619544544847813e0112249c4931cd2124472144938926125c71c47599cde38ec24d8e6087eb0fd405280688d6316ec2f740678d621b4c03347558a0629b23a2c3a1008d1c5638f86f880231c54281874500a23d34384859d0b1e0a5414982890b460a5c1328263081200444ea8a63159603241fe8a410c5209bc4a389390c220b945708345127900460088ff51385004600e8ee5077e40ec7fa80310066292c51280fd03ee00840bf80108e8b140c38487150b1e168c3a283bf1dca1d54204803101fa1d64423826313ba27b413783fd0fea3cba423c26505aa211c51a83fd100a3cba423c26704ca098c134826f05aa1fc400c475984ca26f416a8f2f227620123aacf4d0a051d1638a868b13711c2676e81050e11004652c89e105aa004239ec05b02fe1a0c35590908e3f) (q (ReplayFast.packedGroup 6 0x233c472844b00ca04743b587751dde1cdc86f84a1094611b40974149806a259403d803511c60b040be804905320d1c0b880350292255a08ec11d018a02f419f4149806a05f4160804905320d241a3814702ce1134466864d00ca1dac3ba8eef0e6e437c25184a108da36cc160817d00920a641a38167006a04be0288955031e1d1c5c040df80a22e02063c07b05e2097406d82c102fa012414c83490c9a0d1c0b381710356031c4cf88ef1086235c2e685ab05720c4406f81bd132e145486d876b0ee61d0436f86c5013226340978ef3030e073a097c58d0b8e106c4c9836709e5037e15c82c1214a09f40c385c71326146486e87730d8a073a063c2c102fa012414c834702ce236c03d80db018e05f4160804905320d1c05e803502fa0b040248299068e059c0b581710b92119c22590a501be3b94635800705dd047662e80df81be0e7401840db8b92262c03d80350b920bc44a9407b858205f40248299068e05ac2e4889f058205f40248299068e05ac0b885c90292182c2338213025e0d243268167035600d403d88a9092a22ec22485cd0bbe1ddc06d82b91105036e236889310de4224239811d114a3c3406d8c8a892b182c03d864d028e112445d85df06031cd42504149842604bc160817d00920a641a3816b02ce05c41a480350b9222f4333889f1176224c43788a9117e16ac23a814884270b040be804905320d1c0dac5bd0f5d04be28585f106020b040be804905320d1c0b5816702e217240da884d008604bc0e5c0bd1e0904be09784670426072c43b888710ce21ec224803917010c06160817d00920a641a385c70f5d072e28c88b5111221b444e84490072072a109c8a11182223428b88850892072e1208b4a836b06d418088b2836b06d443f850d110106d628a8519115d052632a814880f716ac2d788c080931c944fa804880cb0ae448240498a36410c16090d50426189c339826300ca0a74799849500f60c740da81cb208600c41cc81c1009228e4437451b80f6019418e81b5039605f42b2834d02d6172444f834d02d605c42c38fbd0b162304462888f115a146c32a80391cde446c5c5458b9f7a22a42248e690cb61944461458790ea21cc4358651089239a22b2c49500f6019418e829d04c63ccc03f886f092a098c032829d1e6601fc0da807b111612541318065053a3ccc03f817d036a3e0c01c8539963e2d240298b728a3722b443984751189145e4388039111901fe03f810c892b019418e8035058212541ce887901bd0d061a08517009a014467e451796f2014c5924495858221e401843f9892a12446634341999e2d3c0278dae85db33ec6668051164505262ef8761218504be45588a70a3221f203dc065063a00d416080e5029205c403d8f5f018501ee072807b073e00c203dc2c102fa05240b8834d0ce6039403d851b2022065c4fa812e832f0efc2b1407b8a3605f411282c10b9200d40be81cb029205c41a6867300ca0a740cb807b018508962a78214825f04bc07b80f11879055e4d98d04825f344c0748c9880f709dc03d826321d604bc1d283a7121e0bb20a4c03500ca0c7407283411ebe05f411281b50b920b0476e8031005e0e641cd8049029243540cb90ea82930fe40a480f1136e2bfc0288c30829305240ab88d3089a235a1fcc3f90292055c46582f111ad0fe66658cf900a22c821a0c58b044b019418e81b502fa00d405e80e5044a00c41cc839d0092037c177c2ef067e1d6c1a0805118090d063ad80ed00a231fa19fcbe301da3172177c26b0eb6014407c80f1174909ae07c80f1175107061cc839d09110196160817d068e01942c387ae836b0b040be831b068e059c0d2c2331f7608d20bec565067e1d8c1cf839b07320b04875817d1de600940cb81810396095418d884d0afa018411e417d8ec60e6c2b290eb02fa0b040da851714b60cfc1d683990a7207041bc81a5006a09ac13185870b7a3d5c1778277077e00bc0fb825109760d0429983f90f4a35aa28bc2c100f6145a249c4930eb10bbe0b382ee8f4b0ffc76043c187b20f023b1c539006113c625884f08acb06d4160827d0b1a01a42e385bd0b0e0cfc29c8f05214a07040d2823f0b92098c01280c306721594755819703561e9400c4539836a05ac03f810d214a10d61de8eda836b0cfc01a80250a723c9c03f85c7214a083476d81b50ec610d229cc0311f320e7405190a48383070428dc0e5005d13fe1cd83a508c9070607281c106833e6405e90a48383039401a82c109fe0e740e080e100f6030a0e0c4ff0736094407281a50582146c1a08f99214a445c85d81c10a65146e1de84ff81ca00c219fceaf214a3b7419f40b588ee02d219fc4ff1d5e429403f858704c60cfc4348eaf214a01fc27f85c70b7a161c0d2803504c6146c19d87e08a37438459d8f5f063e00bc128853904220d04431851b13b62242434c4ff0b0e098c0b887e1067612ca3f0c76500551ebe05e827c87f331bc66f8b5b14620fe2360c6110c1e37ea1a0c341187603c4688451b90c627ea27fc2c11d5e3bca1fcc11110d10d0607b80e9192d069628585f103490bbe18e889a85db0fe430485a48397175c18f8064836b0b0413e858704c643841a0818114cd069617682ef034a06d41608255032e068442590eb0396059c88441cb834a0bbc0da82ed04aa068416081971096) (ReplayFast.packedGroup 6 0x1d247158c7b0ef230023f0c46d083d1d8e1ab8df506f6388a38dc39b07420d5c3b18de91bba38241bf80511e9a192c018874916c237fc63980e517ea01147e1805b021e380c7e8871b13711d8e1ab912f07361d843b181c3075e0e04028839b1e9a192c3a487af09aa2bb43f0476187360d5c72d8e37075e3d3432580310e920dec73f8ca701ca1d8461547639c2e3d3432580310e920df47268c8901ca1d8c60747e187363d3432580310e9235ec62980e50ec22f623d7cafd172a1de458a45df8b56177a3d2ccab0ef23a0a3bfc53d1c8d1de60768763876a1d8600e85168eb716fc26f47598f46200c178881a88af126c22b4459876a11623abc3b5007a26aa3aacd9b04322d7a3a1c2990a0a3a4225cc35b09711cd61598efb066d1cce85d808a841f138c10784de86df02841b7471386a60ebc38946638bfa16dc33186228e4b180431446df8fde19743f646dd9b6e01845c245a99b7201845c342a5858e0c6c13482a50142123228cc2b70b5214642f241cf856e073c36d82748bdf0b242f746d782a200e458e468d81860a6c1a5464582d63d9a31fc2c504a20d1a315c2bd068d186e18d824d068d17e61408285066e3c0486e45f198d231dc1bd8c7c8b9b29745ab43018602178a058d0470d1a02c22d1c2bd069102de05b80348b4315f40df858087e30fc4282835b00310c2e18581ad05623f3a2cac5470af9160e6fd8a371a85134e00f853f04023892268c4d10b06134a2c5c42518bd161e1be81c68013109c0044573884a03c41058a5f08a515561c88a3a886326644cd865d12d50e8e262855485170a3c1458144872310c41d183908acb0d1c7b3877e8abb0bdc3fd45358c2a186c7b5451b8dfe3b2c380848b01f2184c22a83950aa5145e02d842507fa3eac37c86ff1d521a74765906c88ff131c814441188fe1042279c1b10ade1cca270c5a916d9125618e814488df108c1e8903488cf0e04712435f86a60ec41af445b876212442118f72889b10e406e444383c63b5c0ec442d80a22c9a05fc4eb043602fa1f5c37b075e0f1c00f8353043626b42a0841d059e2b243668ec70d9613bc2668ee10e3a1d5c83183e70ae60fac221846f0bf210b2225c61317fd10ce2ae80c2879b06a403f877a867f14fc1018742864f0ed452340b58b5602d436e85e2852f0b242f6427f864e3e3a134c327210d02ce2dd90fa812b025405942678b7a42f211ec0d71e4508a62de82c304fd0896309813683b300a401581d91d55084e1a28594836b004453641ab88b6100a0c7c541079a1c4a0bec203020705fc265853f076e3b242708a0c819305f4081856d034601842d0858f052a03247fa903b09ca1034284818f03ee084c54981b50355084e149856d052a018411e858f0512078c299853506f217bc2c88503035726d451682232105063e798803282fb068c2ce858f04c61d5453680110a9e03243848f4d144e271453986130c5209bc4a741038206063c3aa863f13ca29b481d8f4d14d208945394103867e153c1a9818f034601842d0858f04ce05f428189b5062203241e784e5145a132c11485030a9e16742c782930b460a5c1328269020618ac54f86290202184c4e48409042505f631f81a300c2032481d87091e9a06ac4da8311145a27a44e4817d153d06ae2c785a3081216842a784e5035610cc54941ab8356271c51489e713c62a320d5c1ab139e26f4112c0f1044906ae1db81ab146a05fc10084cb206d06ae22581ab01e22772225c3fd04c6132c137894484cf063c0d18aad0a06032431f8a4513f240ec3848f4d15322764567837b13c5063e133818f155a2a0456c903b0e123d3454c89d9159e0fe61bd8a4c867f004454d418f834601847fa903b0e123d34206818f14da26bc53b8a6914e627141d983c906aa124421180f90c26416a0c7c59d0346163c7fa8f4d0c52168419f84e5081a1c24131818f139228b454f826f0996184c4a6418f83463fd4206859d0b1e3d3431487090b420cfc272826504c60fe40c788f487f310cc55b8ab3149a273219fc0c903450c4681d8a8484cf140c54d4229936a1de4149829704ca098c4f4813d022208a416a8a9f118e3b7413789c8844b10941e1835500220ecc1cb41ab87860d5400883b30dae27720d1d03b14a2004452581a314c229242a785a10b1e130c26f884b1e5d068e0d58a2514a20044281826704c6077c8bb81a3097e29240fb837b044a270c00e8f4d14b2184c4e5422594a21c2428141ab94a206ac0c38225002106ae0d58a63030e16842c784e51492132c100891a84fb004455341ab8a9e06aa109c3fd131106d681d85031e9a004429e8709042635ac5638a7913a606d47bc4213802225f44e0874b0e9e1c0c770821304fa29a45498ec9145109f601090e2836b25f40da4213935e00044d841d5884e0b3a0e5c4eb104106f613182691d8506d62658a7883570044528418f9b8e25f453c417d86aa0f3c4f641678afe19120a4cccd07f2332a097c6091ed504761cd856909c9036e00e89ab07fa3852063c39d07320c7418f848c80870c7418d804280f704844ea4049876a3df201ac2c102fa012414c8347006a02f40ea90a4806b0b040be804905320d1c0e582c102fa012414c8347036a0b040be804905320d1c0b581710b92119c03d83490c9a059c0a3803501b6031c0a4895912d2))))) (q (q (q (ReplayFast.packedGroup 6 0x134205bc4650a22059c0008015107e02dc043808d0a6602cc2e086230bfa16ca05bc4650a220a0400a82bd016e3e5c03945b390b2195442a4465874a16cc0b3839b0c4e11942e08359080d16ce00087af04ce1eac42b82ff0ff514ce0008015010e02340b880b30f5d14461a6839b0a223b6c29990bb0ec514ce1cd80310a22215c00087af10aa193c42c831f0c0a4114312451182ce189c1a682811dba208227dc3a707420c6c77644d9873600c214bc47d1dfd06d61a68001073600c47a68f1b0c4e06d2140c4fb013609343f587ed04a20d6c1ab84d905021404433829710a113ee1a684d982ce00047a684d78c4e13463608856852f144428a884b0b720a5a140c3a706b60e841ab84d70afe0a041a543339096154442b42a789f6212a0b3c1670bd90a06146850484e705ac01341b5836a09cc422864f108509ce32a865b10bd06d642d885d0ca221020b3c281074e0e6c0b3856309b217bc0b382811fea00043d7839b1e3600c20b3c39b00660a048698ff5050217ac0da81c30ac240c40b3854f074e0e6c1ad83a106ae14cc1998509204a0c6c36a85a305120a9c16386190ff6212c1ac818b0b66134439f870b0d1e1db4139806b0bca20b42e084088bcb01b42f28798866706d40e1856120620a047fa83a707360d6c1d08015063e17f42d1834906660a2416386191f36022c42587fb0f2e20b40c5886e89b70d5c897428189b6205a0e9c2d518cd07360e982810399189640482eb0ff5159e000865d05ca194c302880a89b73fd400083311b210cce00b84db034d06d636f81b50e863ae47de8289059a1f1c31282df0f9106d63a186df066617b40b38001074e0e6c1ad835906ae06d43a285790652159c29986470642290423687a5056a197c41f8ea308f61f0441a80990e4621de0d5882c8f4b202c16f87fc8e8b00043d28742836b1d0c00087a50dbe17b42a783590bae17f40da8f108e871d0c40b41ab8b8206aa36fc7430bda00043e988771035194e42e865310b50cce19987d28c4b17541d3839b06b60e8430086190c490cce3a185ed1fea0004199887310ee1b7c3a2875490ef0e9c1cd852d0ac51d563aa822304362d0a43acd9304322d62199c0011fea1d0c1cd88751dd2192c199881690eb21d43a189df0b26205a43ac1df0bd90cce198833319851d0e2f68ff5074e0e941cd83590fa60b143a18349053a0a4c18f83190c123c442b14873874e0e6c1d0857f0a46158a3a1c7d3058a17b47fa834903be0a4c14e8ff5063e0d3418e83a1013629041ad8357074e0e6c30c829b074a0d64018874908363c6c24684931a822fac13787f88bdb059c6f745eb851a3b7a20bc47b082d135e1d3835b07420d5c3a141678a16059c7fa835b06ae21447898505051a0a642f684fb09ae0d2440b41678bd621d4439816690d706740f341678a1621ac2f588750a2a13a47fa884b10aa205c162816714de21da0b3c001074e0e6c1d0856910ae0674327911503ce216414c81b702cd21ae1d383a120f621aa43bc5610fbe16fc7b589190c0207a63f581e91011145628a885490eb142c2f682c9102d17ae28583a7073617ac43a45118a221f4a43ac4d710e7143442a44d790aa0cb4285800106b2177432b881b109621642b085d70bfa3fdc53784d690e3175c2fe8f6a90df01b45e646df8dbe1f9a436c5b909c521ae1ab835b0a0229ac53d8d1d150521a642a88510a2b14543e948679c0e088c5ad45ed874e0e6c77c85ed0b72158a431c38510452136290802a905f18042b8482183c6009c163868c8ec7215c3fd82eb05ee202440b83190ec5206e42b88550cba205a3f6c3a1049a011a3d7c83f10ae196c42a47a590b2195c42a476385920d2a354c6a90d962ad2386c3a50742243c24642d78446407a038c1b90a11000603882d71cbe0d5c70b870d073600cc0fb80011db63594081837906fa00ac0f18e5a800301c416b80011a061c346de8007009a2dfa16bc071155e2ac40008d030e1a0e6c1d080311fea1d846de832f009a2dfc022804721e208f41bc880305ae404c7ff8787181e39340fa8e548ec33fd41a647198fe60bac401470d9bd201c63868dbd1fea1c346de800107360d5c0198edb03ee1c643b080711a4e040c6604761809e01845d08b7116820dec081471999ca013c0308b608e1b014c38c823f0002140c1cd83a11446339403883af069a205c0288b2b048e00c477280452016011c3e98cc1047a06dc35a8809046a348c4eb81e50e191c6611f800100a6339400386e780a22c7a038c00106ae33d41bd8ce4800300043738dbd07363b6c6a48357000237743738dbd00c22d840108de907860e6c1a88f4d0e923fd43258dff17ea382c0388c7280031b9c6de83a707360d6c1d083571c861d8c1d787191e9a1d2401980311db63fd40fb80fd225e1d8403087ed1e26092c3d7857f004200047ce87a5185d00066c480011b151c6e125857e8e331b9c6de8ff507363d343a4893d1e9a1b9c6de862707363b6c01887491e9a3d6c0f1840504f2009c41787f502d60bdc40846e79c8637d41cd86e70e92306a373c71b07360e847a680310e322b445698051172a402c022812902c22b5a35bc2d502fe1b9c1238243031a034435b4719873600c407e8f4d0ec63eac77087190ef201ac4dc805119463f0c3d747ed87360d5c6ee8f4d0c96) (q (ReplayFast.packedGroup 6 0xabc24ac20f009e36a2241c44902b21e5c01288228893068c2eb83a1008e0e9c1ad8357163e33146618cc706f6088c669857f0372141429490b10f790e2e66282af968a013c6ce424b8fce090c0b48167049633240a7815d0f6a11f43f4427386ae19fc298838484970e840238cc902b2053c3c691050f69090e3f58243102d05a642b827302ce0e8402380b709520abc255839b006200cc07e874902ca0e2c8b7824b02d200e44b78b03041e0b265a5877915d10abe1ab8d9e84e70e8442b80b70bae0e9c33f82c90afe02dc33f82c910a2059c157839b06ae3d343a48fd704e620b4224883e855f068c29881d883970d5c6ce8d8f0bce36bc56283850395050e157814320dd107e1ac8357014e107a15dc2bb0bc511de15d82b310310cce2d885a70ff90c5e1cd864500610bf62b7905485870b0c0ac815b10290b0e3c8815d0f2908a64a58236841f2d0c1bd8b46839f02dc0e7885e82cf08a41ab835b02ce083c2858f13074e0e6c1d088510586215417d85631096130c26381db1aaa13ac7a0871b00650bee1d3839b06b6159c2dc819d0aa10b0e42b835706b6059c107850b1e2621441d3839b0a1a212c0ed82c284530d5c1ad8167041e142c78983a70736076c42b885104522154286884b05870d3c27185690b8e0944142c7fb05ee205a114c35706b6059c107850b1e26214442b81db002a159c425850f104600942b5828504a21ccc40b82290ab90a161d3839b0ac6134442b420f82ce078c107424b816e1f9c17b82e50fc61f9449d85b2841f0e9c1cd820f0ac6059c0e1835b07420d5c789809b03ee094412580470afe0a147028b9b1d123b6c6b5801f044605fc5fd87ef0fce1b3417b8556850b059c04d820f10ae212c12587eb06ae0d6c78983a1074e15fc023886704a2205c6e3819b0ab9093619987de841f059c0f1885706b60934128820f102e171c2ae424d90ae0e9c1cd85690fbe17b417e87fa82d31ee417587b682cf009c42b80b705f60d143e984db0a16193411f83a50742243c0b385d50cea19ac24180c905860a140b4884510661efc18b847721921e0c36180b70cea08fc0e6818721761fe415582fd03a21f740d6824d0fd105a60b487c0850b027c24a416982a22c7c01c839b0fd60934019416790ae02dc26d81690cee08fc3e9850b06b60d5c42a85a70ebe06b40d781670fd505a648782fb0fa6215c05b84db0a16193411f866d00c2215442c85790572169c86d85f7013e1dac3b981690f021b1423681d1050a18ca2bcc0b70c9a20d442a88590f82169c86d85f7062e11dc74f876a8a4b0bdc17287f085f7215c05b84db04ae1f4c285864d047e0d6c1ab82fb0cf215e440b885510a20ac42d390db035e1b6217dc23f10ae02dc32684db0fa60bec33485d501920d6c1ac85e70b4a0e9c1d286090a16205c42c830d0056149442881af1dfa053c0aa87c1047a1eaa17dc35b10ae02dc26d85e706b219ec77a82fb06b6215c05b84db0bce0d6477a88030eb20bac2dd87f285f702dc2f382e505ee0bec3f887a10b7742ec793877a8b67181433c45af8f8e0bdc3e5456786b621b22a8c56909bd06f60de8f6c827703e409d412f863e04ba299c1fb1521134e1c084d2867f0ee419f418f86aa063a288c2f9126d104633990cc84730fcc20841dd863e08e205bc60b016d053656181dc81cf039c0a644d7876a383a267c3d1125d132675484c8845b00741164489876a419a09dc3b902750d261dc914a85930d6c1ab8a06816f073c42c845d016e0c7c1a581cf10b2117415e87fb05d6181440442c387420b1c75841678af2214205bc2c3102e02dc0e7816705260c7c18c812f101a16f4175880082cf059c05b82c906910fa60bf8eb684e70d642dd840882cf026c26c825104e502de2f780010f5e02dc0b7816707161eac178880886bb0c642d142ad836e009a0e7c0010c5a073c05b412f874e0e9414e8319025d073e058800108ba1224059882d1f7a0fa43ff85b50be60ab4285884f06ba073c41243e980021224059882d0b5e117405885f3055a142c22f8823039f102c292800110ae173c2fb87fb10961f4c428825b031612d40d781cf121e20d41f486910e76183c26741cf8ff6073c3cb448990ae194441f445d902e0b0e244885681670d6400a80b30b761ac422e82c3080d12262b38fbd0ab911761ac845d09ad117e425835d10590a5e2a8881682cf0e9400a80e1052e0372058c0b101ca1362058c1670a6612243d580b10002144440d865f08be20fa288c1670a6612243d580010a22117c2d988408a23059c28845ef903600022f6c35b1e15059e29984890f56059c00085ed08be198c2a845ed8a663ef42ae88568bcb20fc2d9c65f10a9154642c8659107d14ce0588816882f0d641ab841689a313443ef884b0aa237c2272c5c709c9144600080b11035135e2dd840289a30d6c2dc84e488cb053c01c8b1e880f021c20340b18a2202c4140c16f09b102de42a88590c9e215a058c001016e02c42328489050220fc42c84610ca2215a244c16709ae0002140c511016e058c1d283a101621194244816b020e099c41f87c10f2e20b43fd885900da11d45f740b18a2202dc0b58163028e0a04285816700021ebc313810708c23c14049c7c10f2e215441687fb01260abc03680b088cb059c33182c9073600041d286b108c6) (ReplayFast.packedGroup 6 0x22414d8034811b024c0e183fb002a023401380a90ce60b1c0b8868c83131fec0c487de836b02a4339816f0ec210420d2c2750db60732097cf050ce600548228ecd02e2022208ac5bf0a0d038e1ad835910d20a9c2ec809b0b7e3bda04dc35b06ae038c2804093874e0d6c1d08357013619343e98093022a093c2bf81e31e25045627d8f6281270fec32681a503a2177403880a903ba0b141cd8031006606d41a6816b022a29042b08147025e024a0e8c0a904a2093c3ef911903d1073e2b78850834b02a486988548137069404d87d2816f02dc23a87b28137000404d80a903be435c19e814703c60b14285867107f60e6c0188317022a024a04dc0a90002078c0ef809b0c7e0a7414981cb8a6a08520d2c001073606941a2833b0fa618fc01941a58152000433986710cce0d5c0d28343067a44bc1ab835b01c6140400083fb01520e941d081cb02a6073c0e8885910aa214442585df0ed61d0427987eb047606dc7b4800714f507462c7859d021218a20e7c0a90a9e073c13e8534839f0a8477281e68397072c05441a586ae0d6c054866701c6140433881a502a6072e2df821e834b0e841a0900b0ac906860288b3482cf36446dc84cb1a6102de2368471083e1f3a054c1a502ce06846dc80a9004e02dc16081ce8343153c0d281671b22001c0d080b701520e6c0188eeb004d06860b381a5169236a40e5845d01520e6c33f804f006233240b6802682d306840b441cb816e02a40e580b7057a059c1a3829b006a09320e7c3a70736158c80885688397009c05d8034834b02a43e98857016e02a406b82bd02ce09043f5831b068e069440481cb05e21eaa0e5c0a901ae059c14241a58736192c76a40b78152059c1d383a1016e035c42b87fb05fe0bac3d581cb048220240d287ea839702a43e941a58632181411e8045034a168411b40b78152059c05b87d50f8e072c17f82eb055d072e054825d016f073c05b8854835f001c5a840b78452073c0e58281016e215c199850b21b61dcc36282b90152074442681af10a102de285864d016e1ffc41285ad0a42214c0d7875e855f1e743e48319050b1914013428181523dba139cd2b188634cc2bd8bca84bb16bc3ea424d8152009a114c0a909b5087e1ad84e31dca137a0e7c0a9039616e401580270a56139a0e5c0a9002e069c1d3839b0ac6073a071c3a7074200541ab85a107e215f206bc7d3048e205a054c16701ae06dc42b80a901c60c6c3fd82ff05d61eac404823d0349066e789812e81c702a442b80e3043e0be440b411d8a16144c43140e3823a038c42b819d033506c61d08228823b038c2a781ce8153038c054811c82d30d6c272411d874e0d6c126819f0b8e0472054c26301ae059c1cd916f12761d2476e9013006201fc01480a9063618aa054c857016e035c33c867f065202a425740e3874e0e6c0b485630ad2038c15f901081c70e6c1d3816910ae02dc0d8856301c6072a125c3851d65072e33c86050395087e3ed82f70fb105a60b481cf82ce085404d41cb8a4a1c620d8c16910ae02dc06b81b702ce0e9c1cd835b06b20e84162831b03ce06c4206803100660c5c08a8347005201147a6874902de14c42979103080a45bc33b907b0c6a172a0d8c0d7036e059c16281e706360e9c1cd85630a5e0c5c0144169873605a40ce803282d3215c0d88169013506c61d3839b0ac6035c0db8167058a072c881800714fe06c20e5c2c5074e0e6c2b180d7036e059c1d0907b1e1e06c620683a1008a001c3a98d99214637920cdc24d02d3066c142415390aa04be428850d1095035e42b80d710b2035c1d083a70b0201c409780e302a6090c1cd8563039e19340b385f70fd6214442581b10ade0bf425a8d9b1b9e1e0c26184f082a70e9c0e783a10b0219d442c87eb0742011c0b38851107e15bc0a9412f81ae073c1d083a70b0201c433c812f10ae216432687eb0bee21440d8856f05fa1e0c258885520a6212a097c85701ae19dc0b38169052604bc18c85c70c4905a61628281068d038e29682fa81af035c18f845d02d2123c31e863b064a00541d2832b01c60e8402381670486072c10f87e70fde0b943f2421f86ae1c3c00a83a501c60d443aa83af043e00e45a68b51168a2c0c2a0837b084e3dca10fc7c30f760b943dc41cb84860e840238c591b622d1c6d6812102c61ed20b4c5d701ae0a4c1ad8359063e117431b85a50c7601c40b3867f04e6090c10f81cb1b61035e0b383a706b60e841ab8857016e035c33681690afe06e4282887303720d6c1ab85050a52087c29183a1008e1fac425824b03720d6c1ab85050a52087c10c8da884972d545bd84cb03be2cca10fc83f07ca208a0b4c857016e035c33687eb0742011c0b3883f02a6086c1118b4882c7088c10d8b4682a70e6c0b18db116fa013401c81531a01058e1cd83e502c62d445af8053163e00c47a680fd0e922e4c589877915f5058e1cd8051009e00e466981538f82058c018407186b60d5c03840d790ae0e840238167048605a412582af1992059c0d180b706ae035c1c58495101e02a62eb801506ae0e141398b1b004a11f423d80a881af2d2405b864d00721eec20f8145027e204c048809f0ba60b0c3c8866902a611dc40c87a30b4e0aec06b876b10060974187821e855f092c12181690742011c0b384650742011c1ab84490906))) (q (ReplayFast.packedGroup 6 0x19440b80a900e201b442a80850a16005c0008065002a0d5c32b885910e20a2414a80c907e208fc06b814310d6054a042c50b06b60d5c2c785bf0336038a036c0710a16005c03680a91e3e1a9c014407180ca205c054806d002e000404288550cae216475187c100e21fec1548089105a105c41a80990e4611b477f857081130234036408580e21fec00b80b100da019405480b31e3e20b43cb80851096117c411840b01ae1f4c0c581a4810b02a40368f1f0f2e005c059882d0b6e175403887fb00ca0d6c1ac8ed901ae1f4c06481a50b4a061c0c48561097901c600b800100da019405482630b8621c440b88590cae39b442a4017815201b433780170122170c0578085025e01c415a864d01360c34045833701120252057c4e906b6142c28a8153033e138a045c6f30ede04bc03882b5015201b432685e10b56022a042c091025e02a40328084813701b4054866510b1024603680a90cca2164054806d0122019406b823f07420e9c332801709d215f40d882428123024404d87fa812b0254404409b825e0c3403882b5002e02a432683571012025419b86f30ede04747fc409582aa053c3d582db0f81024609782df0ff501c603680a90cde215200bc06d015219bc42a812f00da02a4332864d06b60d5c428885901360c3428580910ff63fe43b58781012a005c1328295101214242fd90d8802f02a403687fb0cca176409783a706b60d641d085a50b7e0bcc3ef82df10120744190858100e2005a04ac12f105e02a2048c0a900da199404d850b025e216418685d9056a1934032835b06b20d5c13185c30b4a17d43008617101202443b587770f021bd431880890ada3a4c12140918bc216ac2cd882c81130cdc17181590f56410c3cb4017802e069c2ec80a900ca095c0d181ca810b035c520814280db04bc036833101920242036c06d01520d6c1ac80010c3a185c04a85e910e21694042846101120e941d08f430baa176c22080af016e0bd405a8ab8816f1eb43cf87b10f4e0ad42d68471060102d640084710fed02be3fc82f50f5102260aa815d0f51021603684ff0002025405485db0baa175c04287f9105221144198841055202d408a40858002175c2ed80af012a01b422080a902ba02e415a80890eea1ddc39b86f50942128c1f280851072207c1868025016d02160ae847108e6209c3e2802505b61f5c0428247066d02e61d283a11e86175c2ea829d0bb6005442e88370f4a11c416d854d01fe2862057c0b9015e0e9403282c300da042450940b9815201b430b861d06b60d642f485a4815f025403680a90c3a0d6400a8461080d0256054806d0c2e1874032835b06b2098c2d28291216e025416180af08c205ec50940af89fe041c5094095874a0e6c8218f0880db0194054839b006200cc0d582630b86410c0368a4110e20b0c0b88001015e07743928085012a1e6c41887d70566091c19b87350de601ac3b78267120a217204ac0af0356098c05485c310e20e6c019803102e200040ee8725010a05a482180650586290405c87950fa2201c41d8247012a17e427040b981520e6c01980310356170c0b88001015e077431485f504c621c4392808502d2410c03282c3148201b40a882b3017206b4402882b0f9a146404a41518f1e1e2c12382b1066e1bc43c090bf21861e242368471083e1e4a05cc0a9073600cc01881ab0b8605c400080af03ba18a42fa826310e21c94042904300ca0b0c52082b3035a241405c8247012a1cd40db880a817302a40d5839b006629043e9409585660d641ab8247066e1cd437986f100d61a8c3c090b704ce0254861828f0fc220da057c171015206ac13185c310e20e6c018904300ca0b0c0198a4100da20540a8879110221f2c40e8803056e02e43c1876f0d4624140578819036f01ac13341ab835604ba05cc5fb062618b485f863301721eea0a8c065102a02a41cd80310742180416d8321008a1eec3f3815100722c7c07e82dc835720fc05481ab0c9a196432f8859218e21520d5c0a9000207740d585fd0c52073c2b88065064a1c820d8c1b7036106ae00081dd03d206aa0eec5e903b907a605486010b2506ae00080651421024603280a9052e02440d541dd80ca02a4561853483a301940548243064220220e7c0a90b861fea0dac2d518b10226044906f0bc616ac3fa4085861a0c24406406d810a01b20d6c30d0ed61ddc3c086f50c6602de19b8247016d05c603281710357179440b41718c9a019405485b70d4a0a5a0a1c2450fbd04be0328816817311b420f80b8822b1efc16d82df100d02e64098471103902de05b87d6812729946ef40658736019401840918b6e21c2046c0a906b206aa045c35910ed022604085c100d90196054806506b220b42e08461080501b61ac84610811019604981c300ca02a40369043004d01b605480651e0a0fec00a8089017200d2032c4d9012602a41cd808b011a19343338671022a1fec42c885504b60aac03685cf00ca1e5c3bb82c702d600cc30d87eb035a0c5437180910185023604981c3011a009a045c0a9012601ac045811586b6193433887fb10aa16d40a181870312062c08a884a811700541fd808b011b05ac16390e106960c7c386831f06360a641d08045011a0d6c1ab87eb0f8213ec42c883f02a214240e78d290dad02360da83fb015200540468f05025e) (q (ReplayFast.packedGroup 6 0x1845c0426380c22ce2130c061166d097e2a386c884bb03f47cc425b974605f45d342579d323eec10b810f1549028629f82010141063e369818e849f370c7728d32849b016c16a817f044a092e34383952125091624e8004848713547fa8af8847b0efc801423b80c22e3a114c06115cd0896076805b02fe0b5434186ab1c6104467fa8c9e81d3044416a80e9019d023e05e808f1e29087e59b817d16b1031e06384ac83d305f459f41dd9bfa05f46bc40b581e202d20e8cc6302022f9a0e7c2a3053a04f47a341cb80c22cd20dbc21b0889057680483df1dba011c11a8ce7051a06ec0ae802683630114023900b187e05020d6c28d029106ae021863e83531d747a941a7965e018469541a596363fb20d1cb010d163112043c01b040a021a0cfc20b0449066e3098f5481e717442e98368810f03cc0434199803a2f4a0c8ceb31d31062e07b8585112d0626102826f0c220c1a0c1c3811f5905c623c84810cf900060008f8c82d30004840415d800210ca0acc00114750556000819882a700042bb415180023cba0a7c001208105260009056828b000475e413780020eaa08ec0011d4100660008018820f14fc7c58f4f0141038e78b833e81a307fc2a4402da11e00b2002c00519d102861d98ea4813f02842598484800b041c071806b00420d5400283bd1dba3ffc76d8033187207dc0688caf143e027c5dc40d181c600141de8edb0239001608380e301a204dc7cc820d02023364757837903b60ecc6828613040614fc0a2855b0c921d2c0028ed1200a085c12a414583b612fc0d4877b208617240ca8914826f047466c40dd8a7e07fc06e412f8a923d3c09b411d820e0dec0be8cb481a3041c1d980e300d60d541e48c39025e047476d8f99041a03fc1cc839f01ca12fc8b1837b07660d541e48203072e0b542138d0f01a23454111915f1381034616a853f0406034400290610d9a3b44383874b08d6156c274900d07c5034616a853f04060d8c32486f907c6034410b86c8825f458c66d411d87660d541bd916302fa32da083c0e31fea342a07fc1db079901ae0358b1e81c701ac58f80d780a23322033c0670e25031602c8026817305f465f40b7884a0034545406b80c201aa04fc05b02fe006c28f406b80d6140c7dd8e99021e085c04f83bd1dba3ffc0198031187207dc072809b000e33845dc853f143e016c552409b80023ffc1f0900b1f76165c77286a102820a3c151884701361a7a04fc06b07c2140c04f8cc51986332c1d7868b06f613541df80bf195a02e461c81ff199e1324834409f80d6140c04f8a0919aa33ac342868b09aa0de41df80bf196202e40e38cee813f01ac1aa83c3016e1e1c05f8007013e338466d8cdd0a7e0cfc2118f7e817f00047dd83bf1476036401840b7878601ac61c80b7076202fc0628c3900d602dc74c83b1049602fe77284d5017d031661c80b707620f0c28180b9077e001c05fcce103fa02c205cc0011d320f848058fbb0b2e00cc0188215021a151c83d8fed03ca3f6c0c2827e816f000474c82171f76043c66d868b09aa07ec16a83bf196e28ec018817f084203947ba81ec8167108c2488452816300348b1406b80d6153c003913919aa330c6718355076602cc66f80b1077a3b747ff8031177230e4072805b143e133c29980ff19b902ce0fe837f017d02c666d81fd0a7a0d540588c39016e1e1c6578cdd1d5a0de422d40b18766458a035c10722720efc7728033006207dc072806b198a33cc66a8cb10a82086c1a983af003e05fc7bb80e319d63b747ff8bbb018a30e2035c3bf0062039401981f7006e0d5403589fd13fe334c0588cc300aa05fc1d7837b003e1a540598edd1ffe2edc61c805b04de4084760842b0852133426086e08167334c1df8ccb016a02e461c8149199a404c21180d680d70efc01880e5006607dc059806b1dba3ffc61c811d0a8226b43668ec70da63b8438e812f1772050e00d80c4825f00040fb83af06f6007c389906307ce108421383fb091e118c2af83ab07be03145e1411d99c62f24077c01f018b09bc35b406b81660efc01880e5006607dc686821b083a13bc05b80c506f601aa062ccdb076202d2035c3bf00620314086806b135a1b34770803303ee086c20e85d10da615041d7801f15921c4c83184cd084a28540c140b7935a3b1c2a0835518721e1c077837b016d03be66d904d19b902de4d68ec70e3a086c20e85d1075e0fac1f38a150922285a059c355077e00c4072803303ee3b940598caf075e0dec05b8cb71dba3ffc5da8c3900b614cc16a84cf0d9e03bc65c40b78a820d5405a845b016d0456137810981da1ada083c68b19c103fe36780ef9f821ab469c40e3884a108c61c878719d902de05b8cb881bb3fcc253409b8002151c1df8a3b07c21a8404d839109ea065c30f8a430b29035e1938bb681730efc6698033006207dc07280b5016f1e1c61c40b58a82109416a8067031d02ce65f8ee51a4902c66688ee5195902be0ff84a6815310bc81c409f87620ecc689409b8002151c1f083bb0aaa188204cc613076615640858a8e812b18547d7409184be0984340408d80c22d5a045c6130ae502260778516810f09bc3b38190810b000403180a301ba0c8c0a2828b013e3f1413d808680e317ac881406d80020ca482b406580c2363200bcdcb182d005621182ce8003) (ReplayFast.packedGroup 6 0x5fc14f82d50d5e1aac7638ee103e60e24207405f812e017c7fa8b73009a36a206bc26f01b5025e04b8cf700bf025c02f804f1fea025c06b40f389760dda077c51d158a376206cc04f0009025e1df803101ca1d247a688e91fea025c82580d901de35646d48c7d010e300a077c0ef034234c2077c0f3022e037c0288b0b170a0e040774117803e0ebc49c8dbd01f60d8437f869d1d96115c62e86f717c503ee1c08db681e736440288b5681d301445ac40d98a8e2cf482583d901b210dc254825f0c720514759859502c20dbc24340d98a8e2cf41ec81290ac618540c2843f07e60f0204bc0231c1a3fd40118d9f00a22d92048c3fd0ead01d61e283c916d1008e7728022808334bc6d78dab01b2363a011c07506ce010401183850321020e14788470d3d01d603080419dca020c1aa8041077602447fa8fff006200cc76e80e503ee01d40108299052a03ec137801b052d02460418367000a013c02fcff50a710106041802302d23fd41a083bf006607dc0208b33168e2dd42c38b5480830a640bf805f009a36ac6c783b506fa131c760826f0081017e67c8cc719ae0ed475b404186fa103c37c870308d613b448483cf01e6007c010835501223aa43808ec703fe05fc07480410d0207241f6809700be08841698117146505a6041802306ce0f0c0028053009e3fd41a08b4b165a083c5a183b1093a3ff420740839dca020a092c2d50249051625483dd0a8e1b2431c8595037e24fc119414387fa0074244412583f603c418286fd0dc9020e04183bf1e9a1d24034411f8e021aec05740839fea020a08dc355007d033e37e8039019d020e011854f077e23a40188749006603940fb8082822b2cdc0438b0c81f734bc5ef803f18b1020e7a680fb00ea09d404180d381a62d0a041c0830762045408d811f16020fa4582411f8ef2021c597411b95ce0fa457541159ad62c440438af68107020c5ac40fb86aa0d9c01080fb00a201241d8811b06fe047c08a8c430462315208fcbdb174a2f2c16a87151f6d046e5f28da5022a3182024cbe3009200746c940fb86aa046c149811f1b5e2f7c62c837d01f5047e1aa8293076a047c1be86b5189203ec5e7411f9ad630240438c828237356c6d58c05010e31fa08cc3b10c2240ac81e4115807e093c3bc8d2a82130814137801b021103ee3bc803f1ab5021e0fc814280eb2ccc577827b00362ccc5a38b09022a2bba011cee51fea008c1b3854700ea0efc05f88e91ffe404c0a2803303ee021c00280531686083c5a58b4d03ea2ba2043c547077e051447480bf16662c745aa8b4716ee09fc5ba832f0b8a0ff413783b5010d01d62a383bf00ea0f8404d804500d2165c805907b02a23fb40f28fdb050901d603a80230a7101d603a8023077e1d240188f4d00d200cc07281f701f62bac5978b4302862c1207dc3bf006607dc01880e51e9a1d241bd80d301062c2c077c77915e1034e1648b0281072bcc59b80ef161901d601183bf0e923d34034818b16aa01d45ba405d817a1dc407d843b024a020a011cee51fea008a01fc01b02fe0b540ff822500b6092a011c02306ce013c00283bf0c9601441b3804f000a0efc3a4802106aa00fc7a68bdb1a56364c62a801b0e7900fe1df854f0ada0ebc1bd8367009e00143a4805100420f3c285835500623d3401980e503ee00fc00e804907fa1de47d58c430e021be4137817f0d761c0c760822d031a3bc41b6404998ba0934127403f80a22f82011cff502d20a640118cd7009a363a011c3bf006607dc01880e500420f3c28583550a8e007c145805d0202051414a826f0502293c5298dab198e36b40bf81190846171402481970e5e1cac34986bb0dd6008c01f818d03d60c2c181405d8a8e0d5401083bf051600cc0fb803101ca36a400f8021079e00dc1aa804d052e283c5058cf9187209c413683b502fe086421282d50dfa3ddc51981ed13c21b942a285430236047c36682ed060a1a0c1ee8d0300ba18e40698595050e13a40e281b2851700cc0fb803101ca3b747ff814f05160a5214ccd2f009a32ca145c01f04de0a2c14bc04d0d6e30e214acbdf009a2ef20b4cff500420d540b483bf0e92192c7a6829397d234fc00d829282d335641df803303ee1d247a680370c960bbc01083550a8e007c0b4826f052a0a641ee813708420a5a14cc01f00420d548938297844a31f214acdab0d6e31fa0b4c3bf006607dc3a480370c960bbc1b3854717be30145d482d5043205fc38f8a3313c21b940878c07060a0f7460781370c7212a439c8437090e12ec0b4841a851736b41458c588527378469f8be90e7a319a148c0f9066218447b281898dda0622145c42704490a267c086ed060906960a881a4850b151c09b81850bfe180c2b185230af9026e7a6815101350a060268cf680e7018c07d8072826304c4320419787fa0ed439486fb135612fc0cb860b01f2115203ac3bf07fa007401880e500d22ccc584826f00b601d47e3909080d30efc03481588317151c57783e1077e01a409b408783161cbc395860b0d761a6c0cb84bf010d09fe05f8aee837b06f40b9427d866a127c4b54129a22a04a20c2c43f030a0fdc00c41298b3210fc2c684e281b30ed4020406987c23a640228031045e03640868fc30252061400c83f700d109ee0fd8b4684eb0dec1bf8dee84cf0ec4248844e84cb)))) (q (q (ReplayFast.packedGroup 6 0x1f2020c3c503fa184c19f80b10ea22c14765805d008203e4575415180e204a406f81510306014c028800522a62c620c1c491069e014c07781a482a304a402880df050601c41e2818316ae048c8a981511a7a319410380b082a3054421183c506aa27c41aa81971a8241441678df2832f0de453881d88307108c14183c5069e065c0d98fb922a2085c1bc89b90e2e1b2c0c141b3869e240c0d9419788460f140cb8d3d1bb213140d9c8492031065e21183c506aa09d44f840df832e037a0d0c3811cc5065e094807103420144211800706a60a0c1e28197130229744f841978846001c1a98283078a065c83f41a18342037e00380df025106a6265853d1ef106860948071000e108c1e2805103422cd209dc13b0e5a3eaa094c1291bbd06962578990825338e4038800716e60f4c21183b706a604a20d0c4cb076e0d4c80c419b817a387c5834197898640620c9c4911cc9062629f82ca830707f4807800f200905064dc8f61008104a629f8f7f067d010e0218644824b0ff40948faa80e336d471d807100a22e0a038c0071bd901161f08fbb0066402c7ff8045028101ae0288b2880d32d7c0278ce280cf3d34038812300d2008c0338de31ca6391464083b5224e184407886b31dca301c6ae83fd02be280c22a406780d2008c033833100d60ebc0c18125192a1acc7728c1d1ae603b413781f9036d049603583af0306086c0928c8c83070cc473d8ca10d663b9424d861101e210946138d810312114a035cc6d0d663b945f781091a89019e03480671fea36fa033c02300e201a40c1849b0c22008c03583c7006e15043598ee5032207fc0c98c5f01e2109416a806683273b947e48211122e249c0b78ee9121a0964483908f05be24020c1d08b1c02060c6fb8c6d0762184421280f108a63a54393419184c634d2035c0611b9101a6034806b0c5e19340118331047e086c0d090cb12e617ac11f821b083224d2035cf4d00d501ee893842718fd01ae035835300f601a403880611b56048c35983b518b22f7c135819080d701ec035807080f73d3403d418d86f6367a03dc069092e18bc3268023095a064c4ce832d1e0e190c2184069831a01ec0388023032e066c7a683af00460efc09186b3040a00c407281a5176601a461041a5875e0a44733419b82461acc638810917e5065e0cb8f4d075e3b946bc812318a20b5407881fb0511065e7728d4680f701ec030807080f7008c6dd40719fea01ec0388f4d077e36b40118e5316ee391410e81250c963202038c07b1fea065c0cd862f02c6193401183310342432c0388972834324d4303892a8337065c03d8ff51b1e3d347728d2f06a62d1c6d583b50315065e03d8ff50046379c6d88ee51ac63d3401183bf1c960ed41488749181901ee7a6807b1fea008c0cb819b03422e34474821b024a2c3a0d0c0510337008c7fa8ee500f6065c6ca8d351b7e2d341a983af11d2162c0c241979b9201445cc407b9e9a01ec1e28497077e3b940cb80510e92066c1a983af03420054579803111d2039408a41a18c5e2cdc3308a3d0f09066e5ac8b2f15d60ec4148419780f6125c1df8ff503362d0c5a58353075e18443a4819715d1066e03d8ee51fea066c2a08223035203420cdc497077e34cc69583b106a61d245e58611032f15041fe846e80f73d3424b83bf1dca3fd4011807b032e2e4c59f83b10e920a4457d4197892e014403dc3bf1b3637145a888e90e92318c03d8be683272674303896a8323016c267418d804639020c5c423030b0f540bf8541044607fc7bb41838936125c6fb4035806a009a0bdc3b9033502c61dc80b082e30ee48b1412f840204ba044c01d011105a61d78182820f0804083415982a21afa03ac3c300e9055e0fc83ea828b07ec35b408b8772022a094c3b90a3500260fe800881cf07fc073411986a6135a08bc3b108ad043e1008a2a81df26542cf40db9b8e28ba022c045108e00040c9802680fb03bc5628dd0806b02ec01a908d1d55008e7728022802701f4009401987ea006205fc17513ee05ea04dc09b11f614444a082e712a102ce44c84dd1e95026e19682e111f5020e6de849b1b6501a616a828880cb3cb4248815680bf03e40a14041876202ca011c02300be018403283bf013600cc188806903ee036c6ac83e120163a64117806103220de40208ddf1c72071c71e4041862201846978a551fda05fc0e1804080d701846c7406580be01841f080370046153c0088065077e02fc04d80311f763a6480580db02b201a4082822f00d60dd40418fed22da3f741628479090241246b38d31196a09f46b8406b80d6014c69640658a9e004402f806107c2008c1df80bf013600c40198fbb1d32402c0ac806901ca07dc087822f0e92036c0c8837900ca0ebc08b811906ea3fb411c81c306ee13a409480531a1104a600f83af20e5046601b805300d5045e0308db7003e018420787010df21aec754811706ea3fb40e1847e822f36845438c5680cb01841df809b00d21d2466c805300c9036e74c822f00c2026c03483e1201602fc1df854720f63fb40d288eb0509019603080651b1a412c6cb4065877e00cc03080bf013600c407281f700d21d2466c8e99045e085c7dd810f02b20f84805854f0022142c0c8837900ca0dd47f6808318aa364c0f382cd058a45b41c6842108d205c408c8dbc812f) (q (ReplayFast.packedGroup 6 0x2bac0848b2e818329740698091022a2bca048c3af0285012603c83bf006607dc011800b0e9200542a780111dca23a47a68049012a01641bc8091075e01440608dc11b8a0b5c12740c1875e2f843bc8dbb18c20b5c621404980f20efc01981f70e923b9447480230a9e3d3400a818b009202460288d9080930d4c1d7805102ea00840248be10ef2060c7d58c75188501e600584a91f8604640488b5700f240ec1eb838313a20dcc8a0812c80f304647a680150506002c7e18a5d095201e40948f4d02862e02048c1191e9a002c09480151f86024402c83790256055c5a180c11695055e5ab828302862e445c786d115e5050e585808915e1024608c8f4d001604a400a8fc3070a02442028b5717021d344bb4119801612a408c903b07ae45040a18156825b04b40ec4157829a36447a6814d023236cc060c00b025201641bc8fc31b7241fc5f084c3024901661eb9141207612a41b980290056030405d81b903ce0164799863d2091046600a8f4d001604a414184a900f2062c0288175127236441e484a9031e1c140ab8db3030636e462d8be10a7a04620c7c6fb11ce2f820c5c05101bd024613a809083072f9c3bc8c6282eb36346d08c5701122f720abc46b075224220a6c051002902561eb9141095202520a2c381170902465a9838116d500566d4800b002a0efc772874911d2008c7a68fc31c72011620281fb046e021c022809100b642bc0c140919612321c10e892c80330dc484e8018808b2ea45778be9181a0ed41ea8044802b002c00a8de9028a303c7a68e4d1cbe189c30980f9029a3224212877901220de426584c31aca3ab472d414d981e3d347268de901fa101445141459e9a393472f9033020a3224313861301e222f200ac00b1e9a38e40948fc3025600520a1c38313a207641b9812d8c7a0cf4293867c802b09ac043812d1bca2d5463383b90c26109422a872f1d8e0052096c3b51806007471f861318fa10943bc805b08aa0de439580290d363e12095c4a901fa192c09390590c0a070203cc0fd0c9610e40938079089904a62548749017a04143848f4502ea00bc013812b042902561c18f3506e6105420984f709fa3ccc04a814c810f300c1fe8dde80f302944f5401583a61da2005c0090a9e008c1df88e91dca00c43a48f4d006607dc03c800b025a3ee400a8087025236445a5824f1b7e371462e8353075e109c0c24087986a021c5f14015876200546c883531b7636d4698818b169104b611b87471c2205841564087831e308200ac3b1016e021c1e3804518d2312c6468353002902de1d8912118322eac022c541043602dc857400b80f200241df803303ee00c40728f4d0e9223a4011854f001601141278dbf1b8a2f8c62e8427025901166c880df028601145f083b1016a317c03d8c548287366c5f38dc900f6369a043cd6f0212324a005c00900461c4403c83bf006607dc01880e51e9a1d2477288e9010e002c0c78129991604246b3400b8762002c1aa80b50252050c0a28d4080170ec46e9815706a6002a094c3b10251063e5f68c1d17a62eb41a983af03a9002e2a0821b059e3ddc6a88c470016133a0abc425084631e20a2c01518d9050e03d89f313de055c6264129816a26ec4df8ba702ae2e8a043c1291832021c71041299bfa35e46108c9b003a04a2043c08706f601ec3bc8ca0810f351c0438c70825309bc0a2407b8922108c1bd814280f300241df803101ca3d343a48ee511d2008c0948db11b5a34bc62c8bdf036a01ec03c4183981a321c0848d628253390471c8c0318fa027602d90ae808b368c5ee8da1013a315a004c009008a36e2001c491084612240018a568083013c0204045801204a400480451b5205446644159809e2d0a0a8c04f169104a60038d9080e300140278538808b01c40048da91e9a04a40a88045130236cc6c88423078a36dc261853f06bd01167a68db302a201147a6815907062c1c202893912ed056630981591b2e34ac26286e9137105663098bff1a6105467a68379160e24e407d8981209636cc30982670e5e1cac2458ee102a234ac0cf8d9a82a30d9469840fb81f63642094cf4d1b6604a406f819b1b2204ec5f0412981be3d346d98d9108a234c206fc18d1b2101167a681f7041600bc699810501fa12441394041800e2d22004c0090082037c09483bd1e9a014c0288fff000a2c641ed8045036104a68b2804081bf377c004c0df0012001c0208f4d0251037e004804100e2014c1d783c506a63d341de8fff006230e403ec0e504910026003800916f601f406f400980fa010403883b7000e0d4c0048b1d1dba3ffc5778b091fa6109c357848b21fa45147f383cb16fa0d048258b6280130edc0268fff18720ef401880e5001101f67a68041808201f46f8412980a610b203ec07d000e0104074c051170d037e0268cfe80fb38fc020c0710252037c020807d00a6336a03eca7505060f140288b59024631ac213807d1a8603a40ac8dd51bfa063c299407d83fa14fc0a883551baa454c03e81071bf105460bf8f77059e085c74c8dfc81d30fbc074407d842e3ee443a404181be04a403884910082014c0288005163245442578379107a0622020c15102520144038842301be0a0c1e2804107de01f475683791372374c38b8355201d01f621183c500fa26e438b8f21201e0e4c1a4407d84ea) (ReplayFast.packedGroup 6 0x74079401b877a00cc0fb814f0a763ffc01880e51db63b740308069009e2cbc0a48b0515d60b5402d801b02fe07cc36686cf0d361ab4037814b019501a60028caf16322ee461c8a1f2096006c137817f019e03bc61b40159e9a01a400a80a7000e02b4035c05300d502b6669804f035d029e67180531b3500568b280a7000e0ef476e803303ee00540298051000a260410d8341028a3d6200ac071130200541a08e59003a2edc0278ae8814f0ef42178fff014e0f5c0ae8137046e1d542238929143e014c0ac40a7800a014c027815d168501a60308f4d015a0f5c7ff8edd077a3b8c0198edb003207dc1bc80eb00d2029c02780b881d701840758dc70efe057c344801d176903ae0758119163103ae0278cdf020e32ba056c4351e9a001403080ad1ffe3b7408d80eb02560dec0b140eb877a00cc0fb81e300c205347b7804f01d505361bd804f0d12072a08dc11b009e2d7a08dc11b029a013c5a9414d804204660a68b2e815b00140308fff1dba0ef401981f702ae04640568163809e029a08ccdc700c2057c1bd83810231057e4e0874f1dc20ecc1b18689009e0074114415780c2013c5978b5f029b2bac0738b048237013c5a98b2f15d6046c5824149a10a2cba0a1c23f0192076c5508fa0827b06048678e13211900d60ed823f019200d43be410385364312057c1e31dae0d142c884a915863e8a048c0051f86002c09e8f4d1ace02bc0a181e301223ad41008379043e040c6ea8c6b06aa008401f8f1517d9050e0058df90402389c5ff860f0c16084c73f40af9e9a134c26283b31baa0d541e1820b014205fc3a5874f1da2405c35c9061084202bc16882d517da3e24635413d800a3d346b3820b1bd604cc34481dc82670dec70c412d84de250a095c04f16dd033e7548ed1019d00e616a82030a7e1b2c354803903e104a66988be11b6a04d462d411996d635ac5fe80d121da02ba083c223020d042e0c98e6a815310bc1ee81cf094a02a43778639082a104c09e854b0215045629e83af06a61094803874b0e4e451c2a9410b863a19ea042c101202600bc1ce80848213080c68b40fb81f62be2079cbc702fa2ed2053c1e9173d023e29f808e80030f6c3a3916d014e03cc00040fb82fa2b9a075c17d166102c60588c4a81c703f40bb40df98aa04d45ed40d581421af405740d3809e3442063c3db0e8e3ee4708900b026603540d640b5816a316a047c0eb084a080c04740c181ee03c461c40bf987e0f6c1ba8235051a06fc1bb8f0d029102de309820b0745028e3a5819e8133184c07c820b0091023e047817a812b2cc41e180b0801b10942a0815f03fe3b1c0068698812303f41ee81270872113482c8605006212341cf857d09f20292047c2d50e61021e10180b08107080c1e480b0808706ac0218026807b184c1da84cb06ca00f43808395226100f61da803d06c901e61ef83bf0f0e40240238031047a08d4673802703760472033c01d0a7e080c233405d95e200460088faa808b184c6e3891e80231c04245833e80173d34008800b00ce3f0c02280230c9a0efc4748ee500621d2411b8939080a0174041892d130605b40b2802911aa0de401c80d280bb363c6d88b471b5631646978353076a10940c240459e9a002c022801100ce3f0c01183bf11d21d2401981f700a22d5c202805117122e0411b80b707fa086c49640459e9a002c022801100ce3f0c01183bf0e9208dc0b18405012624b2022c0451dca0042022c0110046002c0338fc31e9a0efc4748749008a392a02ac49b1cc901261d9809902160e5481583e6802301246dc80490022364200ac3791d5a03ea008c015001601247a682830c9a1a2c008862700aa260407d8db3169219347a680830792038c1f340599e420cfa02acf4d001619343078083030e051c0c6897f070a142c0ef88f7039a1b1c34b805507920f9c38b8f21067e36ca008c68b00922d2400a83c9002a0124005864d1e9a020c14186270c1e266c00884ad00b20de406f904b07ae059c25b89a480b30f9c38b86fb1d9234c2024c00b002a01247a6805d00a22d747e1805880bb1a2c02480e90029012600a800b1e9a0124028805c80b3193402c40499e9a002c32680490c4e0054345800b0c9a0144307807903fa01443078981028a249c5c284c31eb22694120819d11ed01e652e897f070a077c47b8241048e24cc4b8831b1e05012600a800b00a201247a6805d8c9a2d5c7e18059892612b432686c10c4e266a024cf4d05061a2c02882090092016402e904b166a1a245c4405d821218345ff8b3480b30de40a28b0720962cd45c08af103522e22024cb651702126c59a83b307860dec7fe90ee802b36a471f8f4d001601246f08015080a021c02c40159e9a01246f0800b0c1a1d2405e839d002901260058f4d0092101404980598c9a189c307898a8093041401781f7017a1d240058f4d0c9a189c58383310c1e22f41bc897117fe356402e808f0b360b744b382e9129e09dc15e85a3227e031c05f4015820a37843268627066222f44b880f118ce3d241ae80a28023371c1a789a48017002c7e18011171600440a68dbc80233d3400a800b1f8601e42a783bf11d23b9400887490092030404a805906f2034c5ab83af012204265c786b5166d03060248079077e00c407287491dca23a40058f4d002a3f0c0608b43160a))) (q (q (ReplayFast.packedGroup 6 0xf141c0807d092200e4020804480fb0f141c08bd3178212640204073878a0d4c1d983bd1ffe3b74018807d04b501c602c823f09a606440278cb880df2e340278d0e80bb2bd40278bc280b30ecc7a68059078a01740378f9904ba43fc75780e506f20d4c0388c1f02e22eba038c353027608ec64b853f02423e92037cd6b00de2c1c1bc817c80df35ac037806d182901be7a681a102f901b610583fd01f200f202ec0591e9a01747cc825d21fe03941c083c506a60ecc01c806704922eb202ec4c3069e017402c8f4d00da0e041e28c11092201045e8406d870204ec2698d6680b33d341d980591cee01b412e90ff1d5e32746118379011101b67a68e770c260ecc6e38d6b02fa03741bc8b071845016602c8f99041a076c3bd816b0a7e455c101825308ce1d2c10b918080b30d3c26183811e9a016402ec0bd1e2a04144bd81e104a205cc039896d1e4622c4171895c80b301645ea845118390166092817d1ae5010e1f387171e42455a020c3b3129100be020823f005d01060088009016e01040218f99041a1dec024c16b0ef900e6309814080370ecc1f3871700362d6401c8c6a808737b46f580590e2e01bc4dc40419b223d3405b4015800e0052009d153000900460088013000e00540298040802b00a400586e68027004400a8013005f014c0058cd88027002c0098f3d005e2d0c3c38c55011e330a017c00b009e330a014c00b1991006630980f70091004e0058cdb00a6364a008c0150086006476d839d073208347cc80290022009c0098eaf06f22604122800500c2184c22c8080802300a41068071002215d403f40119d5e0de40088061009e0172008ceaf06f200445df402980522604013802f0009004e2ba8012805f018403640279db60e641068f9903b6097487f877b004e05b47a2402980e206847cc806100fe0404017804f047600a4579402f9a222f04014c4c3003a14fc084401980323b8c0218061002a00a4002802f048a028421e804f0b9901b60278b80805f3b8c0998061009e087a014c019008601b40148ee3011605f430981e3047e03241bc85f10a6e110c07881151c3900a6771802906f63532014cee301160184014897b03ee00bc04a81a2805f0f240584029813200a4017872b1dc23eac5e840298c26024401480f9070d00be0f1802f205a039408b8d70812307dc058408b824e07bc0528f2880db051c00c8ee3012100a61148083174500660218015003200a4034cdc700d2026c2ba806d08a20f941c0808b191d028602781ca8137184c03081f700da026c24e80f7143a013c0a2409b82fa0e04684406d8396013c65a406980c201a401780e500da082c01e819507fa02060278af080db371c6b5838100d901a630981f700d2020424e80f7143a00f41c08946810306541b2803d0e0203e424580a1178901a66e38d6b07020202022c0f7176900a60d0817d004b09840278cb68033010c00a802500d210141a78dc7005200bc01980fd07320e7404d91411eb6009c13c8019095205bc31389110089026e6e38ac5070a25d4228809987fa2f42014c06903ee00a2034cb0700d20e12014cdc701320de41c08029182a35ac05580f901ad02666e38081889601b60928bd0804b051c021801501223d6c034827907ae45041a78dc7010200bc01980fd073a009c00c84a902de189c48888ff12160bdc48f401983ae0f5c8a0823f019201b40128eab02620062036c3d7228208fc064907102f2121419c84150ec9009e1ce8f5b004e02ec0b6816b02c2094c0e0848507ea01b2040c1f7010101a61eb9141047e032403440818342371c29f817d0332345a021c015008637ac04c80b68027076c11f80c900c2073c08680ff0026096412a831b0ef604740aa8081030202ca04ccf9901ca08340ed902d1d5e0de404c801b8c26006a04cc49b1be901fe1068f991d5e0e143bd8edb0732450403881db047e032408680ff00fe004c08e80810972423405984df0eb6162416e809b06760c7418f84b3038101c676d8399041a3e640ed823f019243fc757838522821dec0b6816b02c204f47d0825306520702021c04300e202dc30980af1a82082c75a8379013201245f580f1206631a2057c23f0192126c0468d411bea02bc0978df280e3010c7718061002a2d64027809080df0de458380708087010c03780b799b2013c046406f847e032403783d7228201a4038c3b31a82036c5f5861301b901be1a78061070a2c1c016806f00e214746f7407180e20ecc1f387171e4202e45f880b7179902e604c8d4080e30f0c1e48b5280df0f946a080db025a2faa021c23f0192018400a8a7516b2160c6fc804f19b6010c034c0bd020a41c40de40439a8603545f6401b8406012200acf4d002a006c1de814f0a763b7401981f7042a010c003807120960d04233801d00d22b940298ae880d3013c0288bb68097014c0a84043877a00c4072803303ee3b747ff814f0a7610bc28183b300d2330c5028051143e2c6409c804b1f763a642cb88eb008633940628fdb02a61294571406980a6013c5ed8c5516860b5402d8256803700547a683bd1ffe3b7476d814f006614ec0fb801b00d2013c030823f00de02b482586dc815b018452e817d039501be1c08467003a03ea034c14f0a76018428183b3000a412c0548dc700d235ac5e28d230c1e0372034c38108ce) (ReplayFast.packedGroup 6 0x1600a8005001d0056028800f801e005c1db802d21fe1d247a68013073a002430984cb002a043c02082d11f11005e016801b076e0d4c00780371dba002402580430082109487e82030075005616a810e801f008c013800b002a003c017802500a6004a007c015004a003c00e80011fc2002401c8f9901ca08340ed823f0192095411580350056013c00d83791ff600a200ac02506a6003c21a8013002a3ffc010803e801f005c013904b06ce01140178013004a0ffc1db800f0052014c01b8f4d077a3ffc05480dd0c1e0062007c3b7001e014e0368008801f3ffc0078040802f005c005c00b005a0146026801a802f014c220904b03b6014400d802f080a005c012802701ea130c00e83fd041a26ac3bd86ff01561a741b580570c26080c25c875b1229014e21a8008807b000401e405187b2450410681db130a050a007c2d5084e080c1e9805b01da3c741cb86af001e28fa027c1df07ba3b6c106825904aa0e741cf82271f2e0a9416386391d7609a404f404b80c6040404284391f320c8c07082d90b12166c7c3840080933fd403c403d841600f2023c0031ffe3b74020802501ce004a001c003001100fe01f804080030004049404580020c42021c001136d01060008c7c8073000454e402f800238fa016c0011b5100a60008e3a804f00046ef40258002300a00fc0011c81006e0008cf6803300047214017800238f200ac0011c19004e0008d58802300045b94009800238e2002c23f0015000e0008f4d19ed000600a80530002000c011802d00c236ea000c0010022018400580090026454c002805300060efc01880e5006607dc030800b004601e40009153075e367c6d98db5016a01ec8098be080270044030800b0002004c0298d9080130044030800b0006008c00a800909aa3b747ff815d00a604a2004c0150022018400c80530016002401381a6802b0044030800b000200141c1800300460332008c0090022051c00a85388023002400a800b163d00060048003004600040088b9d00c2002c6e680531a4100460008011003e005c00d805300c2002c0018023144200141ed83bf006201e406381b08037018400583810006008c00d8dc5077e1354019803100f234ec0fb8dc9012e07d40e84017803e005c02980610049005e00f806100220e041d780010006008c26a8edd1a76005c5f384c7023d007e00080090006008c7fa800b00d62d42008c0010012000c0118b5f00c2002c05340018022014c008823f0002002c0028003004600a41ed801e8053002458f400180320044000823f004b002c00283db0006008c7dc900b02ba02fa000c001075e004411f800b00122c940a286b5162d00060128011047e014c00580090006008c0028a05163201e41df80190002031c0184025802208fc029800b0012000c011800516320f6c0ae8fff036100460018ee5004a00540178029028e00240018023005a01e436e8d311b6600446da402f803200b40018025002a051c011815d1dba3ffc094402d802a00245a44029802a3642013c0091686000c011815d1dba3ffc06f8d94804b0054014401f80f2011c80580be8037000c011800b19a5006677280028013013c00440179a76103c6e64011875e0e0400840159fea000a008cf25137100260018ff500a200a2001c00900221a2c07480030012013c2d44003803600540048d0b1d5e0de487f825d1db60ef47cc80e500220ebc0048017004e042c00c801f04862ec40018c24803f022402f84230221005600a801b8012002c668401580220ebc00480191a1616a46b683c9003e005401283e700361c5c60b86fb02d22b547384025802200241c088fd1dc639c200dc3af1401005622080110012123c085805507ca39d41a280e319221de400a8c16803300246858f4d1cc9005605e838e802337c4004c011001200540088019005a009401780611dc601d401c8ee3000a006c1d9842306a601da01ccedb077a0992012c015005a08340128f9880373b6c1de8ee300c22d64248801b000a018476d83bd16b2108c5a98355076601da00dc0611db60ef47cc80e504ba3abc1bc801a805f01845c1402d802a006477180ad0119006600a8ee301b200647cc820d002a00960248f968033004400a8ee30032009406c8ee31e9a00b46a6802f1dc6078c0368f1517f100be771813302f900b61bd817d03c600b41fc8f1517a100b67a68d66804b00647718e1b02fa35a200cc0191bda013c77180051dc6374c7a6823f01920d545388deb1be6110c1bc818880333b8c6f680d91dc63d346e9853d076635046f590e701450056008802f0d1600640258011005e005400cc68b00b200640168025078a3b6c1de8f9901ca0d4c1d98eaf06f200e402280850082013c11d8171162100e609d8042805b1a2c02c8019069e00e4016805d009e01a411d405d80d23442022cbc5009e2bda021c0d3047500b61e2835307660ef47ff8edd006204fc072802d04922eba016c3c51ad6371c1a983b304de01040be8379005a23240278113162101061248c388073006402c868b004b34640278b9680330164345802500323b6c1de83c507020ecc032804280333b6c1de838100720174042806f00821274101801880832c8c0418c388073130c1c0812500dd009603883c507020164345806700e601140428065008200940608038808b)) (q (ReplayFast.packedGroup 3 0x9740204001803603dc00c800b002e00142208037004a009c202800104463fd40178613007a080c009820d1d5e23e41bc8f9102061164061815b10c1006600f802f0016008401883ad1f32005c30980190e963b4400e4021802e040400f83d5005e021c02040198a7a004c00c8026803f3fd4005401d81a2004a00cc20b10c9005e002801e802b00440308015000f001c01340159dca005400f80131e9a3b740ae8fff0052010409a8024802b3b94009801f002a00241df802d004e0d4c1da8033009207dc01483d1084634da00ac009005a048c3598041013a0092007c01b0012013421a802c800b009c0028023005d) (ReplayFast.packedGroup 2 0x80610006008c003400180020042001c0150003000400480030002005c00780468007051c0018001802e0f5400580010026009c1da80051f9203f40068040800b00140174013800a004c772802e800b184c0138005002e3e540094005802e0f5404380010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24637 : (runProg 6 (evenMask 217) (s24637,get4 s24637 0) p24637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h56 h66 h67 h68 h70 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s24637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4468,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1102 21),Z6304,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2150,Z7264,Z2150,Z2150⟩,⟨(R u121 Z3138 121),(R Z7761 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z498,Z5083,Z498,Z498⟩,⟨(R u27 Z1364 27),(R Z6562 u98 98),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2424,(R Z7372 u104 104),Z2424,Z2424⟩,⟨Z3317,Z7840,Z3317,Z3317⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z5439 u56 56) u120 120),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u30 Z1520 30),Z7054,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2641,(R Z7466 u104 104),Z2641,Z2641⟩,Z3639⟩,⟨⟨(R u65 Z859 65),Z5797,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1830,(R (R Z7152 u44 44) u108 108),Z1830,Z1830⟩,⟨(R Z2856 u120 120),Z7559,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4572,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),Z6344,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2276,Z7281,Z2276,Z2276⟩,⟨Z3201,(R (R Z7780 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z548 91),Z5162,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R Z6608 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2458 u44 44),Z7390,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3425⟩,⟨⟨Z739,(R (R Z5499 u56 56) u120 120),Z739,Z739⟩,⟨(R u91 Z1590 91),Z7076,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2676,Z7484,Z2676,Z2676⟩,Z3713⟩,⟨⟨Z927,(R (R Z5853 u56 56) u120 120),Z927,Z927⟩,⟨(R u101 Z1894 101),Z7171,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2943 121),Z7654,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4144⟩⟩,⟨⟨⟨Z346,Z4664,Z346,Z346⟩,⟨(R u8 Z1207 8),Z6390,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2329,Z7306,Z2329,Z2329⟩,⟨Z3257,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u68 Z608 68),Z5190,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1423 91),(R (R Z6648 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2551,Z7410,Z2551,Z2551⟩,Z3508⟩,⟨⟨Z773,Z5606,Z773,Z773⟩,⟨Z1650,Z7094,Z1650,Z1650⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3784⟩,⟨⟨(R Z985 u67 67),Z6174,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨Z1958,Z7196,Z1958,Z1958⟩,⟨(R u121 Z2978 121),Z7674,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4957,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6478,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2374,Z7339,Z2374,Z2374⟩,⟨(R Z3288 u56 56),(R (R Z7818 u44 44) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z669 u69 69),Z5357,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u30 Z1502 30),Z6706,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2590 u98 98),(R Z7450 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3574⟩,⟨⟨Z804,(R (R Z5698 u56 56) u120 120),Z804,Z804⟩,⟨Z1734,(R Z7136 u98 98),Z1734,Z1734⟩,⟨Z2797,(R Z7543 u104 104),Z2797,Z2797⟩,Z3833⟩,⟨⟨(R u68 Z1032 68),Z6246,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z2000 101),(R (R Z7231 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z3074,(R (R Z7742 u98 98) u104 104),Z3074,Z3074⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4500 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u30 Z1110 30),Z6316,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2168 u98 98),(R Z7268 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3155,(R Z7765 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R Z507 u66 66),Z5109,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1378 91),(R (R Z6574 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2432,(R Z7376 u104 104),Z2432,Z2432⟩,⟨Z3326,Z7849,Z3326,Z3326⟩⟩,⟨⟨(R u70 Z712 70),Z5452,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u27 Z1554 27),(R Z7060 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2646,(R (R Z7470 u44 44) u108 108),Z2646,Z2646⟩,Z3661⟩,⟨⟨Z894,Z5805,Z894,Z894⟩,⟨(R u37 Z1876 37),(R (R Z7156 u44 44) u108 108),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u121 Z2931 121),Z7565,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4056⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z4596,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨Z1182,Z6366,Z1182,Z1182⟩,⟨(R u37 Z2294 37),Z7288,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3209 u94 94),Z7784,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z560 u67 67),(R (R Z5174 u56 56) u120 120),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u27 Z1395 27),(R Z6618 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2471,Z7395,Z2471,Z2471⟩,Z3443⟩,⟨⟨Z755,(R (R Z5528 u56 56) u120 120),Z755,Z755⟩,⟨(R u91 Z1597 91),Z7080,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2683,Z7488,Z2683,Z2683⟩,Z3743⟩,⟨⟨(R Z935 u66 66),(R (R Z5863 u56 56) u120 120),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1901 101),(R Z7180 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2948 57),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4164⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4679 u56 56) u120 120),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1223 u56 56),(R Z6454 u98 98),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2341,(R Z7312 u104 104),Z2341,Z2341⟩,⟨Z3262,(R Z7805 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z628,Z5241,Z628,Z628⟩,⟨(R u91 Z1427 91),Z6660,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2558,(R (R Z7427 u44 44) u108 108),Z2558,Z2558⟩,Z3517⟩,⟨⟨(R u8 Z779 8),(R (R Z5634 u56 56) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1654 u94 94),(R (R Z7111 u44 44) u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u101 Z2734 101),(R Z7530 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3799⟩,⟨⟨Z1004,(R Z6202 u104 104),Z1004,Z1004⟩,⟨(R u37 Z1962 37),Z7200,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2982 121),Z7680,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4268⟩⟩,⟨⟨⟨Z455,Z5061,Z455,Z455⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6534 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2379,(R (R (R Z7355 u44 44) u98 98) u108 108),Z2379,Z2379⟩,⟨Z3296,(R (R Z7822 u44 44) u108 108),Z3296,Z3296⟩⟩,⟨⟨(R u30 Z674 30),Z5383,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u30 Z1506 30),Z7041,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2594,(R (R Z7454 u44 44) u108 108),Z2594,Z2594⟩,Z3602⟩,⟨⟨Z813,Z5705,Z813,Z813⟩,⟨Z1786,Z7140,Z1786,Z1786⟩,⟨(R Z2803 u120 120),(R (R Z7547 u44 44) u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3854⟩,⟨⟨(R u21 Z1044 21),(R Z6262 u104 104),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2067 57),(R (R Z7249 u98 98) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3096,(R (R Z7747 u98 98) u104 104),Z3096,Z3096⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4520,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1137 70),(R Z6320 u104 104),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2193 u44 44),(R (R Z7272 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u30 Z3174 30),(R Z7771 u104 104),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z512,Z5132,Z512,Z512⟩,⟨(R u91 Z1382 91),Z6584,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2437,(R (R Z7380 u44 44) u108 108),Z2437,Z2437⟩,Z3341⟩,⟨⟨Z726,Z5467,Z726,Z726⟩,⟨(R u27 Z1565 27),Z7064,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2651,Z7475,Z2651,Z2651⟩,Z3668⟩,⟨⟨Z908,(R (R Z5839 u56 56) u120 120),Z908,Z908⟩,⟨(R u37 Z1882 37),Z7160,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2935 121),(R (R (R Z7645 u44 44) u98 98) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4080⟩⟩,⟨⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),Z4620,(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72)⟩,⟨Z1194,(R (R Z6374 u44 44) u108 108),Z1194,Z1194⟩,⟨(R u101 Z2307 101),Z7295,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3233,Z7789,Z3233,Z3233⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5179 u56 56) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1399 27),(R Z6628 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7402,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3449⟩,⟨⟨Z760,Z5574,Z760,Z760⟩,⟨(R u30 Z1621 30),Z7086,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2693,(R (R Z7505 u44 44) u108 108),Z2693,Z2693⟩,Z3749⟩,⟨⟨(R u27 Z954 27),Z6134,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1907 37),Z7185,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u57 Z2953 57),(R Z7665 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4188⟩⟩,⟨⟨⟨(R u8 Z363 8),(R (R Z4696 u56 56) u120 120),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1238,(R Z6462 u104 104),Z1238,Z1238⟩,⟨Z2351,Z7318,Z2351,Z2351⟩,⟨Z3267,(R Z7809 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R Z643 u5 5),Z5272,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1447,Z6670,Z1447,Z1447⟩,⟨Z2564,Z7431,Z2564,Z2564⟩,Z3524⟩,⟨⟨(R u8 Z786 8),Z5661,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1659,Z7116,Z1659,Z1659⟩,⟨Z2771,Z7534,Z2771,Z2771⟩,Z3814⟩,⟨⟨(R Z1014 u4 4),Z6216,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1972 37),(R (R Z7208 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7733 u98 98) u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4288⟩⟩,⟨⟨⟨Z481,Z5070,Z481,Z481⟩,⟨(R u30 Z1325 30),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2388,(R Z7360 u98 98),Z2388,Z2388⟩,⟨Z3303,(R (R Z7827 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R u30 Z681 30),(R (R Z5404 u56 56) u120 120),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1510 30),(R (R Z7046 u44 44) u108 108),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2616,Z7458,Z2616,Z2616⟩,Z3614⟩,⟨⟨Z822,(R (R Z5748 u56 56) u120 120),Z822,Z822⟩,⟨(R Z1813 u67 67),Z7144,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R Z2829 u56 56),(R (R Z7551 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3861⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6274,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2096 121),(R Z7253 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3102 u108 108),(R (R (R Z7751 u44 44) u98 98) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4544,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u21 Z1151 21),Z6332,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2219 u108 108),(R (R Z7276 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3192,(R (R Z7776 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u27 Z531 27),Z5146,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z6594,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2444,Z7385,Z2444,Z2444⟩,Z3403⟩,⟨⟨Z733,Z5494,Z733,Z733⟩,⟨(R u91 Z1580 91),(R Z7072 u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2662,Z7479,Z2662,Z2662⟩,Z3691⟩,⟨⟨Z918,(R (R Z5847 u56 56) u120 120),Z918,Z918⟩,⟨(R u101 Z1889 101),Z7165,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2939 121),(R Z7649 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4112⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4648,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1198 u85 85),Z6382,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z7300 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3245,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z593 68),Z5184,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1403 27),(R (R Z6636 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2523 121),Z7406,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3491⟩,⟨⟨Z768,Z5589,Z768,Z768⟩,⟨Z1640,Z7090,Z1640,Z1640⟩,⟨(R Z2699 u120 120),Z7509,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3763⟩,⟨⟨(R u91 Z971 91),Z6158,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1913 37),(R Z7192 u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 Z2974 121),(R (R Z7670 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z4720 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6470,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2361,(R Z7335 u104 104),Z2361,Z2361⟩,⟨Z3274,(R Z7813 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z648,(R (R Z5299 u56 56) u120 120),Z648,Z648⟩,⟨(R (R Z1495 u85 85) u94 94),Z6682,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2578,(R (R (R Z7446 u44 44) u98 98) u108 108),Z2578,Z2578⟩,Z3564⟩,⟨⟨(R u8 Z794 8),Z5691,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7131 u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2777 u56 56),(R (R (R Z7539 u44 44) u104 104) u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3821⟩,⟨⟨(R u68 Z1025 68),Z6226,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1996 101),Z7214,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7737 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4320⟩⟩,⟨⟨⟨Z486,Z5076,Z486,Z486⟩,⟨(R Z1354 u94 94),(R Z6554 u98 98),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2412,Z7365,Z2412,Z2412⟩,⟨(R Z3312 u120 120),Z7834,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u30 Z690 30),Z5422,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1515 30),Z7050,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2626,(R Z7462 u104 104),Z2626,Z2626⟩,Z3632⟩,⟨⟨(R Z828 u72 72),(R (R Z5775 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1818,(R Z7148 u104 104),Z1818,Z1818⟩,⟨Z2850,Z7555,Z2850,Z2850⟩,Z3866⟩,⟨⟨(R u21 Z1096 21),Z6286,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2112,(R (R Z7258 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u57 Z3117 57),(R Z7755 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4444⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4472,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 (R u21 Z1104 21) 30),(R Z6310 u98 98),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z7265 u44 44) u104 104) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z3143 121),(R Z7762 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z501,(R (R Z5084 u56 56) u120 120),Z501,Z501⟩,⟨(R u27 Z1365 27),(R Z6564 u98 98),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2429,(R Z7373 u104 104),Z2429,Z2429⟩,⟨Z3321,Z7842,Z3321,Z3321⟩⟩,⟨⟨(R u70 Z706 70),Z5441,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u30 Z1521 30),Z7056,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2642,(R Z7467 u104 104),Z2642,Z2642⟩,Z3642⟩,⟨⟨(R u65 Z866 65),(R (R Z5798 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u68 Z1854 68),(R (R Z7153 u44 44) u108 108),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2916 57),Z7562,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4576 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1164 21),Z6348,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2278 37),Z7283,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3206 u94 94),(R (R Z7781 u44 44) u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u91 Z550 91),Z5163,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),(R Z6610 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2461 u44 44),Z7391,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3434⟩,⟨⟨Z752,Z5500,Z752,Z752⟩,⟨(R u91 Z1591 91),Z7077,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2677,Z7485,Z2677,Z2677⟩,Z3716⟩,⟨⟨(R Z930 u66 66),(R (R Z5857 u56 56) u120 120),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1895 101),Z7174,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2944 121),Z7655,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4148⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z4668,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨(R u8 Z1209 8),Z6392,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2330,Z7308,Z2330,Z2330⟩,⟨Z3258,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3258,Z3258⟩⟩,⟨⟨(R Z614 u108 108),Z5191,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1424 91),Z6654,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2553,(R Z7424 u98 98),Z2553,Z2553⟩,Z3510⟩,⟨⟨Z774,Z5611,Z774,Z774⟩,⟨Z1651,(R Z7108 u98 98),Z1651,Z1651⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7525 u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3787⟩,⟨⟨Z989,Z6186,Z989,Z989⟩,⟨(R u37 Z1959 37),Z7197,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2979 121),Z7675,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z5038 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6482,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2376,Z7341,Z2376,Z2376⟩,⟨Z3291,(R (R Z7819 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z5359 u56 56) u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u30 Z1503 30),Z7037,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2591 u98 98),(R Z7451 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3579⟩,⟨⟨Z806,Z5700,Z806,Z806⟩,⟨Z1735,(R Z7137 u104 104),Z1735,Z1735⟩,⟨(R Z2800 u120 120),(R Z7544 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3835⟩,⟨⟨(R u68 Z1034 68),Z6248,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u8 Z2020 8),Z7232,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R Z3075 u44 44),(R (R Z7743 u98 98) u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4504,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u30 Z1113 30),(R Z6317 u104 104),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z7269 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z3158,(R Z7767 u98 98),Z3158,Z3158⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z5111 u56 56) u120 120),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1379 91),(R (R Z6576 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2433,(R (R Z7377 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3327,Z7850,Z3327,Z3327⟩⟩,⟨⟨(R u70 Z715 70),Z5458,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u27 Z1558 27),(R (R Z7061 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2647,(R (R Z7471 u44 44) u108 108),Z2647,Z2647⟩,Z3663⟩,⟨⟨Z898,(R (R Z5812 u56 56) u120 120),Z898,Z898⟩,⟨(R u37 Z1878 37),(R (R Z7157 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2932 121),Z7566,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4060⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z4600,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨Z1183,Z6368,Z1183,Z1183⟩,⟨(R u37 Z2296 37),Z7289,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3210 u94 94),Z7786,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z565,Z5175,Z565,Z565⟩,⟨(R u27 Z1396 27),(R Z6620 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2477,Z7397,Z2477,Z2477⟩,Z3445⟩,⟨⟨Z757,(R (R Z5538 u56 56) u120 120),Z757,Z757⟩,⟨(R u91 Z1598 91),Z7081,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2687,(R Z7502 u98 98),Z2687,Z2687⟩,Z3745⟩,⟨⟨Z936,Z6110,Z936,Z936⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7181 u44 44) u108 108),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2949 57),(R Z7661 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z4680 u56 56) u120 120),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1228,Z6458,Z1228,Z1228⟩,⟨Z2342,(R (R Z7313 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3263,(R Z7806 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z639 u5 5),Z5251,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1428 91),Z6662,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2560,Z7428,Z2560,Z2560⟩,Z3519⟩,⟨⟨(R u8 Z782 8),(R (R Z5639 u56 56) u120 120),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1655 u94 94),Z7112,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u101 Z2738 101),(R Z7531 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3810⟩,⟨⟨(R Z1010 u4 4),(R Z6204 u104 104),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1969 37),Z7203,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2998,Z7682,Z2998,Z2998⟩,Z4272⟩⟩,⟨⟨⟨Z459,Z5066,Z459,Z459⟩,⟨Z1307,(R Z6536 u98 98),Z1307,Z1307⟩,⟨Z2381,(R Z7356 u98 98),Z2381,Z2381⟩,⟨Z3297,(R (R Z7824 u44 44) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z675,Z5384,Z675,Z675⟩,⟨(R u30 Z1507 30),(R Z7043 u98 98),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2600,Z7455,Z2600,Z2600⟩,Z3603⟩,⟨⟨Z815,(R (R Z5734 u56 56) u120 120),Z815,Z815⟩,⟨Z1787,Z7141,Z1787,Z1787⟩,⟨(R Z2805 u120 120),(R (R Z7548 u44 44) u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3858⟩,⟨⟨(R u21 Z1057 21),(R Z6264 u104 104),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u57 Z2070 57),(R (R (R Z7250 u44 44) u98 98) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z3099 u108 108),(R (R (R Z7748 u44 44) u98 98) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R (R Z4408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1140 70),(R (R Z6324 u44 44) u108 108),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2207,(R (R Z7273 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u30 Z3178 30),(R Z7773 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z5134 u56 56) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z6586,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2438,(R (R Z7381 u44 44) u108 108),Z2438,Z2438⟩,Z3384⟩,⟨⟨Z728,(R (R Z5469 u56 56) u120 120),Z728,Z728⟩,⟨(R u27 Z1566 27),Z7066,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2655,Z7476,Z2655,Z2655⟩,Z3670⟩,⟨⟨Z910,Z5841,Z910,Z910⟩,⟨(R u37 Z1883 37),Z7161,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2936 121),(R Z7646 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4092⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),Z4624,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z6376 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2310 101),(R Z7297 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3234,Z7791,Z3234,Z3234⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5180,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1400 27),(R (R Z6630 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7403 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3469⟩,⟨⟨Z761,(R (R Z5582 u56 56) u120 120),Z761,Z761⟩,⟨(R u30 Z1622 30),(R Z7087 u104 104),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R Z2695 u120 120),Z7506,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3756⟩,⟨⟨Z959,Z6136,Z959,Z959⟩,⟨(R u37 Z1908 37),Z7186,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u57 Z2955 57),(R (R Z7667 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4192⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4704,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R Z1248 u72 72),(R Z6463 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2353,Z7319,Z2353,Z2353⟩,⟨Z3268,(R Z7810 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R Z644 u5 5),Z5278,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z6672,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2567,Z7432,Z2567,Z2567⟩,Z3525⟩,⟨⟨(R u8 Z788 8),(R (R Z5676 u56 56) u120 120),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7128 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2774 u56 56),Z7535,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3816⟩,⟨⟨(R Z1015 u4 4),Z6218,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1973 37),Z7209,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨Z483,Z5071,Z483,Z483⟩,⟨Z1331,(R Z6546 u98 98),Z1331,Z1331⟩,⟨Z2389,(R Z7361 u98 98),Z2389,Z2389⟩,⟨Z3306,(R (R Z7830 u44 44) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z5408 u56 56) u120 120),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1511 30),Z7047,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2618,Z7459,Z2618,Z2618⟩,Z3616⟩,⟨⟨(R Z824 u72 72),(R (R Z5749 u56 56) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1814 u67 67),(R (R (R Z7145 u44 44) u104 104) u108 108),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R Z2830 u56 56),Z7552,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3862⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6275,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2102 121),(R Z7255 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z3103 u108 108),(R (R (R Z7752 u44 44) u98 98) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4548,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1152 21),Z6334,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2220 u108 108),(R (R Z7277 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3195,(R (R Z7777 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z534,(R (R Z5153 u56 56) u120 120),Z534,Z534⟩,⟨(R u91 Z1388 91),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2449,Z7386,Z2449,Z2449⟩,Z3415⟩,⟨⟨Z735,(R (R Z5495 u56 56) u120 120),Z735,Z735⟩,⟨(R u91 Z1584 91),Z7073,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2663,Z7480,Z2663,Z2663⟩,Z3692⟩,⟨⟨Z920,(R (R Z5848 u56 56) u120 120),Z920,Z920⟩,⟨(R u101 Z1890 101),Z7167,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2940 121),(R Z7650 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4652,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1199,Z6384,Z1199,Z1199⟩,⟨(R u101 Z2320 101),Z7303,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3246,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z596 68),(R (R Z5187 u56 56) u120 120),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1404 27),(R (R Z6642 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2529 121),Z7407,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3495⟩,⟨⟨Z770,Z5596,Z770,Z770⟩,⟨Z1641,Z7091,Z1641,Z1641⟩,⟨Z2700,Z7510,Z2700,Z2700⟩,Z3775⟩,⟨⟨(R u91 Z973 91),Z6169,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1939 101),Z7193,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2975 121),(R (R Z7671 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4724,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6472,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,(R (R Z7336 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3276,(R Z7814 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z5308 u56 56) u120 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1496 u94 94),Z6688,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2580,(R Z7447 u98 98),Z2580,Z2580⟩,Z3568⟩,⟨⟨(R u8 Z795 8),Z5693,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7133 u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2778,(R Z7540 u104 104),Z2778,Z2778⟩,Z3823⟩,⟨⟨(R u68 Z1027 68),Z6234,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1997 101),(R Z7228 u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7738 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4328⟩⟩,⟨⟨⟨Z488,Z5079,Z488,Z488⟩,⟨(R Z1355 u94 94),(R Z6556 u98 98),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2414,Z7369,Z2414,Z2414⟩,⟨(R Z3314 u120 120),Z7835,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z698,Z5431,Z698,Z698⟩,⟨(R u30 Z1516 30),Z7051,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2627,(R Z7463 u104 104),Z2627,Z2627⟩,Z3633⟩,⟨⟨(R Z829 u72 72),(R (R Z5779 u56 56) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1819,(R Z7149 u104 104),Z1819,Z1819⟩,⟨Z2852,Z7556,Z2852,Z2852⟩,Z3868⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),Z6294,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨Z2117,Z7260,Z2117,Z2117⟩,⟨(R u57 Z3118 57),(R Z7756 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩,(R (R Z4456 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4480,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1106 30),(R Z6312 u98 98),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7266 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z3144 121),(R Z7763 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z504,Z5085,Z504,Z504⟩,⟨(R u27 Z1371 27),(R Z6570 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2430,(R Z7374 u104 104),Z2430,Z2430⟩,⟨Z3323,Z7843,Z3323,Z3323⟩⟩,⟨⟨(R u70 Z708 70),Z5443,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u30 Z1524 30),(R Z7058 u98 98),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2644,(R (R Z7468 u44 44) u108 108),Z2644,Z2644⟩,Z3644⟩,⟨⟨(R Z878 u85 85),Z5799,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7154 u44 44) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u57 Z2929 57),Z7563,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3887⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4584,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1180,Z6354,Z1180,Z1180⟩,⟨(R u37 Z2285 37),Z7284,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3207 u94 94),Z7782,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z5168 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),(R Z6612 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2464,Z7392,Z2464,Z2464⟩,Z3437⟩,⟨⟨Z753,(R (R Z5503 u56 56) u120 120),Z753,Z753⟩,⟨(R u91 Z1592 91),Z7078,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2681,Z7486,Z2681,Z2681⟩,Z3739⟩,⟨⟨(R Z932 u66 66),(R (R Z5858 u56 56) u120 120),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1898 101),Z7176,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2945 121),Z7656,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4156⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z4672,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨(R u8 Z1215 8),Z6394,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2332,(R Z7310 u98 98),Z2332,Z2332⟩,⟨Z3259,(R Z7803 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z618,Z5192,Z618,Z618⟩,⟨(R u91 Z1425 91),Z6656,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2554,Z7425,Z2554,Z2554⟩,Z3512⟩,⟨⟨Z775,Z5619,Z775,Z775⟩,⟨Z1652,Z7109,Z1652,Z1652⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7526 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3793⟩,⟨⟨Z990,(R Z6194 u98 98),Z990,Z990⟩,⟨(R u37 Z1960 37),Z7198,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2980 121),Z7676,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z5043 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6484,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2377,(R Z7353 u98 98),Z2377,Z2377⟩,⟨Z3293,(R (R Z7820 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z671,Z5361,Z671,Z671⟩,⟨(R u30 Z1504 30),Z7038,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R Z2592 u98 98),(R Z7452 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3598⟩,⟨⟨Z807,(R (R Z5702 u56 56) u120 120),Z807,Z807⟩,⟨Z1737,(R (R Z7138 u44 44) u108 108),Z1737,Z1737⟩,⟨(R Z2801 u120 120),(R Z7545 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3837⟩,⟨⟨(R u68 Z1035 68),(R Z6254 u98 98),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u8 Z2029 8),Z7234,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R Z3076 u44 44),(R (R Z7745 u98 98) u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1133 70),(R Z6318 u104 104),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2170,(R Z7270 u104 104),Z2170,Z2170⟩,⟨Z3172,(R (R (R Z7769 u44 44) u104 104) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R Z510 u66 66),Z5112,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1380 91),Z6578,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2434,(R (R Z7378 u44 44) u108 108),Z2434,Z2434⟩,Z3337⟩,⟨⟨(R Z720 u94 94),(R (R Z5460 u56 56) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u27 Z1560 27),Z7062,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2649,(R (R Z7472 u44 44) u108 108),Z2649,Z2649⟩,Z3665⟩,⟨⟨Z904,Z5821,Z904,Z904⟩,⟨(R u37 Z1879 37),Z7158,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2933 121),(R Z7643 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4068⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R Z4608 u56 56) u120 120),(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1184,(R Z6370 u104 104),Z1184,Z1184⟩,⟨Z2299,Z7290,Z2299,Z2299⟩,⟨Z3211,Z7787,Z3211,Z3211⟩⟩,⟨⟨Z566,Z5176,Z566,Z566⟩,⟨(R u27 Z1397 27),(R Z6622 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7399,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3446⟩,⟨⟨Z758,(R (R Z5555 u56 56) u120 120),Z758,Z758⟩,⟨Z1606,Z7083,Z1606,Z1606⟩,⟨Z2688,Z7503,Z2688,Z2688⟩,Z3746⟩,⟨⟨(R u27 Z941 27),Z6114,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1905,Z7182,Z1905,Z1905⟩,⟨(R u57 Z2950 57),(R Z7662 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4180⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4684,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1229,Z6460,Z1229,Z1229⟩,⟨Z2348,Z7315,Z2348,Z2348⟩,⟨Z3264,(R Z7807 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z5254 u56 56) u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1429 91),Z6664,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2561,Z7429,Z2561,Z2561⟩,Z3521⟩,⟨⟨Z783,Z5641,Z783,Z783⟩,⟨(R Z1656 u94 94),Z7113,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u101 Z2740 101),(R (R Z7532 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3811⟩,⟨⟨(R Z1012 u4 4),(R (R Z6206 u44 44) u108 108),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1970 37),(R Z7205 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7683,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4280⟩⟩,⟨⟨⟨Z475,Z5067,Z475,Z475⟩,⟨(R u30 Z1318 30),(R (R Z6538 u98 98) u104 104),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2382,(R Z7357 u98 98),Z2382,Z2382⟩,⟨Z3300,(R (R Z7825 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z5399 u56 56) u120 120),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u30 Z1508 30),Z7044,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2604,Z7456,Z2604,Z2604⟩,Z3604⟩,⟨⟨Z816,(R (R Z5739 u56 56) u120 120),Z816,Z816⟩,⟨Z1788,Z7142,Z1788,Z1788⟩,⟨Z2806,(R (R Z7549 u44 44) u108 108),Z2806,Z2806⟩,Z3859⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6270,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2080 57),(R Z7251 u98 98),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z3100,(R (R (R Z7749 u44 44) u98 98) u108 108),Z3100,Z3100⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z6325,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2214,(R (R Z7274 u44 44) u108 108),Z2214,Z2214⟩,⟨Z3186,(R Z7774 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u27 Z522 27),Z5135,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z6590,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2439,Z7383,Z2439,Z2439⟩,Z3394⟩,⟨⟨Z731,Z5479,Z731,Z731⟩,⟨(R u27 Z1571 27),Z7067,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2656,Z7477,Z2656,Z2656⟩,Z3689⟩,⟨⟨Z911,(R (R Z5843 u56 56) u120 120),Z911,Z911⟩,⟨(R u37 Z1885 37),Z7162,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2937 121),(R Z7647 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4096⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),(R (R Z4636 u56 56) u120 120),(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R Z1196 u85 85),Z6378,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2311 101),Z7298,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3239,Z7792,Z3239,Z3239⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5181,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1401 27),(R (R Z6632 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2490 57),(R (R Z7404 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3475⟩,⟨⟨Z764,(R (R Z5583 u56 56) u120 120),Z764,Z764⟩,⟨Z1626,(R (R Z7088 u44 44) u108 108),Z1626,Z1626⟩,⟨(R Z2696 u120 120),Z7507,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3760⟩,⟨⟨(R u91 Z964 91),(R Z6138 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1910 37),Z7188,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u57 Z2956 57),(R (R Z7668 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4200⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u6 6) 8),(R (R Z4712 u56 56) u120 120),(R u8 (R (R Z374 u4 4) u6 6) 8),(R u8 (R (R Z374 u4 4) u6 6) 8)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z6464 u104 104),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2354,(R Z7333 u98 98),Z2354,Z2354⟩,⟨Z3270,(R Z7811 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z645,(R (R Z5281 u56 56) u120 120),Z645,Z645⟩,⟨(R u30 (R u21 Z1455 21) 30),Z6674,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2568,(R Z7444 u98 98),Z2568,Z2568⟩,Z3545⟩,⟨⟨(R u8 Z791 8),(R (R Z5683 u56 56) u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7129 u98 98) u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2775 u56 56),Z7536,(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3817⟩,⟨⟨(R u68 Z1018 68),Z6222,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1974 37),Z7210,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7735 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4308⟩⟩,⟨⟨⟨Z484,Z5072,Z484,Z484⟩,⟨Z1347,(R Z6548 u98 98),Z1347,Z1347⟩,⟨Z2392,(R Z7362 u104 104),Z2392,Z2392⟩,⟨Z3309,(R (R Z7831 u44 44) u108 108),Z3309,Z3309⟩⟩,⟨⟨Z684,(R (R Z5412 u56 56) u120 120),Z684,Z684⟩,⟨(R u30 Z1512 30),Z7048,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2621,Z7460,Z2621,Z2621⟩,Z3619⟩,⟨⟨(R Z825 u72 72),Z5755,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1815 u67 67),(R Z7146 u104 104),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2845,Z7553,Z2845,Z2845⟩,Z3863⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6282,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z7256 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3105,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3105,Z3105⟩,Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4552,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,Z6338,Z1158,Z1158⟩,⟨(R Z2221 u108 108),Z7278,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3196,(R (R Z7778 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z541 91),Z5159,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2450,Z7388,Z2450,Z2450⟩,Z3417⟩,⟨⟨Z737,Z5496,Z737,Z737⟩,⟨(R u91 Z1585 91),(R Z7074 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2667,Z7481,Z2667,Z2667⟩,Z3694⟩,⟨⟨Z922,(R (R Z5849 u56 56) u120 120),Z922,Z922⟩,⟨(R u101 Z1891 101),Z7168,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2941 121),(R Z7652 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4128⟩⟩,⟨⟨⟨(R u8 Z310 8),(R (R Z4659 u56 56) u120 120),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1200 u85 85),Z6386,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2322 101),Z7304,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3247,(R (R (R Z7799 u44 44) u104 104) u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z5188 u56 56) u120 120),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1421 91),(R (R Z6644 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2532 121),Z7408,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3496⟩,⟨⟨Z771,Z5599,Z771,Z771⟩,⟨Z1642,Z7092,Z1642,Z1642⟩,⟨(R u37 Z2703 37),(R Z7522 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3776⟩,⟨⟨(R u91 Z977 91),Z6170,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z7194 u104 104),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨(R u121 Z2976 121),(R (R Z7672 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4728,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6474,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2368,Z7337,Z2368,Z2368⟩,⟨Z3277,(R Z7815 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z5323 u56 56) u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6690,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2585,(R Z7448 u98 98),Z2585,Z2585⟩,Z3570⟩,⟨⟨(R u8 Z797 8),(R (R Z5694 u56 56) u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1726,(R Z7134 u98 98),Z1726,Z1726⟩,⟨(R Z2779 u56 56),(R Z7541 u104 104),(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3825⟩,⟨⟨(R u68 Z1029 68),Z6238,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1998 101),Z7229,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z3052,(R Z7740 u98 98),Z3052,Z3052⟩,Z4344⟩⟩,⟨⟨⟨Z491,Z5081,Z491,Z491⟩,⟨(R Z1356 u94 94),(R Z6558 u98 98),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2418,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2418,Z2418⟩,⟨(R Z3315 u120 120),Z7837,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u70 Z699 70),Z5432,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u30 Z1518 30),Z7052,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2630,(R Z7464 u104 104),Z2630,Z2630⟩,Z3635⟩,⟨⟨Z830,(R (R Z5783 u56 56) u120 120),Z830,Z830⟩,⟨Z1821,(R Z7150 u104 104),Z1821,Z1821⟩,⟨(R Z2853 u120 120),Z7557,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3875⟩,⟨⟨(R u21 Z1099 21),Z6301,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2135,Z7261,Z2135,Z2135⟩,⟨(R u121 Z3132 121),(R Z7757 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1108,Z6314,Z1108,Z1108⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z7267 u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z3149 121),(R Z7764 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z506 u66 66),Z5086,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u27 Z1377 27),(R Z6572 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2431,(R Z7375 u104 104),Z2431,Z2431⟩,⟨Z3325,Z7846,Z3325,Z3325⟩⟩,⟨⟨Z710,(R (R Z5450 u56 56) u120 120),Z710,Z710⟩,⟨(R u30 Z1526 30),Z7059,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2645,(R (R Z7469 u44 44) u108 108),Z2645,Z2645⟩,Z3645⟩,⟨⟨Z883,(R (R Z5803 u56 56) u120 120),Z883,Z883⟩,⟨(R u37 Z1873 37),(R (R Z7155 u44 44) u108 108),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u121 Z2930 121),Z7564,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3888⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z4588,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨Z1181,(R Z6362 u98 98),Z1181,Z1181⟩,⟨(R u37 Z2291 37),Z7285,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3208 u94 94),Z7783,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u91 Z557 91),Z5172,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R Z6614 u104 104),Z1394,Z1394⟩,⟨Z2465,Z7394,Z2465,Z2465⟩,Z3441⟩,⟨⟨Z754,(R (R Z5504 u56 56) u120 120),Z754,Z754⟩,⟨(R u91 Z1596 91),Z7079,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2682,Z7487,Z2682,Z2682⟩,Z3742⟩,⟨⟨(R Z933 u66 66),Z5860,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1899 101),(R Z7178 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2947 57),Z7658,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4160⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z4676,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u8 Z1218 8),Z6396,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2335,Z7311,Z2335,Z2335⟩,⟨Z3260,(R Z7804 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z621,Z5235,Z621,Z621⟩,⟨(R u91 Z1426 91),Z6658,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2557,(R Z7426 u104 104),Z2557,Z2557⟩,Z3514⟩,⟨⟨Z777,Z5623,Z777,Z777⟩,⟨(R Z1653 u94 94),(R Z7110 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 Z2729 101),(R Z7529 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3795⟩,⟨⟨Z1002,Z6198,Z1002,Z1002⟩,⟨(R u37 Z1961 37),Z7199,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2981 121),Z7678,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5057,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6488,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2378,(R (R Z7354 u98 98) u104 104),Z2378,Z2378⟩,⟨Z3294,(R (R Z7821 u44 44) u108 108),Z3294,Z3294⟩⟩,⟨⟨Z672,(R (R Z5378 u56 56) u120 120),Z672,Z672⟩,⟨(R u30 Z1505 30),Z7039,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R Z2593 u98 98),(R Z7453 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3601⟩,⟨⟨Z809,(R (R Z5703 u56 56) u120 120),Z809,Z809⟩,⟨Z1765,Z7139,Z1765,Z1765⟩,⟨(R Z2802 u120 120),(R (R Z7546 u44 44) u108 108),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3840⟩,⟨⟨Z1037,Z6258,Z1037,Z1037⟩,⟨(R Z2032 u56 56),Z7236,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z3089,(R (R Z7746 u98 98) u104 104),Z3089,Z3089⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4516,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1134,(R Z6319 u104 104),Z1134,Z1134⟩,⟨Z2188,(R Z7271 u104 104),Z2188,Z2188⟩,⟨(R u30 Z3173 30),(R Z7770 u104 104),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R Z511 u66 66),Z5113,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1381 91),Z6582,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2435,(R (R Z7379 u44 44) u108 108),Z2435,Z2435⟩,Z3339⟩,⟨⟨Z724,Z5462,Z724,Z724⟩,⟨(R u27 Z1564 27),Z7063,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2650,Z7474,Z2650,Z2650⟩,Z3666⟩,⟨⟨Z906,(R (R Z5824 u56 56) u120 120),Z906,Z906⟩,⟨(R u37 Z1880 37),Z7159,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2934 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4076⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),Z4616,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72)⟩,⟨Z1193,(R Z6372 u104 104),Z1193,Z1193⟩,⟨(R u101 Z2304 101),Z7292,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3219,Z7788,Z3219,Z3219⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z5178,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1398 27),(R Z6626 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7401 u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3447⟩,⟨⟨Z759,(R (R Z5573 u56 56) u120 120),Z759,Z759⟩,⟨(R u30 Z1620 30),(R Z7085 u98 98),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2689,(R Z7504 u104 104),Z2689,Z2689⟩,Z3747⟩,⟨⟨(R u27 Z945 27),(R Z6130 u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1906 37),Z7184,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u57 Z2952 57),(R Z7663 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4184⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4688,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1232,(R Z6461 u104 104),Z1232,Z1232⟩,⟨Z2350,Z7317,Z2350,Z2350⟩,⟨Z3265,(R Z7808 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R Z642 u5 5),Z5256,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1430 91),Z6666,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2563,Z7430,Z2563,Z2563⟩,Z3522⟩,⟨⟨(R u8 Z785 8),(R (R Z5648 u56 56) u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1658 u94 94),Z7114,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2753,Z7533,Z2753,Z2753⟩,Z3813⟩,⟨⟨(R Z1013 u4 4),Z6210,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1971 37),(R Z7207 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7685,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4284⟩⟩,⟨⟨⟨Z480,(R (R Z5069 u56 56) u120 120),Z480,Z480⟩,⟨(R u30 Z1324 30),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2385,(R Z7358 u98 98),Z2385,Z2385⟩,⟨Z3302,(R (R Z7826 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z678,Z5401,Z678,Z678⟩,⟨(R u30 Z1509 30),(R Z7045 u104 104),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2606,Z7457,Z2606,Z2606⟩,Z3613⟩,⟨⟨Z819,Z5741,Z819,Z819⟩,⟨Z1799,Z7143,Z1799,Z1799⟩,⟨Z2824,(R (R Z7550 u44 44) u108 108),Z2824,Z2824⟩,Z3860⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6273,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R Z7252 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3101 u108 108),(R (R (R Z7750 u44 44) u98 98) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4540 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1148,Z6329,Z1148,Z1148⟩,⟨(R Z2217 u108 108),(R (R Z7275 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3187,(R Z7775 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z5144 u56 56) u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1385 91),Z6592,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2443,Z7384,Z2443,Z2443⟩,Z3397⟩,⟨⟨Z732,(R (R Z5490 u56 56) u120 120),Z732,Z732⟩,⟨(R u27 Z1572 27),Z7068,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2661,Z7478,Z2661,Z2661⟩,Z3690⟩,⟨⟨Z914,Z5845,Z914,Z914⟩,⟨(R u37 (R Z1888 u5 5) 37),Z7163,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u121 Z2938 121),(R Z7648 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4108 u56 56) u120 120)⟩⟩,⟨⟨⟨Z300,Z4640,Z300,Z300⟩,⟨(R Z1197 u85 85),Z6380,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2313 101),(R Z7299 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3241,Z7793,Z3241,Z3241⟩⟩,⟨⟨Z592,(R (R Z5183 u56 56) u120 120),Z592,Z592⟩,⟨(R u27 Z1402 27),(R (R Z6634 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),Z7405,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3488⟩,⟨⟨Z765,Z5587,Z765,Z765⟩,⟨Z1631,Z7089,Z1631,Z1631⟩,⟨Z2697,Z7508,Z2697,Z2697⟩,Z3762⟩,⟨⟨(R u91 Z967 91),(R Z6140 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1911 37),Z7190,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u121 Z2973 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4204⟩⟩,⟨⟨⟨Z406,(R (R Z4716 u56 56) u120 120),Z406,Z406⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6466 u44 44) u108 108),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2355,Z7334,Z2355,Z2355⟩,⟨Z3271,(R Z7812 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z647,Z5296,Z647,Z647⟩,⟨(R (R Z1494 u85 85) u94 94),Z6680,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2574,(R (R Z7445 u98 98) u104 104),Z2574,Z2574⟩,Z3546⟩,⟨⟨(R u8 Z792 8),(R (R Z5689 u56 56) u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2776 u56 56),Z7537,(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3820⟩,⟨⟨(R u68 Z1021 68),Z6224,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1995 101),Z7212,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7736 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4312⟩⟩,⟨⟨⟨Z485,Z5074,Z485,Z485⟩,⟨Z1353,(R Z6550 u98 98),Z1353,Z1353⟩,⟨Z2401,(R (R Z7363 u44 44) u108 108),Z2401,Z2401⟩,⟨(R Z3311 u120 120),Z7833,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z5413 u56 56) u120 120),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1513 30),Z7049,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2623,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2623,Z2623⟩,Z3620⟩,⟨⟨(R Z827 u72 72),(R (R Z5757 u56 56) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1817 u67 67),(R Z7147 u104 104),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2847,Z7554,Z2847,Z2847⟩,Z3864⟩,⟨⟨Z1095,Z6284,Z1095,Z1095⟩,⟨(R u121 Z2109 121),(R Z7257 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z3106 57),(R Z7754 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4560,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1160 21),Z6340,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2222,Z7279,Z2222,Z2222⟩,⟨Z3198,(R (R Z7779 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z5161 u56 56) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R Z6606 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2451,Z7389,Z2451,Z2451⟩,Z3418⟩,⟨⟨Z738,Z5497,Z738,Z738⟩,⟨(R u91 Z1586 91),(R (R Z7075 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2670 u56 56),Z7483,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3696⟩,⟨⟨Z924,Z5850,Z924,Z924⟩,⟨(R u101 Z1892 101),Z7170,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2942 121),(R (R Z7653 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4140⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z4660 u56 56) u120 120),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1201,Z6388,Z1201,Z1201⟩,⟨Z2325,Z7305,Z2325,Z2325⟩,⟨Z3251,(R (R (R Z7800 u44 44) u104 104) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z5189 u56 56) u120 120),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1422 91),(R (R Z6646 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2541,Z7409,Z2541,Z2541⟩,Z3501⟩,⟨⟨Z772,Z5602,Z772,Z772⟩,⟨Z1649,Z7093,Z1649,Z1649⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7523 u98 98) u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3783⟩,⟨⟨(R u91 Z980 91),Z6171,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R Z7195 u44 44) u108 108),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨(R u121 Z2977 121),Z7673,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4228⟩⟩,⟨⟨⟨Z429,Z4732,Z429,Z429⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6476,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2371,Z7338,Z2371,Z2371⟩,⟨Z3283,(R Z7816 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z668 u69 69),Z5334,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u30 Z1501 30),Z6692,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2588 u98 98),(R Z7449 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3572⟩,⟨⟨Z800,Z5695,Z800,Z800⟩,⟨Z1733,(R Z7135 u98 98),Z1733,Z1733⟩,⟨Z2788,(R Z7542 u104 104),Z2788,Z2788⟩,Z3830⟩,⟨⟨(R u68 Z1031 68),Z6240,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1999 101),(R Z7230 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z3073 u44 44),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨Z497,Z5082,Z497,Z497⟩,⟨Z1357,(R Z6560 u98 98),Z1357,Z1357⟩,⟨Z2421,(R Z7371 u104 104),Z2421,Z2421⟩,⟨(R Z3316 u120 120),Z7839,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z701,Z5437,Z701,Z701⟩,⟨(R u30 Z1519 30),Z7053,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2639,(R Z7465 u104 104),Z2639,Z2639⟩,Z3637⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z5784 u56 56) u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1824,(R Z7151 u104 104),Z1824,Z1824⟩,⟨(R Z2855 u120 120),Z7558,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3880⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),Z6303,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R Z2140 u44 44),Z7262,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7758 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24637 ok24637)
