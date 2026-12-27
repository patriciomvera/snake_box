import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30551 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 878300895061114926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 6493920521460625080328) (lf 12819325087) (lf 12819325087)) (node (lf 134156258156770) (lf 1310752) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 900812294652502150) (lf 3506491) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128104984289417) (lf 1117019164512288870) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486246157188972610) (lf 8781695088973470040072) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906676909) (lf 114361826410556) (lf 15906676909) (lf 15906676909))) (node (node (lf 5838675991) (lf 3285391) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 102266661453876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 87970459942926) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 129757942218856) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477269) (lf 16912572540) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126004373065261210) (lf 9297933724652820332584) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 69825364451359) (lf 120956211920916) (lf 69825364451359) (lf 69825364451359)) (lf 139104664395965))) (node (node (node (lf 1335435) (lf 3391763) (lf 1335435) (lf 1335435)) (node (lf 123705863954589) (lf 1135014320561684532) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288241696) (lf 8707556831907562078216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1044962122311188646) (lf 130852622024736) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1171471) (lf 3162443) (lf 1171471) (lf 1171471)) (node (lf 401453) (lf 92369446043676) (lf 401453) (lf 401453)) (node (lf 14832771277) (lf 6936669403027247153164) (lf 14832771277) (lf 14832771277)) (node (lf 17114718383) (lf 140750776959046) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759285257) (lf 3539321) (lf 31337759285257) (lf 31337759285257)) (node (lf 11879686313) (lf 16913072252) (lf 11879686313) (lf 11879686313)) (node (lf 122060220809414) (lf 127552879132686) (lf 122060220809414) (lf 122060220809414)) (lf 1693419988130267192)) (node (node (lf 103914386186389) (lf 878296495806578716) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311925) (lf 9371972902526925963304) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 6936696432321592819738) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 6778429481) (lf 1116998270033264704) (lf 6778429481) (lf 6778429481)) (node (lf 9445602264933595480224) (lf 103363220307976) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899593) (lf 127555160834096) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 4094009357) (lf 105563719991326) (lf 4094009357) (lf 4094009357)) (node (lf 7449731087) (lf 103363488743436) (lf 7449731087) (lf 7449731087)) (node (lf 15906709713) (lf 130856648556636) (lf 15906709713) (lf 15906709713))) (node (node (lf 828750302635262088) (lf 10470121500) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1564857) (lf 6346436649659320827928) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 8707908115977032499214) (lf 14832853147) (lf 14832853147)) (lf 16980599003)) (node (node (lf 8117414157133615939732) (lf 1116979578335592478) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557138605) (lf 8486529189186280128556) (lf 106115557138605) (lf 106115557138605)) (node (lf 12987084341976316379168) (lf 114359544709146) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70926620958785))) (node (node (node (lf 13356032135) (lf 3326251) (lf 13356032135) (lf 13356032135)) (node (lf 15503515811) (lf 1026938375871692886) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 9445624753240890982408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 8707854091473201627184) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190675) (lf 3359079) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (node (lf 22549364817) (lf 129751768203276) (lf 22549364817) (lf 22549364817)) (node (lf 2056437) (lf 130855172161606) (lf 2056437) (lf 2056437))) (node (node (lf 8043492070650799079562) (lf 12482797626) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 8486529180390187106332) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218709) (lf 103364025614356) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658419772)) (node (node (lf 122606352326811) (lf 1135014319756378152) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564735) (lf 1117019164847833190) (lf 1564735) (lf 1564735)) (node (lf 1153045214430625952) (lf 96767761055776) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224555201)))) (node (node (node (node (lf 548871) (lf 3178765) (lf 548871) (lf 548871)) (node (lf 35736342749209) (lf 1008913530592428078) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 8117233999950018412552) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 129753110380576) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1269899) (lf 3309885) (lf 1269899) (lf 1269899)) (node (lf 1044931881915957384) (lf 1144050654123114616) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1925325) (lf 9445804897225986129928) (lf 1925325) (lf 1925325)) (node (lf 1957999) (lf 129754989428796) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3359091) (lf 10268893319) (lf 10268893319)) (node (lf 35737416605737) (lf 105565599039546) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785941) (lf 7674638246268285353998) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 140753327095916) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384602653) (lf 878294296514854936) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 900822191330246696) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424395685918) (lf 130851816718356) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445872513900345000124))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893785) (lf 963877535123947578) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 7674566185375712411656) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500755045) (lf 8560289137286418513952) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105864873598982) (lf 3293515) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 499757) (lf 102265050841116) (lf 499757) (lf 499757)) (node (lf 14832738445) (lf 6493974566855176880140) (lf 14832738445) (lf 14832738445)) (node (lf 9372022478413690945710) (lf 127557308317776) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954929301) (lf 3391869) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825639445) (lf 123159664394326) (lf 3825639445) (lf 3825639445)) (node (lf 999917328870719638) (lf 108861181181966) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905574121656)) (node (node (lf 121508719730843) (lf 878307490923020316) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 9372080988917983051816) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 9445453626350655242266) (lf 1843297) (lf 1843297)) (lf 1153061708313116862))) (node (node (node (lf 4764803079) (lf 3326241) (lf 4764803079) (lf 4764803079)) (node (lf 1315106069726691332) (lf 1144021520621748288) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 680003) (lf 8560136001704948105224) (lf 680003) (lf 680003)) (node (lf 15638012073) (lf 8191246178216592326704) (lf 15638012073) (lf 15638012073))) (node (node (lf 14161240211) (lf 3195229) (lf 14161240211) (lf 14161240211)) (node (lf 103915728511117) (lf 139648580960286) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448463) (lf 114358605185036) (lf 14027448463) (lf 14027448463)) (node (lf 15906513073) (lf 130856782774366) (lf 15906513073) (lf 15906513073))) (node (node (lf 50031738740763) (lf 13087522846) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564823) (lf 6862945485923151052828) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 84672327663636) (lf 14698569883) (lf 14698569883)) (lf 17114816699)) (node (node (lf 1302559) (lf 878297596123529256) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 9297996781644673400884) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490641) (lf 127553684439066) (lf 141302345490641) (lf 141302345490641)) (lf 17249067261))) (node (node (node (lf 9740061028098481635332) (lf 3309873) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1384489) (lf 1026943873429831776) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 122054918258696) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8781650074967428808752) (lf 1941613) (lf 1941613))) (node (node (lf 117108525703317) (lf 3539303) (lf 117108525703317) (lf 117108525703317)) (node (lf 61026049777679) (lf 105564659515436) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 8560289126291302236172) (lf 15101206729) (lf 15101206729)) (node (lf 2056403) (lf 8560289158177139441734) (lf 2056403) (lf 2056403))) (node (node (lf 1286173) (lf 1638539) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 9372062967922403770396) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344076) (lf 108861583835156) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224768189)) (node (node (lf 122606352326799) (lf 837764098019508268) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 9298276029010826690656) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 8191147090228696973344) (lf 15772475619) (lf 15772475619)) (lf 3162371)))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 1138821) (lf 1138821)) (node (lf 53328528777241) (lf 1135014320159031342) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862583857) (lf 8781316786604770230280) (lf 70922862583857) (lf 70922862583857)) (node (lf 13208337187768711561254) (lf 8117459193125526880288) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 147337511141389) (lf 3408193) (lf 147337511141389) (lf 147337511141389)) (node (lf 7181131821) (lf 92369177608216) (lf 7181131821) (lf 7181131821)) (node (lf 1925327) (lf 8559928838321111941132) (lf 1925327) (lf 1925327)) (node (lf 13503516619794991923246) (lf 8781695117560772362300) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 3539315) (lf 10671546503) (lf 10671546503)) (node (lf 1369129474381430828) (lf 13423345728) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134154714497172) (lf 103363622961166) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980549813) (lf 9445777921807710224476) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569869) (lf 878307490654584856) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 9371810772940340330536) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 8781641052375011262484) (lf 140202833862871) (lf 140202833862871)) (lf 2089087))) (node (node (node (lf 73733) (lf 3162395) (lf 73733) (lf 73733)) (node (lf 864779649745649816) (lf 1144021520219095098) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171361) (lf 7305703361494888349704) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621353597059760168) (lf 103365904662576) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 927837190347636870) (lf 3244369) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7315365933) (lf 123155772080156) (lf 7315365933) (lf 7315365933)) (node (lf 6376005711) (lf 8117288045344570212364) (lf 6376005711) (lf 6376005711)) (node (lf 16040960177) (lf 1818718) (lf 16040960177) (lf 16040960177))) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702859460757) (lf 136354475212896) (lf 134702859460757) (lf 134702859460757)) (node (lf 8255152219) (lf 8117504219226196017166) (lf 8255152219) (lf 8255152219)) (lf 8389615707)) (node (node (lf 103914654638221) (lf 1134992876326379548) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899516968988) (lf 9297969755648862617644) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329681) (lf 8117360110635189665818) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841377))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 3154452519) (lf 138551888470140) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 1114120) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 120958090969136) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 3162463) (lf 29139004497941) (lf 29139004497941)) (node (lf 103365905588364) (lf 102265856147496) (lf 103365905588364) (lf 103365905588364)) (node (lf 16040845519) (lf 127552744914956) (lf 16040845519) (lf 16040845519)) (node (lf 17248690353) (lf 130857722298476) (lf 17248690353) (lf 17248690353))) (node (node (lf 10404369013426501156891) (lf 11543273516) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825639449) (lf 9150341751067296202780) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 87970862596116) (lf 68725987057749) (lf 68725987057749)) (lf 2072701)) (node (node (lf 34636831121423) (lf 878307491728326696) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905971869) (lf 9150593972437638709312) (lf 139100905971869) (lf 139100905971869)) (node (lf 123709890896033) (lf 108861986488346) (lf 123709890896033) (lf 123709890896033)) (lf 141304358969537))) (node (node (node (lf 1188972293469052932) (lf 3424565) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7046832169) (lf 1135030264486920288) (lf 7046832169) (lf 7046832169)) (node (lf 1044949476249747592) (lf 140746616209416) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639378441399517228) (lf 120958896275516) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 6641530511650192507012) (lf 3244397) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015240155279) (lf 123156845821996) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839151123) (lf 81373390077966) (lf 5839151123) (lf 5839151123)) (node (lf 8389599349) (lf 127558113624156) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521691) (lf 14362894422) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 6862963506918730334248) (lf 16711622809) (lf 16711622809)) (node (lf 9298154428528259072156) (lf 122055723565076) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224719085)) (node (node (lf 122606218076303) (lf 963877534184423468) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 76974940848136) (lf 4228243487) (lf 4228243487)) (node (lf 59930430972003) (lf 103364830920736) (lf 59930430972003) (lf 59930430972003)) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516225564) (lf 963877534721294388) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567457) (lf 84671522357256) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143526599) (lf 120957017227296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095354028164) (lf 3162439) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1342130966965370924) (lf 105563317338136) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925339) (lf 81373255860236) (lf 1925339) (lf 1925339)) (node (lf 16040943791) (lf 122059079008326) (lf 16040943791) (lf 16040943791))) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 136352327729216) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641470535) (lf 114358739402766) (lf 52232641470535) (lf 52232641470535)) (lf 2039929)) (node (node (lf 88521223397517) (lf 1135014318682636312) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860077) (lf 9150593959243499175976) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 8707908119275567382548) (lf 140202699612319) (lf 140202699612319)) (lf 14093889002893577273406))) (node (node (node (lf 9463472261) (lf 3293467) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453062808) (lf 1008911878976176192) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115288670369) (lf 8191147077034557440008) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638257833) (lf 114361021104176) (lf 15638257833) (lf 15638257833))) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 139648446742556) (lf 7315267629) (lf 7315267629)) (node (lf 7449731143) (lf 8117360102938608271372) (lf 7449731143) (lf 7449731143)) (node (lf 17248936145) (lf 2097280) (lf 17248936145) (lf 17248936145))) (node (node (lf 720660063086346376) (lf 3178881) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134152768102548) (lf 138555109113976) (lf 134152768102548) (lf 134152768102548)) (node (lf 8255135771) (lf 129751902421006) (lf 8255135771) (lf 8255135771)) (lf 8255266875)) (node (node (lf 121506572181645) (lf 864777999202385950) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021045) (lf 1008916279237279788) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 103364428267546) (lf 53332555735073) (lf 53332555735073)) (lf 70927023611969))) (node (node (node (lf 10134610055) (lf 3195179) (lf 10134610055) (lf 10134610055)) (node (lf 11745435815) (lf 1117009268907638868) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044231) (lf 129751499767816) (lf 127008023044231) (lf 127008023044231)) (node (lf 909419) (lf 130853695766576) (lf 909419) (lf 909419))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062952877965025420) (lf 123156577386536) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396580942) (lf 114358605185036) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153052362061512880) (lf 120959567364166) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 120407194837147) (lf 13087653934) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 7084387479601361141788) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 96766955749396) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889492541)) (node (node (lf 52228882915343) (lf 1008913530189774888) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697948) (lf 1026937276695609428) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1013431976714698912) (lf 127553684439066) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304224751841))) (node (node (node (lf 756688309476966532) (lf 3473719) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 89464347826477860678582280) (lf 1035953271707844708) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876623) (lf 9445723832432693313544) (lf 876623) (lf 876623)) (node (lf 16980484331) (lf 130854501072956) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822230220957683957892) (lf 3162479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855780697969049742) (lf 138550008840236) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916691) (lf 6493947546356924235790) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 127558247841886) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 15302418532) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559963) (lf 8264916056523206393896) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 140747421515796) (lf 53332690001951) (lf 53332690001951)) (lf 141304224653501)) (node (node (lf 8191075032088930599054) (lf 1035935128222482476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 7674485120582419595272) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418583777378) (lf 8560136014899087638560) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 878304193596047406) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 81372987424776) (lf 17114325179) (lf 17114325179)) (node (lf 134156258181349) (lf 120957017227296) (lf 134156258181349) (lf 134156258181349))) (node (node (lf 900812294652502148) (lf 3522875) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128105521160329) (lf 1135033563021803622) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695949) (lf 9445777875628221857800) (lf 1695949) (lf 1695949)) (node (lf 16980484301) (lf 120958896275516) (lf 16980484301) (lf 16980484301))) (node (node (lf 5838725143) (lf 3309935) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176664227982) (lf 105565196386356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 87970459942926) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852433461) (lf 130857453863016) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521685) (lf 16913031292) (lf 51129505521685) (lf 51129505521685)) (node (lf 137451571470490) (lf 9371720700947792756776) (lf 137451571470490) (lf 137451571470490)) (node (lf 69825364418591) (lf 122055723565076) (lf 69825364418591) (lf 69825364418591)) (lf 139104127525053))) (node (node (node (lf 1597579) (lf 3522835) (lf 1597579) (lf 1597579)) (node (lf 106113677910169) (lf 1144021519816441908) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288176160) (lf 8781343808202534502408) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1071984270166769830) (lf 140748226822176) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1216014782356905990) (lf 3195211) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4094042157) (lf 94568469331996) (lf 4094042157) (lf 4094042157)) (node (lf 15906513101) (lf 84671790792716) (lf 15906513101) (lf 15906513101)) (node (lf 131407411994799) (lf 1704016) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 31338296188937) (lf 3187075) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953460909) (lf 17047289982) (lf 12953460909) (lf 12953460909)) (node (lf 122060220809366) (lf 129751902421006) (lf 122060220809366) (lf 122060220809366)) (lf 140754200461544)) (node (node (lf 121506572230805) (lf 878297595318222876) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311917) (lf 9371981909726180720680) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 87971265249306) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153061709118554334))) (node (node (node (lf 1006706695) (lf 3178785) (lf 1006706695) (lf 1006706695)) (node (lf 6778429485) (lf 1116999922857476160) (lf 6778429485) (lf 6778429485)) (node (lf 9445602264933327044768) (lf 7305757404690416893960) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835899561) (lf 129754184122416) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403094675) (lf 3473751) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 117658348077086) (lf 7315365933) (lf 7315365933)) (node (lf 14027448519) (lf 8117414146134136815628) (lf 14027448519) (lf 14027448519)) (node (lf 15906709681) (lf 140752253354076) (lf 15906709681) (lf 15906709681))) (node (node (lf 1269787) (lf 10469531676) (lf 1269787) (lf 1269787)) (node (lf 1515687) (lf 900822190256504856) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 5903651739295679725588) (lf 14967070931) (lf 14967070931)) (lf 16980598971)) (node (node (lf 8117414157133615939724) (lf 1134993976845107230) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557138589) (lf 9150611975841031946284) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025212113) (lf 1261594) (lf 123710025212113) (lf 123710025212113)) (lf 14167680482238421467232))) (node (node (node (lf 7305658333200028598407) (lf 3440943) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 1035945575126450262) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489704943750) (lf 114358336749576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943843) (lf 8781641067768174051376) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108525670547) (lf 3408231) (lf 117108525670547) (lf 117108525670547)) (node (lf 61026184060943) (lf 139649252048936) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027448521) (lf 130851279847436) (lf 14027448521) (lf 14027448521)) (node (lf 2007267) (lf 140750776959046) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539944263818) (lf 13087752250) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 9150611967044938924060) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928797) (lf 8117414150532183326740) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658288700)) (node (node (lf 88521357582479) (lf 1144021519011135528) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592315) (lf 1135043458961997944) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 7674638256163890004000) (lf 6913040483) (lf 6913040483)) (lf 17249018049)))) (node (node (node (node (lf 548883) (lf 3195149) (lf 548883) (lf 548883)) (node (lf 53328528793625) (lf 1026927929101942830) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 8191020976244990836744) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 130852622024736) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 3326269) (lf 1155085) (lf 1155085)) (node (lf 8560118009301034123400) (lf 1144050657881211000) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679499) (lf 78074720927756) (lf 1679499) (lf 1679499)) (node (lf 61030076833839) (lf 130854501072956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14429659287) (lf 3391859) (lf 14429659287) (lf 14429659287)) (node (lf 11215908654132681343016) (lf 13423296570) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206549) (lf 96766553096206) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114357) (lf 140753461313646) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537050976269) (lf 783709902542848024) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 900825489865179176) (lf 35738222026797) (lf 35738222026797)) (node (lf 123710025195735) (lf 140747421515796) (lf 123710025195735) (lf 123710025195735)) (lf 9445872513899808129212))) (node (node (node (lf 1089541) (lf 3293461) (lf 1089541) (lf 1089541)) (node (lf 123705863938201) (lf 1008913531397734458) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 87970057289736) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 9445732852826087604256) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96217938911367) (lf 3342667) (lf 96217938911367) (lf 96217938911367)) (node (lf 368653) (lf 105563585773596) (lf 368653) (lf 368653)) (node (lf 15906480269) (lf 6936696424625011425292) (lf 15906480269) (lf 15906480269)) (node (lf 16040960233) (lf 130855843250256) (lf 16040960233) (lf 16040960233))) (node (node (lf 84122774184073) (lf 3416479) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074901) (lf 139652339056726) (lf 4094074901) (lf 4094074901)) (node (lf 1794139) (lf 8191246159524894654478) (lf 1794139) (lf 1794139)) (lf 140754200363192)) (node (node (lf 88521223348365) (lf 1008913529384468508) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570745373) (lf 6862999537914772619308) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051153) (lf 96767358402586) (lf 53332690051153) (lf 53332690051153)) (lf 1148555359906676926))) (node (node (node (lf 1543626759) (lf 3178789) (lf 1543626759) (lf 1543626759)) (node (lf 1315106070263562244) (lf 125357748936804) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1630403) (lf 8707709954294892953608) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 8560181059691454447664) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 945840594210685075) (lf 3277149) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 130304812916909) (lf 94569274638376) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966972615) (lf 1146892) (lf 14966972615) (lf 14966972615)) (node (lf 17248886993) (lf 129757942218856) (lf 17248886993) (lf 17248886993))) (node (node (lf 50031738707987) (lf 11275427880) (lf 50031738707987) (lf 50031738707987)) (node (lf 1368215) (lf 900812294920142876) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 8117261028144852451348) (lf 16846119067) (lf 16846119067)) (lf 16846250171)) (node (node (lf 18144022454287) (lf 810740296400142376) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472861) (lf 1026930678283665460) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025113761) (lf 129752707727386) (lf 123710025113761) (lf 123710025113761)) (lf 141304359002337))) (node (node (node (lf 1188963496369373188) (lf 3326257) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2751782921) (lf 1035951072684589152) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035209) (lf 127552476479496) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 8707908134668730171440) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190661) (lf 3309929) (lf 99516071190661) (lf 99516071190661)) (node (lf 61027123585039) (lf 13423181868) (lf 61027123585039) (lf 61027123585039)) (node (lf 1008921229322191048) (lf 8707863078881247084556) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 120960238452816) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1638595) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 6862945487022662680606) (lf 16711688377) (lf 16711688377)) (node (lf 8265136760400524181660) (lf 114359142055956) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139105067180253)) (node (node (lf 122608365609119) (lf 878304193461829676) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 9372063005305799114848) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 8560081971703559094304) (lf 15504007331) (lf 15504007331)) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 878304193998700596) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222010401) (lf 9445399573259522048008) (lf 35738222010401) (lf 35738222010401)) (node (lf 128108608643271) (lf 8707755003485306273824) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1206988891270258692) (lf 3440961) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 7181131823) (lf 94568200896536) (lf 7181131823) (lf 7181131823)) (node (lf 1695883) (lf 5682263784414951669772) (lf 1695883) (lf 1695883)) (node (lf 13503584176538449985582) (lf 114362497499206) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 1369129474381414440) (lf 116561118134336) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1098999269653364884) (lf 8117414147233648443406) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 9445804943405474496604) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663781805736280084) (lf 963877532842246168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 1026930677478359080) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 9445723839029763080212) (lf 123710025162911) (lf 123710025162911)) (lf 70927023726687))) (node (node (node (lf 1409392645) (lf 3195163) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821505688) (lf 109964250579008) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557105825) (lf 7674638242969750470664) (lf 106115557105825) (lf 106115557105825)) (node (lf 1621361843598295080) (lf 103365904662576) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 927837191354310794) (lf 3260753) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7315234829) (lf 125354795368476) (lf 7315234829) (lf 7315234829)) (node (lf 7449747535) (lf 96766418878476) (lf 7449747535) (lf 7449747535)) (node (lf 17248936169) (lf 1900648) (lf 17248936169) (lf 17248936169))) (node (node (lf 101715094446217) (lf 3408255) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366442524820) (lf 138553498501216) (lf 103366442524820) (lf 103366442524820)) (node (lf 6241869851) (lf 120955809267726) (lf 6241869851) (lf 6241869851)) (lf 8389615675)) (node (node (lf 121506840682637) (lf 1135014318951071772) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557187757) (lf 7084387488397454164012) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332689952801) (lf 8191147086930162090010) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841345))) (node (node (node (lf 10134560903) (lf 3326245) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 139651400097918) (lf 6912548903) (lf 6912548903)) (node (lf 12027736550504854511682) (lf 120955406614536) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742819) (lf 122057602613296) (lf 7315742819) (lf 7315742819))) (node (node (lf 46731190542357) (lf 3277151) (lf 46731190542357) (lf 46731190542357)) (node (lf 129754989985965) (lf 105564391079976) (lf 129754989985965) (lf 129754989985965)) (node (lf 14966972559) (lf 130851279847436) (lf 14966972559) (lf 14966972559)) (node (lf 1153052362330144944) (lf 140753327095916) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10404369013426366930962) (lf 13087637548) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639541) (lf 7895981168451274506268) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 87970862596116) (lf 53332555767837) (lf 53332555767837)) (lf 70926889607277)) (node (node (lf 52229017165839) (lf 109964250382376) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905906333) (lf 9298167925027583557696) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345474209) (lf 8560181047596826542106) (lf 141302345474209) (lf 141302345474209)) (lf 17249067233))) (node (node (node (lf 92919001325703) (lf 3359031) (lf 92919001325703) (lf 92919001325703)) (node (lf 3825541129) (lf 1144037459983581280) (lf 3825541129) (lf 3825541129)) (node (lf 127556839325832) (lf 8191345235418162102280) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429788191944845590572) (lf 122058407919676) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822122132367603810436) (lf 3260781) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403519221903) (lf 125355869110316) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 8117234003248553295886) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 129757136912476) (lf 8121131109) (lf 8121131109))) (node (node (lf 15944730714125) (lf 15033524320) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 7084324435803647606824) (lf 1531963) (lf 1531963)) (node (lf 9298167940976408625308) (lf 127553281785876) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224719069)) (node (node (lf 122606218043535) (lf 1008900880973979692) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 76974940848136) (lf 8523341871) (lf 8523341871)) (node (lf 7315693667) (lf 7305757417884556427296) (lf 7315693667) (lf 7315693667)) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516209176) (lf 1008913530995081268) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35737953509409) (lf 7674539163777948139528) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143297191) (lf 122056528871456) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3211591) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 163834346553388) (lf 13423018008) (lf 163834346553388) (lf 163834346553388)) (node (lf 1794187) (lf 8117234002149041668108) (lf 1794187) (lf 1794187)) (node (lf 17114718439) (lf 127556637229126) (lf 17114718439) (lf 17114718439))) (node (node (lf 13745439023113) (lf 3449251) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702697) (lf 138551351017536) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 1163278) (lf 47834326425623) (lf 47834326425623)) (lf 1693423836756607080)) (node (node (lf 103914654638235) (lf 1144021517937393688) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860061) (lf 9298167911833444024360) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 9445777882225291624468) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985951))) (node (node (node (lf 10000343173) (lf 3326235) (lf 10000343173) (lf 10000343173)) (node (lf 15167963299) (lf 1008913531800387648) (lf 15167963299) (lf 15167963299)) (node (lf 141300197630113) (lf 8560081958509419560968) (lf 141300197630113) (lf 141300197630113)) (node (lf 16712016101) (lf 1441840) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 3391829) (lf 1812111379) (lf 1812111379)) (node (lf 33538393350157) (lf 92369580261406) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 8191147079233580695564) (lf 5302181903) (lf 5302181903)) (node (lf 17248936113) (lf 122060555403356) (lf 17248936113) (lf 17248936113))) (node (node (lf 828750302635278484) (lf 3309953) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 134153036538004) (lf 139654620758136) (lf 134153036538004) (lf 134153036538004)) (node (lf 14967087323) (lf 140747018862606) (lf 14967087323) (lf 14967087323)) (lf 8255135803)) (node (node (lf 121508719730837) (lf 878307491057238046) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916399599773) (lf 1026930677746794540) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313249) (lf 8117414153830718210074) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590881))) (node (node (node (lf 11208351879) (lf 3244331) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 1135023667417153620) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489772093634) (lf 130851011411976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876643) (lf 140749300564016) (lf 876643) (lf 876643))) (node (node (lf 83418980732527781374738436) (lf 3375461) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (node (lf 184724396580942) (lf 120955675049996) (lf 184724396580942) (lf 184724396580942)) (node (lf 1153051262549885104) (lf 122059079008326) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 120407194820755) (lf 12080734260) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639529) (lf 1026930676673052700) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 8117360107336654782484) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889361469)) (node (node (lf 86441664369572614550798358) (lf 1026927928699289640) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401632412) (lf 1135030264822464608) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564941984) (lf 129752707727386) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751809))) (node (node (node (lf 900803497552822404) (lf 3522871) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318121824393) (lf 1117018065000661092) (lf 97318121824393) (lf 97318121824393)) (node (lf 745539) (lf 8560289124092278980616) (lf 745539) (lf 745539)) (node (lf 15906726061) (lf 140750105870396) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957885309060) (lf 3211631) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1071961176731410598) (lf 139649520484396) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698602707) (lf 6936669404126758780942) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 129757271130206) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069837) (lf 15436636262) (lf 51129237069837) (lf 51129237069837)) (node (lf 138001394393243) (lf 8412490009113151242280) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 108861583835156) (lf 69825498701855) (lf 69825498701855)) (lf 141304224522429)) (node (node (lf 8191210140627843104918) (lf 1116999921515298860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 78074452492296) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611234) (lf 8781496943784004911136) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 548869) (lf 548869)) (node (lf 18144022470681) (lf 878307492130979886) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 7674512142180183867400) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 122056528871456) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3195197) (lf 1155211) (lf 1155211)) (node (lf 828759099802173576) (lf 1144040762276560998) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679555) (lf 8781713103371979554824) (lf 1679555) (lf 1679555)) (node (lf 16980484269) (lf 122058407919676) (lf 16980484269) (lf 16980484269))) (node (node (lf 10268893331) (lf 3342703) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 13423247412) (lf 1450033) (lf 1450033)) (node (lf 1531287651155091538) (lf 96766553096206) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16980582645) (lf 140753058660456) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 17046790270) (lf 33537319477261) (lf 33537319477261)) (node (lf 137451705688218) (lf 6862972514117985091624) (lf 137451705688218) (lf 137451705688218)) (node (lf 105784551419033653416149022) (lf 127553281785876) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345131228))) (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 878307492936286266) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228421268019740704) (lf 6493974564656153624584) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1071983720075411622) (lf 8560280130087163756576) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1216014783430647814) (lf 3244363) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288702989) (lf 95667980976156) (lf 3288702989) (lf 3288702989)) (node (lf 14027432077) (lf 84671790792716) (lf 14027432077) (lf 14027432077)) (node (lf 140203773485231) (lf 120960238452816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330428900450345598996) (lf 3219847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953460905) (lf 123159530176596) (lf 12953460905) (lf 12953460905)) (node (lf 118211594469526) (lf 130851414065166) (lf 118211594469526) (lf 118211594469526)) (lf 1153058410180968632)) (node (node (lf 103914386186381) (lf 810733699330375708) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311901) (lf 9298275998224501112872) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 87971265249306) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1153061709118554302))) (node (node (node (lf 1543577607) (lf 3211553) (lf 1543577607) (lf 1543577607)) (node (lf 1315079681447624708) (lf 1135014321366990912) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 9445602263833815416992) (lf 103363220307976) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712016073) (lf 130853695766576) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161191059) (lf 3539287) (lf 14161191059) (lf 14161191059)) (node (lf 7315234829) (lf 123155906297886) (lf 7315234829) (lf 7315234829)) (node (lf 14966989007) (lf 8560136003903971360780) (lf 14966989007) (lf 14966989007)) (node (lf 17248919761) (lf 127558247841886) (lf 17248919761) (lf 17248919761))) (node (node (lf 32437673631771) (lf 13087506460) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 6346391615862070296604) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 6936669407425293664276) (lf 16846151899) (lf 16846151899)) (lf 17114816747)) (node (node (lf 8117414155484147122316) (lf 1144021518340046878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472885) (lf 9298185928430976794668) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490653) (lf 120956614574106) (lf 141302345490653) (lf 141302345490653)) (lf 14167680482238421270592))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 1117010368419266646) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035271) (lf 8191291192222633558024) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 8560289146082511536176) (lf 16846282987) (lf 16846282987))) (node (node (lf 86321931657349) (lf 3424615) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449600047) (lf 98967589650476) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 140746884644876) (lf 14027432137) (lf 14027432137)) (node (lf 2007251) (lf 8781641079862801956934) (lf 2007251) (lf 2007251))) (node (node (lf 8043618171440365453450) (lf 12886040640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218653) (lf 8560136008302017871892) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768237)) (node (node (lf 122606352326807) (lf 878297596391964716) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 9371972933313251541088) (lf 4362592303) (lf 4362592303)) (node (lf 7181492323) (lf 96767761055776) (lf 7181492323) (lf 7181492323)) (lf 17248821441)))) (node (node (node (node (lf 1161964988953313284) (lf 3244301) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 53330676293663) (lf 1035935128356700206) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356260897) (lf 8559955857719852957704) (lf 35738356260897) (lf 35738356260897)) (node (lf 61029808136231) (lf 140748226822176) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 147336437276676) (lf 3350935) (lf 147336437276676) (lf 147336437276676)) (node (lf 1044936280432255112) (lf 1144052856904466556) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1695939) (lf 78074720927756) (lf 1695939) (lf 1695939)) (node (lf 69826438291503) (lf 140750105870396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 3424627) (lf 10671546515) (lf 10671546515)) (node (lf 11215908654132681343016) (lf 125356808634426) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134155184283858) (lf 8191147080333092323342) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549861) (lf 8560289170271767347292) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 878297595049787416) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 8265006128515753967656) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862875) (lf 8560280123490093989908) (lf 140202833862875) (lf 140202833862875)) (lf 9335178535360133824700))) (node (node (node (lf 872488965) (lf 3408153) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 1116999922454822970) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 8560009900915381501960) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500754985) (lf 9445777888822361391136) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 783713206178758790) (lf 3178833) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 892973) (lf 13423050780) (lf 892973) (lf 892973)) (node (lf 1062970472298815628) (lf 87970325725196) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17248936173) (lf 140751448047696) (lf 17248936173) (lf 17248936173))) (node (node (lf 88520954929289) (lf 3441021) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716799950966136852) (lf 125359358771296) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6376104027) (lf 8560181040999756775438) (lf 6376104027) (lf 6376104027)) (lf 2056315)) (node (node (lf 103914654638229) (lf 1026927927893983260) (lf 103914654638229) (lf 103914654638229)) (node (lf 95507501207548606221221916) (lf 7084360466799689891884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329693) (lf 7305703371390492999706) (lf 70925010329693) (lf 70925010329693)) (lf 2105473))) (node (node (node (lf 2617368583) (lf 3195173) (lf 2617368583) (lf 2617368583)) (node (lf 1315106070263595012) (lf 126457260564582) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1728707) (lf 108860778528776) (lf 1728707) (lf 1728707)) (node (lf 9150634525732254580904) (lf 114361021104176) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1220629) (lf 3293533) (lf 1220629) (lf 1220629)) (node (lf 130304007577741) (lf 95668786282536) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 120955675049996) (lf 16040714439) (lf 16040714439)) (node (lf 17248886961) (lf 130857453863016) (lf 17248886961) (lf 17248886961))) (node (node (lf 10404224882845128286226) (lf 13087604776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465954029718) (lf 8412471988117571960860) (lf 104465954029718) (lf 104465954029718)) (node (lf 9224371956933029675162) (lf 8559982885914686996500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846119099)) (node (node (lf 52229017165851) (lf 878300894658461736) (lf 52229017165851) (lf 52229017165851)) (node (lf 103915996946589) (lf 1117002671636545600) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490593) (lf 130852219371546) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002305))) (node (node (node (lf 1188972292462395396) (lf 3375413) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3825606697) (lf 1117015862219309152) (lf 3825606697) (lf 3825606697)) (node (lf 127557309112518) (lf 129751499767816) (lf 127557309112518) (lf 127557309112518)) (node (lf 1639378441399517284) (lf 108864268189756) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 117110136316053) (lf 3178861) (lf 117110136316053) (lf 117110136316053)) (node (lf 91277957943850287122137102) (lf 116559775957036) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 8707908114877520871436) (lf 5839167571) (lf 5839167571)) (node (lf 137455329886418) (lf 127557308317776) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 18143888236557) (lf 14228217940) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 8265006123018195828766) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344028) (lf 1212436) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139105067180221)) (node (node (lf 87421577519247) (lf 878307491996762156) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 9372081019704308629600) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 8707655924293503942688) (lf 15772442787) (lf 15772442787)) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 878307492533633076) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221944865) (lf 6493947543058389352456) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777095) (lf 114359947362336) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (node (lf 163831125229612) (lf 95667712540696) (lf 163831125229612) (lf 163831125229612)) (node (lf 1794243) (lf 5903624713299868942348) (lf 1794243) (lf 1794243)) (node (lf 16040943847) (lf 1622086) (lf 16040943847) (lf 16040943847))) (node (node (lf 14429642887) (lf 3375481) (lf 14429642887) (lf 14429642887)) (node (lf 97318524526761) (lf 117660629778496) (lf 97318524526761) (lf 97318524526761)) (node (lf 134155184283796) (lf 8560136005003482988558) (lf 134155184283796) (lf 134155184283796)) (node (lf 16443547829) (lf 8781695136252470034526) (lf 16443547829) (lf 16443547829))) (node (node (lf 85837127663781805736280076) (lf 1008913529116033048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 1035937876733116456) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 8560289130689348747284) (lf 140202833862815) (lf 140202833862815)) (lf 69826438225983))) (node (node (node (lf 106501) (lf 3244315) (lf 106501) (lf 106501)) (node (lf 1008911880453079196) (lf 954870336271843392) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197728433) (lf 96766150443016) (lf 141300197728433) (lf 141300197728433)) (node (lf 16712016103) (lf 8707709976285125509168) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574514024582) (lf 3293521) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094042157) (lf 136349911810076) (lf 4094042157) (lf 4094042157)) (node (lf 5436465167) (lf 7305703363693911605260) (lf 5436465167) (lf 5436465167)) (node (lf 16040927441) (lf 1933420) (lf 16040927441) (lf 16040927441))) (node (node (lf 101715631349897) (lf 3441023) (lf 101715631349897) (lf 101715631349897)) (node (lf 134153036562613) (lf 139653010145376) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087579) (lf 122055320911886) (lf 6376087579) (lf 6376087579)) (lf 8523833435)) (node (node (lf 121508719763613) (lf 1144021518205829148) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557187741) (lf 9297996777246626889772) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329633) (lf 8560081968405024210970) (lf 70925010329633) (lf 70925010329633)) (lf 70927023808609))) (node (node (node (lf 11208302727) (lf 3457321) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 963886881576763476) (lf 6912598055) (lf 6912598055)) (node (lf 12027664488512300269574) (lf 122054918258696) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8255283307) (lf 127555160834096) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801155093) (lf 3318163) (lf 46732801155093) (lf 46732801155093)) (node (lf 129754184654988) (lf 13423149096) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714383) (lf 140746884644876) (lf 16040714383) (lf 16040714383)) (node (lf 1071986469257216176) (lf 140753461313646) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 87421711769747) (lf 11678081070) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543145) (lf 8264916049926136627228) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 8117288049742616723476) (lf 68725987057693) (lf 68725987057693)) (lf 68727732019293)) (node (node (lf 52231030448159) (lf 954870334661230632) (lf 52231030448159) (lf 52231030448159)) (node (lf 7084401006900703232156) (lf 9371954901322555981888) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345375905) (lf 120956614574106) (lf 141302345375905) (lf 141302345375905)) (lf 17249067201))) (node (node (node (lf 110512261111941) (lf 3408183) (lf 110512261111941) (lf 110512261111941)) (node (lf 7046766601) (lf 1144037459110920259) (lf 7046766601) (lf 7046766601)) (node (lf 127557309112456) (lf 8560280116893024223240) (lf 127557309112456) (lf 127557309112456)) (node (lf 1639378441399468076) (lf 127555966140476) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7822230220957885309074) (lf 3309933) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403384938639) (lf 126455380754476) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 8707529813608332689422) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 130856648556636) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025429) (lf 15033983072) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124059) (lf 900814494748737576) (lf 4094124059) (lf 4094124059)) (node (lf 1826911) (lf 129752305074196) (lf 1826911) (lf 1826911)) (lf 141304224719037)) (node (node (lf 122608365592719) (lf 1008913530458210348) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 5460875831733246869512) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 103364830920736) (lf 7315726437) (lf 7315726437)) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 88521357631641) (lf 1026927929504596020) (lf 88521357631641) (lf 88521357631641)) (node (lf 70922862469153) (lf 84671522357256) (lf 70922862469153) (lf 70922862469153)) (node (lf 1071984270166999238) (lf 127554087092256) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 918828892453707914) (lf 3227975) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 163834346553390) (lf 125354526933016) (lf 163834346553390) (lf 163834346553390)) (node (lf 1925259) (lf 5903651734897633214476) (lf 1925259) (lf 1925259)) (node (lf 16040911023) (lf 129755660517446) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143619768329) (lf 3473785) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460911) (lf 139650862661696) (lf 12953460911) (lf 12953460911)) (node (lf 1540282755446358038) (lf 120955809267726) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 13872528070710125199416)) (node (node (lf 121506840682651) (lf 711654512359882780) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977645) (lf 9371954888128416448552) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194702) (lf 8781713109969049321492) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887647))) (node (node (node (lf 10000375941) (lf 3490077) (lf 10000375941) (lf 10000375941)) (node (lf 3557138473) (lf 1026927930309902400) (lf 3557138473) (lf 3557138473)) (node (lf 7121298999747529801888) (lf 8707655911099364409352) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15638241481) (lf 120958090969136) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570207763) (lf 3359063) (lf 5570207763) (lf 5570207763)) (node (lf 59927477755949) (lf 94568603549726) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449862223) (lf 8560081960708442816524) (lf 7449862223) (lf 7449862223)) (node (lf 16040730801) (lf 127558113624156) (lf 16040730801) (lf 16040730801))) (node (node (lf 828746454143238280) (lf 10201686040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516153) (lf 139654889193596) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 8707854072781503954958) (lf 14832853203) (lf 14832853203)) (lf 17114833147)) (node (node (lf 121508719730829) (lf 954870333990141982) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021037) (lf 1035937877001551916) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010214945) (lf 8781496940485470027802) (lf 70925010214945) (lf 70925010214945)) (lf 70926889590849))) (node (node (node (lf 13355835527) (lf 3260715) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 1144030866671910996) (lf 15503532199) (lf 15503532199)) (node (lf 7896134315035445444742) (lf 140746616209416) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 8191345257408394657840) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371656237060) (lf 3391845) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (node (lf 22549241934) (lf 122055186694156) (lf 22549241934) (lf 22549241934)) (node (lf 811091) (lf 127556637229126) (lf 811091) (lf 811091))) (node (node (lf 120409073901723) (lf 13087703092) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 9150593952646429409308) (lf 8120639513) (lf 8120639513)) (node (lf 123709890977949) (lf 103364025614356) (lf 123709890977949) (lf 123709890977949)) (lf 68727329366109)) (node (node (lf 88521357615247) (lf 1035935127954047016) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298010295745849426076) (lf 1035953272043389028) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9445746397716005126304) (lf 130852219371546) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249050849))) (node (node (node (lf 900812293645844612) (lf 3359035) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128104447402121) (lf 1135032463510175844) (lf 128104447402121) (lf 128104447402121)) (node (lf 876611) (lf 8707863076682223829000) (lf 876611) (lf 876611)) (node (lf 139104127639725) (lf 108864268189756) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 3244399) (lf 1237015) (lf 1237015)) (node (lf 1071953480082833550) (lf 105564793733166) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134419) (lf 84671925010446) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 130856782774366) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569883) (lf 16644137080) (lf 51131384569883) (lf 51131384569883)) (node (lf 104466222637210) (lf 8486276985408123666472) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825364451415) (lf 8560181044298291658772) (lf 69825364451415) (lf 69825364451415)) (lf 139104664527069)) (node (node (lf 8191210140627843104910) (lf 1135014320024813612) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 8559928836122088685576) (lf 17114341567) (lf 17114341567)) (node (lf 129757943210210) (lf 108862389141536) (lf 129757943210210) (lf 129757943210210)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 155655) (lf 155655)) (node (lf 35736342749213) (lf 963877534318641198) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325167) (lf 81372987424776) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 127554087092256) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1171595) (lf 3277117) (lf 1171595) (lf 1171595)) (node (lf 1044936280432255142) (lf 1135043458626453624) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1794253) (lf 9445795890026731372552) (lf 1794253) (lf 1794253)) (node (lf 9298226494919463764140) (lf 127555966140476) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 3482023) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622121) (lf 138550545711156) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 7305703364793423233038) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 130857722298476) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521677) (lf 17047249022) (lf 51129505521677) (lf 51129505521677)) (node (lf 1548349) (lf 7084387486198430908456) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664121374) (lf 129752305074196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345131196))) (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 123708011454623) (lf 954870335869190202) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228420168508112928) (lf 87970057289736) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1908841) (lf 8781641058972081029152) (lf 1908841) (lf 1908841))) (node (node (lf 1216014783430770703) (lf 3260747) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7315267629) (lf 98966515908636) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 8117261023746805940236) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452463) (lf 122059750096976) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428900450345598984) (lf 3375485) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864788446912544936) (lf 138552693194836) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122060220711062) (lf 140747018862606) (lf 122060220711062) (lf 122060220711062)) (lf 140754200461496)) (node (node (lf 121506572230797) (lf 837755297094647836) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810925) (lf 9372062974519473537064) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 8117288053041151606810) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1153061709118423230))) (node (node (node (lf 2617319431) (lf 3277089) (lf 2617319431) (lf 2617319431)) (node (lf 1315106070263595048) (lf 1144019867797536832) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 581699) (lf 8191201120230085984264) (lf 581699) (lf 581699)) (node (lf 16712016041) (lf 108863462883376) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403111059) (lf 3178845) (lf 10403111059) (lf 10403111059)) (node (lf 59927477723149) (lf 125354929586206) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040730831) (lf 108861046964236) (lf 16040730831) (lf 16040730831)) (node (lf 17248919729) (lf 129757271130206) (lf 17248919729) (lf 17248919729))) (node (node (lf 50031738724379) (lf 10604339230) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564839) (lf 6346436651858344083484) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 84672327663636) (lf 14967070875) (lf 14967070875)) (lf 17114816731)) (node (node (lf 8117414157133615890572) (lf 878296496611885096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557073053) (lf 8265006131814288850990) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025212065) (lf 122056126218266) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002361))) (node (node (node (lf 22541666164743) (lf 3211569) (lf 22541666164743) (lf 22541666164743)) (node (lf 15503515783) (lf 1144031966183538774) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614601) (lf 120955406614536) (lf 114912455614601) (lf 114912455614601)) (node (lf 1126030764565946594) (lf 8707863098672456384560) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 99516339658901) (lf 3457383) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468943) (lf 102266124582956) (lf 7449468943) (lf 7449468943)) (node (lf 15101206733) (lf 8707854071681992327180) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 9445723866517553774662) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539877081226) (lf 13087801408) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 9371981903129110954012) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 8707709960891962720276) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768221)) (node (node (lf 105014166282383) (lf 878300894926897196) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 9371981940512506298464) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 8117360113933724549152) (lf 15772459235) (lf 15772459235)) (lf 9482770506747171569856)))) (node (node (node (node (lf 1106053) (lf 3260685) (lf 1106053) (lf 1106053)) (node (lf 35736342732825) (lf 1116999921649516590) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356162593) (lf 8707529810309797806088) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208364209916567371814) (lf 108862389141536) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 147337511018500) (lf 3375425) (lf 147337511018500) (lf 147337511018500)) (node (lf 3959808045) (lf 85772107743256) (lf 3959808045) (lf 3959808045)) (node (lf 1794255) (lf 8190993956846249820172) (lf 1794255) (lf 1794255)) (node (lf 13503584176538450182222) (lf 8707908141265799938108) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642899) (lf 3473779) (lf 14429642899) (lf 14429642899)) (node (lf 1369121227842879528) (lf 138550948364346) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 120960574963860) (lf 8560081961807954444302) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980549845) (lf 9445732885811436437596) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569877) (lf 878304192119652376) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 9150449844055423057960) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195679) (lf 8707854076080038838292) (lf 123710025195679) (lf 123710025195679)) (lf 9445872510601273245884))) (node (node (node (lf 1409359877) (lf 3490073) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 1135014320964337722) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557171377) (lf 96766150443016) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738601) (lf 8781713116566119088160) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927828394254614662) (lf 3211601) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4094009357) (lf 116558702215196) (lf 4094009357) (lf 4094009357)) (node (lf 5436465223) (lf 87970325725196) (lf 5436465223) (lf 5436465223)) (node (lf 16040960209) (lf 1802332) (lf 16040960209) (lf 16040960209))) (node (node (lf 88520954912905) (lf 3359103) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916265447573) (lf 126458870415456) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869907) (lf 114358739402766) (lf 6241869907) (lf 6241869907)) (lf 8523849851)) (node (node (lf 121506840682645) (lf 1116999920441557020) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899919622172) (lf 8264952087519248678956) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051105) (lf 96767358402586) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841401))) (node (node (node (lf 4764852231) (lf 3227941) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 136352865214584) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 114358336749576) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 8560226095687728234544) (lf 1925227) (lf 1925227))) (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (node (lf 130304812884109) (lf 98967321215016) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893165199) (lf 122055186694156) (lf 13893165199) (lf 13893165199)) (node (lf 15638077617) (lf 140753058660456) (lf 15638077617) (lf 15638077617))) (node (node (lf 10404368998033204142098) (lf 11543863340) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543157) (lf 8486258964412544385052) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8707556838504631844884) (lf 1810525) (lf 1810525)) (lf 9372081034554964132026)) (node (node (lf 18144022421519) (lf 878304193193394216) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100905971885) (lf 1135017070146060352) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345474257) (lf 140747824168986) (lf 141302345474257) (lf 141302345474257)) (lf 17249067257))) (node (node (node (lf 1188972293469052934) (lf 3391797) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288670217) (lf 1117015865977405536) (lf 3288670217) (lf 3288670217)) (node (lf 114362699792520) (lf 130851011411976) (lf 114362699792520) (lf 114362699792520)) (node (lf 1639370194860933164) (lf 1540156) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117110136348821) (lf 3195245) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524477583) (lf 117659287601196) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 8781695091172493295628) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 122060555403356) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 14228676692) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 6641602578033813061672) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811278492) (lf 120956211920916) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139105067049149)) (node (node (lf 105014032031887) (lf 109964250415148) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 6493884492663606050824) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 8781442900588476366880) (lf 1876069) (lf 1876069)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 1138823) (lf 1138823)) (node (lf 10625756950164884652056) (lf 109964250480692) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862567473) (lf 6936669400828223897608) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608413863) (lf 9445669802431304302624) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774704907278172292) (lf 3547567) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 163834346455084) (lf 102264782405656) (lf 163834346455084) (lf 163834346455084)) (node (lf 1925315) (lf 6936642381429482881036) (lf 1925315) (lf 1925315)) (node (lf 17114718443) (lf 120959567364166) (lf 17114718443) (lf 17114718443))) (node (node (lf 7895918115861830975622) (lf 3408249) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702701) (lf 123158187999296) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 108861181181966) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 8781713156148537688168) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521223397525) (lf 1116999920173121560) (lf 88521223397525) (lf 88521223397525)) (node (lf 33539064438813) (lf 1117002670025932840) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245099679) (lf 8707863083279293595668) (lf 122610245099679) (lf 122610245099679)) (lf 14093889002893577404478))) (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 1008911880453079192) (lf 963877535526600768) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197728417) (lf 8117360100739585015816) (lf 141300197728417) (lf 141300197728417)) (node (lf 15638257865) (lf 108863462883376) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 3342673) (lf 1204243) (lf 1204243)) (node (lf 3288702989) (lf 138548935098396) (lf 3288702989) (lf 3288702989)) (node (lf 6375989319) (lf 96766418878476) (lf 6375989319) (lf 6375989319)) (node (lf 16040927409) (lf 1949806) (lf 16040927409) (lf 16040927409))) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098981675520925844) (lf 138553766936676) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6107586587) (lf 127552879132686) (lf 6107586587) (lf 6107586587)) (lf 8523833403)) (node (node (lf 103914386137229) (lf 878300893987373086) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399665325) (lf 9298023798844391161900) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010313297) (lf 8781442897289941483546) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808577))) (node (node (node (lf 13355786375) (lf 3162411) (lf 13355786375) (lf 13355786375)) (node (lf 11342766243) (lf 1026937276360065108) (lf 11342766243) (lf 11342766243)) (node (lf 12027736546106338197510) (lf 127552476479496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 893035) (lf 129754184122416) (lf 893035) (lf 893035))) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062952877965025420) (lf 116559507521576) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 108861046964236) (lf 1712209) (lf 1712209)) (node (lf 1153052362329948336) (lf 114362497499206) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 102815008792731) (lf 11677491246) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 900818891990007836) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 96766955749396) (lf 68725718556701) (lf 68725718556701)) (lf 70926889492573)) (node (node (lf 34636696870927) (lf 963877533915988008) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808194401697964) (lf 9371981922920320254016) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1153045214564942032) (lf 122056126218266) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249050873))) (node (node (node (lf 110512261243017) (lf 3424567) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128457) (lf 1144037463741677664) (lf 57727649128457) (lf 57727649128457)) (node (lf 745551) (lf 8707854069482969071624) (lf 745551) (lf 745551)) (node (lf 15906726117) (lf 129754989428796) (lf 15906726117) (lf 15906726117))) (node (node (lf 7822230218758660702340) (lf 3342701) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131404458745999) (lf 136350985551916) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 8781316789903305113614) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 140752253354076) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069845) (lf 15301959780) (lf 51129237069845) (lf 51129237069845)) (node (lf 11585104751533025091610) (lf 7822194198753371848744) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 69825498701911) (lf 130851816718356) (lf 69825498701911) (lf 69825498701911)) (lf 141304224653533)) (node (node (lf 7010483411371519295630) (lf 1026927928967725100) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 78074452492296) (lf 12953575611) (lf 12953575611)) (node (lf 7852630117) (lf 8117414157129253093408) (lf 7852630117) (lf 7852630117)) (lf 3326211)))) (node (node (node (node (lf 1204363) (lf 3326223) (lf 1204363) (lf 1204363)) (node (lf 106113677910173) (lf 1116999922052169780) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241712) (lf 8559982879317617229832) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1071984270166999206) (lf 129753110380576) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7527046286980775231620) (lf 3293511) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226382986) (lf 6493947545257412608012) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 17114718415) (lf 130855172161606) (lf 17114718415) (lf 17114718415))) (node (node (lf 18143619751945) (lf 3506553) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 15302459492) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 122055320911886) (lf 122609976631495) (lf 122609976631495)) (lf 1693423836756607032)) (node (node (lf 86322065875085) (lf 774704902311346204) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977629) (lf 9298185926231953539112) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 9445804903823055896596) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358756543))) (node (node (node (lf 81373256810629) (lf 3440927) (lf 81373256810629) (lf 81373256810629)) (node (lf 6778363945) (lf 1035935129564659776) (lf 6778363945) (lf 6778363945)) (node (lf 9445602264933595545776) (lf 8781442887394336833544) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638241449) (lf 122057602613296) (lf 15638241449) (lf 15638241449))) (node (node (lf 10109185061857406386195) (lf 3408215) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 59926672416781) (lf 95668115193886) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989263) (lf 103363488743436) (lf 6375989263) (lf 6375989263)) (node (lf 17248919785) (lf 129757136912476) (lf 17248919785) (lf 17248919785))) (node (node (lf 828750302635278472) (lf 13087473688) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1396149973103722518) (lf 6641530511643681980440) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 16846135515) (lf 9445723835731228196878) (lf 16846135515) (lf 16846135515)) (lf 16980599019)) (node (node (lf 8117288054694580748428) (lf 963877533244899358) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 8412724198492798189612) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 108861986488346) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70926889394241))) (node (node (node (lf 13355901063) (lf 3309867) (lf 13355901063) (lf 13355901063)) (node (lf 11745419427) (lf 1008923977362178134) (lf 11745419427) (lf 11745419427)) (node (lf 8486430125394151096454) (lf 108860778528776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726115) (lf 8560280138883256778800) (lf 15906726115) (lf 15906726115))) (node (node (lf 86321931657363) (lf 3457381) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719375) (lf 136350717116456) (lf 3288719375) (lf 3288719375)) (node (lf 184724396580942) (lf 127552744914956) (lf 184724396580942) (lf 184724396580942)) (node (lf 1666398940121808978) (lf 129755660517446) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 6862900449933387776138) (lf 12483387450) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 9371954881531346681884) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766813) (lf 7305757411287486660628) (lf 139103053766813) (lf 139103053766813)) (lf 68726792364093)) (node (node (lf 105014166282395) (lf 1116999921246863400) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 1117018065336205412) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564843680) (lf 8560289133987883630618) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 17249050817))) (node (node (node (lf 7379454317793297612932) (lf 3391803) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222793) (lf 1144039662764933220) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 9445732839631948070920) (lf 876635) (lf 876635)) (node (lf 16980484325) (lf 8560181066288524214332) (lf 16980484325) (lf 16980484325))) (node (node (lf 2080579607) (lf 3260783) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176731410574) (lf 13423198254) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698569875) (lf 84671925010446) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 140752387571806) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888187405) (lf 16644595832) (lf 18143888187405) (lf 18143888187405)) (node (lf 137451705696443) (lf 9150359772062875484200) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909938719) (lf 114359142055956) (lf 52232909938719) (lf 52232909938719)) (lf 139104664527037)) (node (node (lf 8191210140627843072142) (lf 1144021519279570988) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 8707502788712033533960) (lf 12819325103) (lf 12819325103)) (node (lf 134155989721314) (lf 114359947362336) (lf 134155989721314) (lf 134155989721314)) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p30551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4610180111f7236c20fec2031faa1782008c791040628e44dc8e5b0b7616d41018089010e083410984190f82394c7288e330022270409d81bb03fa26724e0c37112ee270251ccfdf1471291e1b88f589373291c65c89b8948f02240438107126607dc2048a469b6332e44a34d0d8b460ed264fc089010e0fec08981f692ab191c7fc49319fbe2592105c3fd0faa110a010c93112e636c40108955041624f24aac3b5004236c44988203193e3f721dac2030112021c0fc8d0c8417021c10180890416251c4bb83fb087a07dc1e383b50696253c4af82f9051e255264fc369002203a409d402192621d4400bc49b091625042b78c9e8023008c0108011002e124c0858f909fbb24c44b987510936122c2b4896d0aa239426d8c931040625cc4b287bf1fbe3f7410a821312ee24f44a081071ff604ea498c931197302240438d0b039636ba498c931128d327e04480851972327c0c38db09fdb05141bb493192623fb43f289649fdb080c498893312c925de044808712d30d141a081f6926702240438fec9263080c4988e5b0f6624cc7dc8984926725a44a349318f5a25a44bb82030112021404389471f7207e42ba89850e5e24cc1f48799127a24bc10783571262250444781c3070e107a499c9850e5e0224101808703f215d4042810703ee0d041f084010276257c7fd8799071e2504499892b10fe0ddc65cc16d02e232e27fdc089010e041c0fb83e103f215d44c28fef0e5e1e644478db3926224ba4b4c9770816080c044808503920f9c4b487ad1fb6081c0e181bf070e033407380e912b625b41a78703065a224420f496992ee36cc27489689b67080c2f049779ff636cc2e28e5b1fb61ef44be83711f1a1c9c323863b0e16252c4bb824112b536ce7fd8d0d928e33e6044808719f236cc0e58d0c99f3022404381cd03a633e27fdc2030112021c7dc81f90b8a396c3d989849ff30dbc3924ff78a6a07640a74ff5845a11027f9c0bb029d3fc60468003029d3fbe0448087020e039c0fb895b08020fec4af8f1b12c93fb61fd8443068a07da7f5c14f1fd33d044044fe78c9629b27f2c1131fc713d42924fe1913a244c40c4fdf8406022401180210022005c24980871fba07e42cd840903ee3e444b9821512793f764a3820d12e53f6e4a38209127921c648d88709fb30354196487d926221f27ebc40505f13f562b282079282081c4a34fd382f6351a7e8c63904b93f3e4b2897d0f6e261212ec25d0c413f3606a8d729f973eac19646438c861c927e4c70d0cfe1e127e3c3fb08853f161b787050c8e1c927dac6e90f1129ce1b383fd064a10fa520ca73148122f67dd88bc94e73ed45394fc3831e329a7e0c73d0f45081e10389649f7f24ac45d4fbd82ee368a7ddc93112293ec61ad8fb090ab241c42a4fb98112021c2ca81f89f6f1a143c54a73948e1f0453949199126246c48c4fb58f6a1edc51c4fb38e7a1e1a7d8c2790e422154483891c9f5f0d7c19b4fad8d0a0b5a7d5c86f122d07f620481f683f307e41a481fc9f5305dc64e4d63901624944224d458e1a19fc2fd86e70f0922566a2817b1ac51fee3fd889491cf241c47349098e160d94392482d925620b23fec7fd12121b7a448c89110df24ac4374fa78e921e9a439c7fd10e60cfa470c93111c13e96132869d0c45350e0c38d429aab1c5419c482f82f605b46aa47f98ff220ba7d1c7490dd93e8672187571c793c9e3a48f269f3f0acc32b86709f3b24c445e42ff8e7a1e9217ec2fd068e0bfa7cdc1af04713d3e27a85108f1f15040b0478b8f1e1b843c546038e860e0a2fec70f0f1910961f28425067e3d3c447444584c217ac30f41418bfa1b8c301413982820d1409c4441888a0d042204b8f97222e343da8b8e9f3304fc09e8f97835623ae042803d01311fd63fa88ea9f2b0d1c21f4a89895200f40dc809890c70dac39542ed85da0cfc431891b10ed117e225845e94db0dbc3954a41951229b43dc8a408a2b0d9c1b682368a1f143c3728514851b1b84374850c85130a241a1828c9f270dbc3944f91820e04142cf849b00513e3e07685109f1b0dc43954f8b86e21ca27c4c08701613e1e38387229f0b00d415b8f83811e3e061878f7f901624944334f7d810e02bc058807d00f6044c202836d1e513cde0428f369ef7248c42b4d8b823e362a7bcc55b1eef203c465c90111953dd60e58f73809e12ec0514f71806209d4036485f8fea217a7b7c65d093d214646a88509edb1df43764f6b9e7a0a5a7b4c92510b13d9e0278f6585c602927b1c0a51e7b3cf442c4f618a8e127a3f7c0350fdd3d7e1378f5d809201b27adc65905c20a5a7acc7050e4d3d5e140807c9eab0db41434f5386d2110a427c51d0dbe22fc495890a8fdf092442787ef101a023a44cc92311313d4632b866e90db0cfc4368f4f926221ca7a6c11f042d3d2e42b892310113d2602780a49e5b102439e8f2c9e8f029423c82969e8b20247a1c923102904b6096834c9e83248c4184f3f90663cf649288169e770b9c14b4f3991ea23544084f37894a026a79ac913109d3cce26480b09e6317d433748d791b2235a797c4ed0a393cb62ca87cb0f4d3cae06f80e500513ca612e834c9e4f100c1c24f2588061d241c04f2387ce083421246a78d4e3c8613286249e3f042c2914f1d80be118a78dc34f0712107a78cc5e30c1d) (ReplayFast.packedGroup 6 0x25a230c44b08c11176225845c815f021c0574f33810e3cca04dc085013502660428098816313540584a8989923ee2480c7d71f8923fe0428a8891a723fc48088d29fd705cc05d8feb012541ee266849ea0c714fc831442b825e413c13f827b126e10ac1184fbb810e3eea83cc483091e15aa83bc2ef0699240e46a8902a0eb1e4c349442b926e021c2158319069a016405650738bea19d2838c801102e01ac0518119039208ca837c05300aa0d326d8c085095236c280ac085095206cc80a506d8bea2c7a403c88d100d020e457880b01190206040800f010541ae3af855aa0d3012464f48bb88ee22ea058c08700b60bd4058506786c203c2832c4f70a99418e29e86eca0770a0c1a6487b90be20e2423c33f112e21ea419c9251065201610d806f100a211a6fbc0870a8e07c481d4da19b4232ac6508171198536866d0816d030e36ea6d0cdf702f63682830c80110172494405505f883a1d5c58d505d889a127a82dc41d1d1939ee73887571cf53e460448f90a0b328ec52487b51485415e29d856aa07740ec0b04fbb83ba3eea82ac7470f4d414e3af8670a0a300b413b808f1efe0c4a5d2cba517361ed45d4504f80a200ec03c504da03215ba825c4010701327664e818502de06246534c9da09606440be8c9ca09732c40bc8da6a0931d6c7795047963a2c5c3da8b18a08b0b4c79b50438b76156a812c6ed204a113c24f504186860bea81fc4150621239648d88e490d72234435490b92161b7a81ec375183540ee00c80ae90832364420503985b6072405948059202201281bc107127923be46488ae904f23bc49288ae80e32494413406f80e200040375035823208da819c6b91dc540c62ce902f82261492414c913105140b605d81529183246c460502b84b20bea7fdc0870b3e02bc27a8ffa90d302444348810a00712a40429002906320c449188428f9714ec3e5502980a200e403e5027916e21264468848a04b199433186eca047010403540b3810e02ca7efc415043122ee7ef837510ba20dc0a8482d905a22ea810c0bb01b1407e25085d109d5400e0d99002a03b009424f496d8b9a25b280dc7a10b4540663a1837ea02f113c376501580720262809c86710b3249442c8296a0230b7c188500f90ce22164928884a01b0da421e500b8b5a156a7efc4791fbd40267bd88eca00f11dc7f95005825e01ea801c2d30139400616d82969fff01447c448879202221a409c88d10253ff62de84e09fdf2404423486991aa21a47f7485790ae248c43248c9924a23227fdc0590a493fe62d085430a493fc60438f83001e02ba7f7c26f06253f7e1ba82989fbb14ec3ce85c50b453f6e38787869f4f02147d34fd58312156a7e7c0891f77030c3c74fb9810e3e9a47ac02d11e93e9e02880ae9f23030c2a381609f0712a40438db183660262686c02d011d33e62708a418626270e4bb88b491eb11e44e1448b948212c425a88f50b7a122c7584a39836a08e2245c48b00ba346a245c48b0906380451c8d1a91eb23d475c4c9f805a01b247ac8f5148312bc74a4837920220da4b2c5b91de9257e0bc896491eb23d44af4965858e0244404892310620dd40a8495f92be12a4665495f92be12d42d484870906259468d879d0b4607a475789b98b7238024b6c79d0b4523d625a88f51a351da63b487750dd923d62d4847712be25b423c8487090625943ce85a303d207c464f81c900ba120c6e18eb502da23d44dc86b31d66122424186a905e6290471d4c9f8d6612242418e07193e1aa416d82f31bc232e61388f84993f017424189b894830afc79848f591da23d449188d5106220447f84a3983d202ba4e1c9c1011d233633885a51199270679c867093731a747c4499d9dde16e470d4985826a01ea4c0c4b51a6925f601682771f0525b64b684a71d5e16dc75c497791aa21a24b6c6ad12cb12cc75b495f89623ac24adc1e90b3d007e00f80130956027a4a3c283026601fa4a0c03302fe023249ec07d00f60db409d493783c6079c1a649338b721382498c03301263ce433745a591aa23d22d0c5a5091e168234fc4910932167a2c6c7470fa616343d146978d3e1a5c24f492f821e148a455c4031f4d22461db8334866f039c1b18336902b01ac401c81512461ffa3f0c345068208023e5c5c70add126e45584808927023c1f3c4db07c3204c44688b6876b10041be420787fa10fa010c9131005005e1b586450e5500460108981002e004410183cb040e110200bccb90022080c00b83e1040f0f9c00882030f9a081c1da4017802e0f9e01089811972004410187e107c324cc4a342078936124c2d18c9f0b3900460108011130107de7dd892e8387249447740118022080c0e18977040e0f9c1018089010e126c0fc84930b3a044c0fb840107c215d44bb897312ca26144af8213042a1cdc4a0893d0f3204ec49b87fb1fdd0f9e3d68f591481081e01089810386080c4bb8011040e1f7472d42078f5a3d647e741c38022070c4b28e5b004226143db8fdb12fa291c4c041c38022126c2498d0d12ca3f6c3d680210406022404283b5128e081c4c085c507ce06fc0e183bf0fb2033407480e7070e257c4be896d12b60d6437a8f1b03fb22441964011933a008410189311f7200444c087cb03f9004610189311f72008400887cb0b9233e44e1499d9262080c7dc8fdb12c9)) (q (ReplayFast.packedGroup 6 0x14cc43c51ab83d23fea8d4c30f014e469e7a18864a34b17142b751a39e863dca8d0c8fb0d213e460f88f90a33f458c18a8107209d46762408152a3371d0c1c043eb8cae42b2176c3eb05d9445625c9114a33341dc0f9c1f3015d465e32b82a70cde169443b51958cae21d28c9c28d06fd228644e88a0a323195c43c518f9f4e10147ff518d89a607d47d3518b85c6029a8c4c657054e0a5a8c3c657052d44ee0b2913b02c1248e267805708be248c22e4f6589823d928c2c4a9034e02628c1c3530e3946061738f48a2ff0d2c17d5153a2a61e3a8a5c0bb22951d263a484030f4945f620081649ec73d8c79d517b89a607c47d35179859a026a8bbc2e72181116e030861f08b545d6024802f2122435489a517385ce45c679d8f3d1e91401e0219006a2df00bc021913510021ffc4198f43200d40de81b807aa2db072c840516b86e605922f5c89d1069003641b800c84c309842f5823aa2c7014483b892b22c545a61348244a2cf07b40f7892b22cb0d348b1c133209d45860898526a07709f481d515f8a6a457625e8874a0ef02bc83b8f88a2b70ffc1bf511d8a12447283bc40520ed456616d8f88a2af068c8aac0c302c9454e0f79151893e05943a5837ea29f14ec2b4488386ee220c36f514d868207ea8a5c1cd0a6a053a881c17f220644d28a4c659052d424625c90909f7f13b428e85071f7e22fa8a3c847118a1474797852f0ab145164188216a28714cc0e5881b029d450679e80a6a263112c898513f897e44fa803c1cb200e028a89fc1d301453d1602784bb039605b40518f45011944f6328866e9ec319740448f60a277100480c513984ea3d7289bc04300d544d608f806a8c2b133430a4f4785be3d1a899c0390131033e1508245019e1fb2898c65d20f544be25582cd013944b615b808ea0d31c2c834512b86ce0a1a894c4bf03b2029a893c0f10e2e03ca892c7432095448e0f484d31f71448626a80b1126e3ee288fc5d30add421626a908488a712e43038452a23b198432f86eca23703c40798717066944660f08160a22f0aac79dc6591e753db6253849f0ade19847b65063a0c61bb4330849ea22b196443c51138c3e44463758522a20342a44018068a1ff12fc87f506986ca1c9a07dd10120d103d607d801301e9443e6869061193d44362a486eca2174184047505d8efa1dac831905d0dd944260ee90a4a20f0ffc80c510582e63fca881d061011944068308d0ca1ff076405150fd90123d0c87250fb90be20aa87cc4d51f4d43de7c08092a1eb3d147a450f38d2243c647d90ef9ed23d6a876c051043a079c0f1892b00f143ae01a80931e963d6a874c8090125439e20187490f55439616f8f489fbb13041738fdca1c7239c19f50e185b60c3a86fcf4b052d437605780590699436e27a8522a15313048544481906e1202096c13502594366409808ca1af1fb441a814ca1ab22643ff50d389f2032a868c05700f5433e42f8296a19b1e742ce50cb817605dc0a750c9821a044401450c79e86028a40dc8371036028a0efc1df02ca43161bf90190dd2430e37085110ae143067b580a8a17f1d5c33a50bd803201ea7b0c4d11ec142ee0658028a1731d5c3385035881640d285bc65705be0a5a85ac6570fef1fdc24d50b389aa3fc2858c483013142be00780aea15b42ac14b506fa0de01e2855c861093542a60218f64a14f23e447150a5832e4222851c2f106fd42862998150a13f06340198092a13b19c484dc47f0ab53e3e0cb8f8e921f151c48750959e8214cc84a814ea133208c49a50979e8214cc0a99095801621d2849c533205942463038456a11f115c846c6912117240c44f508981860582843c02d011942161798f88a10714d448d50818086028a83fc2bf1a1941f609481310699406e266845c9ff70bcc7f5c4d501653f7602180a49f77133c02e80b49f1f030c0794f7d811e00040524f1b8e92100c1bf4df785c63d224b6c1d91fee251e00380a29277194417186928c2b185422f492b84f609fc1a64929899e0174057492589a63fea491c0511ef9246e0198fea922712bc26e49118076251a487c4d112d92436268901a905f05cc417490b8e2e3e3a229c44708a5115e223845688ab111c22a490787c63c6a46cc1971f7522962698df6912f13447ee40bf912e02fa441c8971105223648d88a49047246c41147f7911a1fda445c88d11152186446886090a72234429483b911a20ea40fc88d103d21e649288788fd724943f5484d924a213241ec8d91079237e48388de91f324ac48547f192561fc246ec92b1251235649588dc90ff24ac43f48d191aa24ea444c8d511111fb648987ec913b244c44e4875924621d23f4c9230fd122a649188f8914f248c46846df92221b7a452c90d0dbd228e48786de8903229c24048a1914a120243cc8a3090121de454848090eb2284240433f90f20cfa411c877067d208643a833e817f208c05f47f1904202fa006c7f100191fae3f5800c8fef1fdc00647f38fe600323f6c7ed00191fa63f4800c9f8b066404c848702c13d2625d8f48802f1f8c00b492f89fa24ba321c36f0c8529ce3ea8a728f1f02243c741638112058a0afc08902bd0596044816482cf02240b344638896118a22dc44b08b502b604380ac816b021c05a4f1d88963c720b0c08902c10276042809c813f021404f4097810a) (ReplayFast.packedGroup 6 0x168a98dc19f11d54c6615a92a0a62b42a41719314a4f312fc93c5317a5724c568d3830ea62712947cb50398a660dd481c5311892e1aa2987c1ef018645427a6c1831e990a6632c8298a61b201c27052db80924b6a985c5cb09d54b6e96d8912a60f134c98353099d7e35d48658dcaa60f07a47f8530586c60cca981c69125c60a5a980c05700f94bfe28b8462a5fb013c84852fb80a242c410e80aca12f0dd432c9096841302ec0388833110a03640a68209075923be477855aa5f318f40a052f78dd21b8428852f5892e00a2979ce9d1da24bc61798be0a5df012c0e780a2a5db491c76352eba24e143407952e992061a4a00dc01b088a117a973c03122714b9625c9298a11b12e48469298a5c7218448252e18986119c96fc05708bd4b7625a804309ba4b6e403806ca5b313744038c9ea5af120c04d52d5801e3cda969c0511e65435601c8f369ebb01247ae90d521214b46028827f04f624dc05652cf9f02024251cc433147111f623d800b08fa4b1c1ba92cd90724b2e42f829aa59306c41648096a58f0dd40be8152a58b12a40d39132a5870d8419952c18362025a30ac05d0c294afe0d08f90a57b030409580f6a57705ec0a752b985be0292946c65925194ade26980aea4430f9c91052b5844224a2959c5ab0962137a245c4dd0916138240ac2e710294ac625984b11d914abe23a84c308e54ab63af86511381184612985e30c214aae0e98bb4a553074484052a78966137a80ec0890a960dec80e4935926a1e62952c65705620dd443b885f24454a8e25582cf01394a8620a8312a53f14cc0b8814ea0d706242d7852d20d540e67a08f7b02a240e414a529d89be4a6e413866ea3d747ac78c52998092115a94bc5c309d54a5615f808ea463044c291493d894a48c2085c07b08ba042c49e50d98ab64364467529383d224a2176c2ed05353cbe0818f2ea5230d4c38f528f894a44ca946c7930d1d47668ec806a9f7f160c7df450789da141a83dc44b20f52cfe1958b3ea517201c037528980ba133c22e528782161492942c349068204fa46ac72111aa245a80ed01d02c94a0e7bd8294a50316cc26d527f8c920a2291ac4bb246949f65478aa701aa2aba93dc4b509b549e60ec9080a4ef0b040495275899202ba939c4a903660272938c6f50e3d49be2b0870f0f0949762ca90c788121ea2747cd230bea34825dbc4a9037a027a5dac043218e01b25d9c2b3055e3a3a5d8c1b507b52eb61548bab97562edc5d8838917692eae5d58bb3072a2eb25d5c38f07422eaa076c0ed24b904160848105005149b625a80a4902b12d40218815014949ae0da877b0ad949a645684dc92db3d047a184bf12d9499e41b88b2a4cb202c931c8af09b9498679a8834a4bf1864231525d8e2e0ce271ac2b7058238d292dc10d0051109618382510849496625a80a68153013c25d80a89e3b186478e51838dee460a92bc87d124d30c6027804318614956021806ca4a73cfc7fb52518ca212cc43a524f857e19c2926c947029d492e0bd8533029d492601c807aa48f14b425888788ae7013c22b456d8ada121c2b95245880a0bea921c4a5013145be0b5916ea48305b415f809082230444083807a9eab01ec03e82591ea948fe01c9178a47b1324275523b837a0b2404e5239802602624e0c9c1012548de0ce878ea46b013c22a50cb8a66432a919c4d51f7148c623384eaa45f222c467522d826210e411c522b83ba02ba914c1dd1511489e05682ef0259489625588ea83bf077c0b052238cae0a6a910c033031a0232803c04908a9036e08f816b0176036c4128f431e82401a858c03921623ffa8bcc4ab22f1487e26a8ffe9f27192c7c9521d8d3a486e132861ea433151c0b147418052097c1a6473f8e7e1d0424f479787e61e5a90bc6291e310bde17b921583ce02ca14cc2e10531484e2968876a42311a402b8614a41f12a40d9856a9e7300d42fa8f38a41b1bdc390438187ee0e02825c6fb0aae1d8a5f0c05d099e3e225efc7c9080e1a8417f442187d210825cbc6970f490cde1e88336972b055c8254b9397be2e5c5ca862917252f7e5ef862f0c5a2f725efcbe10c562f7a48cc7bd06b21c7c48c8420a41722c426e5209896a13748e480a4a40f1cf43d3500b8a5a402a902c53b09a2127a901c03524030b1404751ff89661372450c447114147f68e48f48a3f701248fcd1f5212147de31887f5113d47d68da89128107061c04191bea3e710243d551f18b6e13628f7c87511da19c2472c8e51182183c36e851ca3db124434f859d08121e928f5c255052d45f68be9088a3d307a411b51e78b8a43328f2c0b70f1d478e01e81b9013d44d60179134a3c3151c8efc19f2111477601691db830e02328ecc80709b5475e0d9912ea3ab15040b250cd89a24332863d0c70ffd051e7b4880b0cae0acc43c8091028e0a6a8e9c19703c2422288cc5472231474626981e9015d473e0f48234a39b1bac33351cb8b72072c25a91c509b5472640f88b6a38f46fc2998875115947164568f432101470e05d8533216946f615691bca383072c05151bf8b72136a8dec6570bea19bc124885390a623da450d0910ca222828ddc031227246e64898807900e22da8dbc7f110411fbe15587eea20701240169102a36b227445851b38b4a22d426e4f398cde3ce404751b1922646be1f0808ea35b))) (q (q (ReplayFast.packedGroup 6 0x50b632b82ad052d50ae45a8903280d3eae7d59290a85314cc95254278b662672a12c3ff05f5502e151940aa80f1964a03542382de3f7aa10c5a51ea14f7e26981f127be059aa0fc92f00513d461538f509fe705ac7f9541d85b62f828f7c65123dd222e44588f6a64712a4991541ba6f6231c83554198a6646fc92888aca82f46fc84a88aca82b069ca09c5410ae15046151816f06ea0a6443d93e6a81f14d4240914a919b41ac3af88cca81b070c433540b882a0dd4188928310c950261bb887f10414f262a393c8a48b24a49228be0a1e7196417090f2a80f0b84348540587f610f2a01c1a503f550060cf8da0a7ff107418953a789524e9a987c541261d455e2a091569b4f16ec20c82189a87014402e8472905f20bc6a1817f031a369a6a1c82f1a86352a9fec59708c54fee79084650c3d3dde7bb809283e701640f953f9889611c44b553f788660f7a83bc05b20ed4fd617880b2a7e7017449481e320ed430e0ee81628193077446c8541033a1e3c0b1801901924f141bf901921854f1617881e7015931fe2d585b718fd496e097904ea35f46bc26e4e2b8b5616dc7154f2980ea2f8417884cf277e458a03acbe105e224a4267805104fe496c03a845f08ba044c794525b84fe0a045f082f105de24a4267844b26d6014449193c508c6111492d53f188da01f2831c4a720c54fbe25c9006a7db12c49f5c53510e94576296865922b94fa602490909dcb12cc2578ee4a333134c0289198a7cf14d40e681509e1f16cc2de8f0ea7cb134c9f1c1f1015d4f860ce81dd0f1e4f7e00c80aea7bb0e141ff8f88a21b152c88653db80a240129ecc48709321a1a9ebc8af25654f562d984b107cd4c3e0438fcf03464c3a9e9c8cb20154f4643088b6a79f11d422f53cd811e49962599264a797134c0f480b2a11b181c84653c98186059a9e3c6e10dce17fa86ec93721b94f16089834ca7870f5c0ab83dea783129c3c181b50f9541d625e9074a4b70144043892b00ea496a9dfc12b209d4ef69bd88aca777041c09d509782fa425a956c2c7255910961aa8424a28705c48a14925925224927a3c2a11e8d3df625a8f7ca2830b9c8a052bb82f64aea955c4bf25554a3625e928ca77312bc8df4f39858a3ce2909c4b124254cc625991f0a1d70a948754f5788d63d5a963c533258d4cbe2e6933081b700bc06d52bd89564cba39bc03b257915ce25d857287df0fbc39b493d898624f2308c62b0c21497e266925e9e3b133478e526b8ba649aa91dc4a924754ede252809ca41b0d4c90642f789aa0bda487c1e1121d424e0bb9092a6af134c0fa84070169478e25491e29f5f0f0c7d743c5878a4d5a9dac7d9148d0cde38883368c871c1c32153b385ce19647b4829ca763196414d53af8b5215ba9d6cb3b163a1ef459e53ab8fd21ffc03653a98896127a9d3c54120f54e96157808ea747041c0ff53a18a8206742b7539f883a0c429cec2ab21594e6e2618467203d4e6629d85c70ad53f3e0d18fcea1f743ec06c5299895e4a629cbc541035215c29cac1e10a8e066c0b0532f859e026a826c4a10b864132802c03b20093d9e02784bb265e3d9a9c9ca89248a4b4a9c8c3710e4d4e3e8df83e126514e36261845ca4cf4a04933914a821700e402b84c308ce042a9c5c8af27133da416f9188a70f058424780aea0c341840375071808641c2070c0e100514a062589280924f1ff44938762a70b127c80bc44d202d4e0e0d38541094a0214264924322a7004c00a9152a29705ac8a54f91833e3e4294dd29b122546f601891bca70300c413792daa6ff1c24391537d9192070c2ac847f0cdd4dee223852d096e21d2851c54b0166428c6d051bd84ea46f28e9c54723a54de613a803125b9471625a91c5237d4dde13782a126eb010c0188f4700d94dce25a91bea6e300f404f4f478ffe3d0c4008f691e8d4dbe112807aa6db14b48ae536b80a242129b4c2b701254c2e262930a9e7f0b8c79f4aff85fa2bfa9b3c4ab013d46761ba8659233942be92184c9215d3686061815e8e031c041964c9d993a36829b2c5791e5d4d8e379862f26c30d6c38e535f86ba49c29aec11304014d6e7a591869f271c247c946fd8dfa0cb29acc6e10e5129b63238a6ca6af0d7c9aac71106694d4e3ed836b1eb14a4637b9290a6a31c14391534f8e660dda9a6c4070f514d2e1ec934987fe0e128e1c0372385450626091411e7524663788918a68f101c90352bb8a664aec7f48090a68b1dec2b747378e6e1e629a1c1d31bad4d06025804d10454cfe1b2870b06693ebe38b80ef1f5d4cf699e8da502f6386299ec16d030e37526a4cd4902da05cc6a94d499a9205fc6d2533b904e19c2148c2910fed34d699d8d03039a34d299dc1d90396386a99cc2ab09254cde2d484dea66b0acc04940ed86c603b24b9c97512e600a2103c36b0fa2081a7e2c1dd03323f1404c8019090602ba088c40500f601f40889037026609641a6533386263dfc0484f8b8e123e2a998c79f03d6168a997cfe121213fde7c68a6d01013cfe0ec8ff71e7e02a2996c36d06994cae1e384408f8b1d6c3e25329830e0242960c039258147f68fe8912a64f0c3c1aa8310a64b0ad481f5323834e027a990c07b0c9201e2896c03522594b6625a804304ee4b6298fcbe108e51e063c086eca63b14ec262931c808b0114034531d8b86) (ReplayFast.packedGroup 6 0x331c3038447195a12cc94088af116a22b4481889908a6196488a857d0d1d468616d92f71ed219648d049419d4612cc2f0805129d23e2426994ff2a0e35a46fe89411d3153fe0288f8909a653faa74c2db2a06541c6b494e91bf94c0e32c930292834f544a05507896646bc00091f8aa0b00d48d7550399a235cca748e06a9ff33446b98e071d8a25042d983e6a1f717846658eb31c0243ec6b654478bea2f02a07c9e7048227da9e6c6e90f0d24c62fa8930a1f717d40bf89308bc3014414093cd007201e42f093c5177f04b417792fa8bc34f3491f85e1175f0ab475a45e1a79a48fc2f08eb481b300dc0c080d88bc30a049e6902900a200e403c94a11eae43ec164923b012e026c0d284831f4e3ffc9dd82db06c61b3431e85e1281e380475785b9175e2de41208bbea81f3a4c7528dc1088e12e4a2350fb850201449e6803900f20464a0784d327ca3ffc16d8e011ada39bc6e180372292060419580bb21f5503e02880391eae3a8c7588d6d0ca20a0401c94a1119a4b1474a84b3088e3804a078dc281b30cac06c48cd9c0239bc4668eaea9f7420c6e15353a6a6371aa65d3531b85489e2198051278a077491394c4a79b4f34665488b9116532a9e6d4ff29fa4f34a8152cd8a6a05d41ba865905524b348164e739ce636e4736865929f5540e3618eb4aa030cac12654ff8d9e3a8aa7ec035006e3262a7dc44722bd53e69408eb0a87b0b24a1e52d7855a0922968d2d31512132486a82f1233d09ee13d827f007201449e292d121ba0c5496b54f785625332a7ac87b029953ce86a831725a553c60e085c303f553be26981f2a9db00e402880af1252120c236809b062a01f281bd4eb05e2014481b81fb08da041c03a8078a9d701445f080ad08da40da9e1c5bd09b14bde16d914897872e4c66f4bc197822dec3168bc29b7705cc6dd5079a78606fa5aacb5525ee41e2a62c1dd29893ed63728fb4a6a705cc9a94d4b8876174c11c4895912a05e40c88d4aa77f1e4c59a5165a77e45925ecc9030d1d2f2e08381fa96b72f2c5ad80d717b104ae095807aa9331e0ca4c516ba2d64ec2498c2c5126153a67a58940a6a7024c7a5cf4b229124c632889308f0316cc9a9476f8ede1e02787c5b91e1d50be371866696ab123c24190791fb615ba5a9d42f10212d165aa8b450af22d4a48dc52d1235539e0a8847f05354a7e2e58234928f072c4a3929ea71b015c233938ca9cb0d2c1a1813aa9c709045724b5786562d5aa70c4af09b5537e3a082630699019e122800700ce0362a52c05708ce40129d4c1cb29494abe95793a908e54d4e2de8efe98ff291c9a982388f131c143c44c7398fe31cc2d88c78a9bb213412254db8eb6402a82bc5c320ad53660e5929ea49711a422e40b7816e492aa6bc783094e1a1aa6ac55b29a70dcc3a883daa1130684844530188ce4c02a68c2750491533e7ac87270e1215c2a66c3752445532e3ac8419076153260838136a98f1e4482387b70f722cc2a62c19b0461530e2a6849e819303249f050e9a2ba064487440c989060322a60c759289d4f3615993cca97f20b448194bd916a47faa5dc5b109b14f4e9e9880ea9731d5ca27464d8c021932230c05708c152de3748784a96b1744250856ea967194433654b18ba212840d7856ea95f3dec8c34bcd8f661ebc5e654ad915e070ca2754ab896a46baa53d4a7047152a684a8808a94f041c11a54a586ea4282a51d0df011d4d6e9ad808ea94311a49804f9b825e3e6a956c1912559527e1ba8179250643a2a4ec05d08b9526e0c390438eae410aa4cc541035215baa09c05125a60444544514f8346504a39bc4a10b86453a08bc1730119030608b85210dca13d40608737035a0cd28afc17322be43a2870c26921c1525e1ba9282a92b0b6ca1649c1831a1d5c4e0549384ca188aa46c70d0c013e067c09294905b12cca464507836a15b2092c125105a141aa48c35f0699523e02e84cf08be4e1e5f0826524893f169c38fc4818b0314286490d8b8e14ec486429986ea0a62a46c6510d2152262589488a70f003c00981dd03324e1aa45c0af003203c41af8230a91314b4a43d46325655216096903b00f1520e29991eea90302c417b84d506be437230bc2e10cb242b20f3c4cf08be24a430b81e703c651fe81d812d010151f62db84e08f9b1f3417f523783ba48daa3dc4f90a2151e612c8286a8ef209c33a547587f210faa39c3f905f540860b7811f06564082a38c65126d9385e20b8e16a7cf05bc9f38831286951367ad8857289951be08f8d7ea8db194425c8874a8d7194425c8878a8d30af43af91eea8cf0ff43d454658b56136492388aea8c74644457503982fa40e2a30c5b91ca1517e24f945d8e960e0aa2dc375276151660e685350b0d186e30d8462a7cf0dd49f354579c321d7c6fa5455a58e3a22a29c32b048907560ea8586a8a3195c153867096b30dd40b78b58a14f13bc85351a58a764692a27c6510ce1427615e875f03124272a26c2e128970a8c1885155833e4552a24c7fd1229511e29983eaa88b14cc928517f869245fa72ec5b91cb9510e1508296a88306f416954078c0e501aa1fc4dd13860c3aa1ec1b7012d030601d812b018203caa1dc65727d550e60d08164a86f041c1a6503f857a40fa08bc12b0182045aa1ac1cd284550ce0dd856aa86306047ef542f90be)) (q (ReplayFast.packedGroup 6 0x12e422384531c1212ac32c809b013a003c05f923b034a380c6d180bb0a661fda05fc6591be20aa405f81d51c064f944618e0488a70b3470444258952069c8c28541002605840b28401218902e605e807518563a8c05e8413017221ec70340b99aa600c4024844701720ab405f8e03212e1b3470640bf895248ec04e81a703a902e614f82c9017e00c402484471be2380c195818f212e1d7ca2788ed11e223cc7bd87e91e6a221ca1680b9084902fe25482c9053e00c402484b9088e02fc04c81d5002615040b2878f06e610049d8901910be114c2b740bf85920a7c0d38df50062012422380be83ab37c405fc8bf1b4502f6751841300ea02f405f81d50dbd230e92393d68dbf12e4223845100ea11c462c865909560b3404d800f0dbe314c2dc92a7115e491c43c8c550a664f9460c46dfa47631041548aea83ab2f7425c844708a211c40ea8d9909560b3432c809d15d60aa46b2923b034a36348e38d4c83ab047c5df40bf80ea3a8c05e80bf03a918362fa82c30c1744f4194c5a529790756228866908e205048368c56817f194422380491226359c45788ad11623da488a8899004200c4156922325324fbc03587eb25361cec30584ef023a052c05f85f70dbd02f67518413125643a46a786270972012405e80311ade46fc45788ad11622264453802125324fbc035860d0246047406ec4b9088e44543f5853303a902f602484b9088e047c017913510021ffc0108071109a2264458929927de46fc306860b0cb243ec3f582e5017a02e424584e10b66147446188c511be211c1948273048a092c14f85f90dfe037404e50fb9ed20a5c3f582a9017639c46e28ebf034a4a8a876c021241543a603a8ea3125643a460184b9088e012448988ad11622264453802125324fbc306803125b601ac139811d1ade50640ea87eca1d301d46b38c53055a425c3668c5c9af316e46bc4d978b720ab46bcc75f295a13626b3c0491226201c89a4d4f80ea1b0c636492b9256104c2548ea321d235e46a791850a82069c4528013013a059414f82cd06e6365c9d893d12501353e2098ea321d235e491d8d67115e3da43618d4e9acf244c7514d4f9ace1e546a74d79a47612a48ff88af038643b404e829f0d9a3574a608d78a1db47fc4578f692476069c6a38d5d0586516a874c11f00ea2efa85dc75f0562513a212c245084a0ec284cc4a72931425e9988827297103760b480dca0870dcc0b3502792064a32209c92b1996104c70048bf81760dd43f6885b27611fc642f87958552516a0eac4f10fe222fc410851d0f2a16bc29681d49eaf14cc1ba849b10c24ec2794cae5260a2a4a739c37303e24f225eec03116ad2a9e5539305151d2efe228813908de2a6a5dec53302e2410a5adc049114312e44504b5784ea3d724a0c75f1d1924ae03a8c50919b12a404391850a82069c8a9487b8c0e09d42fa91f725c9178616481a5276d15f61618cbe88571c4419d4413a20635b218ac413213107ce813821682570ab432b85f5253901d603a936b1d6d0326299847d2549030684b88ac80eb01d409592d1247e23fc06081f30076014406490b11f1206dc241809b053e3ad432888cd1d6104ae09580751e523a5213fc16d27aa0232060c1f300763ca402893c524b610ac495827f21da03020f9c4d303e646641a0916284f700d493b412b999601d401d8f2900a24dac09592d3151213247ab82db05de0bc48b1919f0c46459ca77827b0c0e0c5213dc4b9088e37244a08ec4825700d41558ea3022312e48d740c980763ca402882ef05e24594140892b08da04aa03ac05100ea4f14064803904f62efc03c40c980a201d49e2912302224b4c544922905b60bbc0e481e3025a24ac040846701923a646b48cc71b7e0aac29a91050cb221ec14b40c9999612e4223811125a60b6c03a9229224603246b889411a8d0326223811125a60b6ca74807529fa178406441119ada0444665805100ea448c2be8be1015a07240ee8e991b7e2bd615590828afb0b6c01b80750bc215f4494846d055642eca65457d85b6448c0e481dd055600dca7d935288a722d499b431585562bd2088c5e100ea114423690bb022253f4028845319960c54056857d1ad90c56303845100a24f149b582ef025a188c040831505562ef22bec05100ea4f1489181e312560204155812d044608741778eb5064e0b2c9828e7303162d5a229c6070972111c228912300a24dac3348651055a17d40a0866f17762f744768321062e188c30e8899115251b404080ad06861bac37184530d1e087428883390afa2d6c6b850bb80a24f140ee80ad05de04b418d80808193448c76286590556457c6e49227019239d48748ebca06f072484149418a6a19649ce4445915e3da4a1641118bc23aca03ac94129e601d44a0923f1d6901d62f089411d6600e491f805126d6021c0a0811129d6112c494807505de01e49dd810706e240dc9f28317088a0ab4a2344458c3e111437590baa06f00e4028807500f224a408394eb05de133c225936b010e40dc87d802902aa0c5c04b50fb888a08ec8888462822300e4028846d29d60444a764941928243ec3648eb4a9d30aac30384b92605250666582ab1281468645791fe9e9701e41a193ba9283250466594fd17c20b6c7a5808e92833a8c25985e1128233446638607234201447c484d3199e) (q (ReplayFast.packedGroup 6 0x1b2c35a90050e4e3fdc790864c9fef1bac3738ff6a00b1b943708ff7a50e38d42ce4931977604bc16d84a1094612944988ccb0d7a4f4a71ac6a1080e1e925e1c2c51c69246e5dd812f09ca051c25184a1094a0b6c5e190f51fee332c367900524522a240e4891aa1eb128425184a50d961ae4498ceb5199635b47578eb31d6e06344984bc380e62eec097814721ea2f0c9148a890392128c25084a51996246e181891aa1eb128c25286cf062e3e940a08ccb1d6a3acc16294469787128427284a3094a0b6c87a86cb1f4a05045e193d39c764b3e65c8eb2a1eb332c802d0051db2394469990f5225940167588eb5058a35b475c818d213e1d5c9e94073977604d425184a505b609a403982590636447c35a900506020fe4202823502d2332c71d8303259d40162418bd3a7aa0bea5ddc4e50102096418d8bd317760a0c35a83011512078c1a64bbb89ca02045dd900500a252aa5ddc4e5028e2eeca5683450a4e448ca558080a95b447c0404bbb89ca02045e9831b04b22eec17c54ab84b22f4c18d82f89777139404094ab0906121c350859d0636128c25084a524522a240e482d517760aac48d54ab97a61394040949d863640aa48dcccb1ada3abc758891b1b852f4e1fc8405046d1456665830385663ad20a3c147293a4b8434e831705f907163d787b517a5051ea4e84670906015c22e92e1090e0c0c28a834906820fe4202840707fe051c11585a30d3a3c7c375921d0d9e0bf20a3c4670906015c22e94a509461284252848700f608dc00985d50b96059c29181c50dca1ba419c81468a2b0c0ca4e92e104ca119c28a821d01020c6c34e83008a2b119c97094ab0102139c28a8639223d52ae970826502594a7e18c836728e90c0ea4e92e108ce120c02b845d29561b3c35e82650606187c1a483f9080a1bac94f8522a9574b8434e82fca93b4b8413284670906015c22e912315124f540f185230dd604b4040903b2439526e663804f19152eee0a08cd128f22eec75a82b9196551e62fa8eb4a23f0c6ca3c5105895649da7f4c541034615aa351c6a304ca0442610c54b1841045e01991051fd2045a3bbc777223d1e7626886a90f3a1b6a9adc2bf05be4d6aa4ccf3d0539517e1678bb6928f20cc7a18946a8b725dc18854338b8650caa22c1a5114923ae0db88eaa87b4f940f88e7700b650940595297898a4a5aa1cc7090e51507e0f885a2a13b16e48df88af1192070c84e5417857e4ca4408880f0b4a232c85c847f2935503615382df217250349cf53f3925248f42c99288a7df170c29d8783037615ba9f1c3830e9a517a84dd09b0ce5185e15086169f0f1f8c31d8724998718ec7c34ca1856e0b047184109820e04240574c979986325c0bb8ca0a7bf1ebc58d50d3a98e2cd2071c10d02aa038c8694fe58a7643347f28896a7ab3e2420280aea79306ac899539d899e4fca27ec17b0119043e27e810f01954dae384872690c3218414d5353806a52aa8fad1f5253148061fb874e828f1e141eb4005901648040028146a35f00d41628f3908f246ba99bc48d1f114cc602e84cf08bd4bb605d87ed106a4b1a006c00d212543be8ff90ef115d4b9656594e315e5141e3c18506a5a312ac7cb52a583624a8a94ec65d094e4812946c28700f149de0cc9132a44f010c13a92138556443a905c27104912b361378acca3ef0aaca5151cd9eb60b848e3c857061d3df645788ad10163d0c7be51b193864e7a185d1a70615468e01c809aa33f00e495e5199809e43028b5c26f05422b2a8b3c26f15a52d6620a8b58a2cb3cf4a165163823e2a428afc447095e4642584c27725b52c0e5818b09072a2c6a8aec2df23f9454e1ca9222a22300b48d75103806e540287dc8b3237d43a645692a6a18b468c404506d894e44c280cc2b101913d5e01e91789cef151c9ef4d79859e4d9a6a9c0bb2285353e02e84cf0896021ca4e801b283d31de0b894168dbf1b7c6654c4b80124942623c2ad27613086061837b2871305e02e84cf27c52fc613a806e97b3148c37491cc910f436c2b841118bd2187a06ec183199902e608880b9007a45e406e8e091d46044405c803d287a23fc06e8e03110e42ec6f8488791fe380c22388ed0b4a511445a92b31c0a3e446d1411180ea0374615888702223a8a5dfd44f12571694478c8b51225221e06e8cae82230aac01681108827511445640dd882602e406e8ea3007a45e4a1e84b9088e01d44438c4b055200f48bc80750cb223fc63b943d189623c47ab8c2091e300f48bc80750cb223fc63b8f910186067c63e88eb2426121c42f916a910f12e4223803d287a01d444385b909b222b4a228d97182e45747c88c46910f23fc3f4c07518a51b7e8ff88af1016480a209c0dd00ea3a8c2098bf10556541c62b441381ba3a8c361841308a701d462c4413897201d4156950517e1037606e8413017200f48bc943d11fe12e42238ea308a647ec73a8d971d79037620980b9007a45e4a1e88ff019a12e42238ea301ba114e75f8453237e19647c892ed115d0376018804923fe4b6c45788ad116209ac1398899114e00849f7806b023a1b7c06e8e708dbf47fc45781c309720b0c6bc94c10d9a3b0a229ce771b963afc06091be88273a8c665802d03ab0aac8d840bf97b2227a05ec03d287902e603a80bd184e02f46a884131d4602f405c80310092) (ReplayFast.packedGroup 6 0x1ebc5714c9b87f20c742214c9387fa1e9a3e8c3fd0fa2110a06ed0bd195a037464c482f905e324c6538c9b02d632c2988c4d316a13ef66518ccd02ee3262412cf4310493ea632b940c992b32547de8d50992b05c40c18d469927324c7d48c949927060c0b88c92a60b00e404b52f58fca1b6a85ed0bd1ade05fc70150bd830e06346a84fed87f60fe40564fc38be61ff269fcd3f062536ee252809e99db12d485e449d893a4bd265ec5410a7a032a5f7c039176d2da6703817f1ae50aee5f782751979096e12d82ba96c7121424b868696c32b64578823f16592d4602d80ae969f0fb47f6471b8dea1c6a5a6cb4d16a22d8a5a6cb61169a18a45a74b618c5a18bc5b04b5d891a4c42056c0510159186e5b4861b16b91c6e3da871a998b2adc55c87af15692da63dd87b116d12ece5d98ced197a0af46624da38b5e16ac6f1471b8e360fbe0fb83ee96574fec70c4b2996562ca4701816f1b892cae7388db902e237c2594c18902fa368a592c2df2815096e0b48b2504b52b2624184870b452b0e5948b2b159215dc5614b2b8af215ec5954b5f855e527a30dc7af16bd018603084cd0c35039e0739304992f01d469048959f86325c44a818d1b75325e7e18c96a4eb06346ae457d9d6a0b142be43ab95462aa41cc8ab6872f0eac587839715f10eae1d5839b15cd3cbe2c18f2e96532cd4594858315893f2e7e58e7b1d11493e1fe94909f87493c7e18c9302fa326a7e1c1751f85493e0c588949ccf1ebc5ce4b65831635ba5a8cb650c562d42592c5570aaa2c92593c05b24e90bbe02d82ef01592abe2a98e828577096c5588551155d096e55b8b270aa62cca075c0eb05760b1c73340eb99760af467540e181d6038212bc25b04ad419e90d84629777244c8da92348d4b02045dd9067249d1a7e35082fa8b4f12642d3869f0d4a101c2e487a4a99b1d5c80554578d8a3a229a1c4b52716137a996c4b5039646260518f43115a4dca7b7c2e123113c4e0e980c69e23135402880b100f601f49ea81092659095e12b80289dcf1d143d1430184b20c0269ac08709aa3dba3cfc79f080a168a293c929015e01642934cff9a6a36949a18cfe9cbf0daca674d3f806253744334c759a7e397c1378c749a7f09c413a8c3698f317d475e47019ed2533222cc03d11fe1164a7694f30eb21d7ca7f87011e6e0a7c1ba922310b63cd436886cf06423b9c78893010bea4e1463c4701807a53b422c94f30ebe23fca8094ff1e6e0a7c9899179017a515c3ac86d10d7a34fc78981cb09761c02a80d4ed08b253cc3af875911fe01d4a8086d10d7a1b3c63c8f1310f63c42a80d4ed08b253cc3af8759007a23fc79b86d1062e2f8477354ffa9da1164a79875f11fe129498d8dd4a9f73cf414a51778cb245daa79c03d22f223fc22c80bd20921b4478447018cb21c02a2bd4571c3d53b601e9179017a3a2422c88ff1d061d5c3688e8c8c9b0b9c32654eb86ea372aa74c44b08e5538e2fa8e88a9a33ad42fa94cb9cea530e1ba8dc8a98317d4759464b8c96381aa5ec59322c14f8e37586e70a99426e46481c321354e1601894d0a3330dd46d14b378b7616d477745ed804e08ec37586e70bda530a320c44b0c8121c60e981cb1bbd1c0617391988c9717d470446418986127a271c8710e01116601e88ff017a45e427186d10f150456497802908b2045429344e39642190459c8983094a4c6c05e808509c652f49f18b0e8c832c8405e933f160e190405e803d1e6e45e4325832115c1192e99f93848c83192c3208ae104822cdaa5ec03d1e6e0c8c58d86d1094a026498d80bd26262c842748b330f823a342118389042a2c1c0738a9ea70b2c1c1208141166d460e0db9182a6e30d1c1a08284a6ab07645da52d790c223da429d2d710a63d423b5c4b5128e4dca2d0c76b0cf21df49c2459f898a172c0f494ef0166167c2d08524a4a307747dc50e9a4a243a2845c0492115213e080884ea4af129498544f989f213dc0b2518389560b3c9b845a18dd2150c71a85a28b3f167c2d085451c6936a6399876124ae0dda213c36126a9108e1ba8da8867b109c19e842283fb0d3c0fe8420a0933f2c74487571d053f2e3ac904897931bdc7e5918287470e2c1d1839d179104fe1a1834b027d4eae2238049275552e61558d0ca95b22bc48954aba27e47249404f5f80623d7aa13c26f04e231228a2c1cd228907163db81c48eef129c3bb53a781124e9a9fdc203284d38ae2dc8e2a84cb09949fd5115888e445249dc4c11275483e2e3920ea52f0a847ad4f8786d63e1a8bec0c322f92436250929683d707ac4865151801e4612826c53b2099409e044915084130604104489fa7d2181c813889ea8db1d1424f54478332490a9e9d2e1007218e4980536f83ba24a2907c53b241d4a1e25f8f4310ea002489f524f9776446a914c4d501620bdc86e5145a29616cc0b5811f22894766223946c930b01444c29120928f22bc4a388aca31700c4137806ca1eb20fc0ed50bd89ba201c89b508b895e4762124c2b904914016328924e818f13048c5405f80be031c22e81130f1d3fde26493e09ef31d5c4a04bbb802642f249bc361126d24c6544805126dd0f561ea83df0e860e1248dc18d1ef2427a326d2fd2116181c32884b90d21051e6d58e3f03b23412039cbbb026a13940a384a3090e120c039891b1262))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c22786b10c3a5612301c44f0c05240622586c3089e1ac430e8715293624043649585889611b4526549b9cea1b2400a91790753334422582af293601d41d4847113dd526e64b8953062e2562480c6c90d62125c242949b12021a1c1d48a1692031b0ca4d86c90d621c543428900a93700548bc4901920227dc15582a9197d240622586290c56285c03a8471149e24044e94c979d9a0b9c690471585961b0c75c8497090a113c00a801d091a112c36486b12a72187434385ff0e0e1c5418d832501363e248478a17192e4fe250bc44b142e526c3038e9326a6345aa4dceab26a63492847d5851505285e2258cc719a6423c64547158596125c24295390d0e113c2ff871508961b242368a168c5b27ec4fc862d138d423ea4d865905ce181c8474c979d52334464b935385564d4a50bc9ef13a608f450b558793a21ef44ef558595021ef451f55839466293c3de8a509bd337a475285bd1c0556061ba8dc2aaff286c3dc8a229eef3ddc2ad557d82f636e207dc277054a03eaabdc4bb1e7953de7b494f6aaf30dd4a7355778a4225c2a96c485089e11343b79396945f18b44bf49a99f1a01e4a7446038e0e17fa1d4c01d091a54b21d3c485002a026a1c8c495004a26a41d4860314890e2e1c589ed072228521c5c38b0712279a1cac39513d60e9c517439587220e544fe5575890a005404d83c7013155ce4ae897904822532ab8c015257955be236896aaadb09a408c8078aad709bc9d55569889611bc4b555678c0e25eaab2ca170482274aab1c1b124855586227844d0edd557e00a93131b62143a975c015089a009409792eaaabb26a4512839b1489492e02b924aaab702242a0906ca79b1b949e640c581ea031407855599bee55068e491fea97712c4a5d4fd3aa823f4c6b747db8fb61c92a7fce4505be34927c0c2bf29fe0b8c0008f80aaaf1a143eb878aa11f12e4847554986da55223e3c73d0e0a1f1c3c3504b87f6087c21e4a118f5e1cbc82547358e6a513a507ca110f7a283a5d4c7bd0f6e2ea2aaac7c905fd507e2a384d3283d114e72b84531a7113de27b850caaa70fec1fc80b286330fe418c8442a80b195c809500d8aca1f747db45fd8ace17f21dfc15708020efa352c03b0d490c7e1b3831f087d3e1e114900c883f0d9c18f843c87cb0f9420f4b978e0e3e1a436c53b0add0656a368b968327064c5f581948dfb21b437e4d499a92332a9d2c35f078210fa31ec4e90c7a11b24b4c9692809409601a93a4928f12d44a384de8a1314242859024a89b31e475f535b882e0a8ca265333882a06149994f3d857e0b7c9ad865700020a5c79e92b8aaa351e46685393a5a609649c9554f853e435428a4f3f81763cfaaa6c0d503f9552e247848709d5552612c9436aa8f12d424953458ba64d121f3c3e7225901ce91e807325a53e967a1865110ea00247b242678c463e941338f32817f19443c984bd0c0e02fc9f44f8585be3e12aa2c2df12f9550e3c1877b0da52fae0b98dc297ab2fac5f687bd17a955060b9818d1ba954fe1a2834103fd54f606b832c8c0744ec3014bc986a62f22a9dc70f0a191d963b28771202d54e63b6877f202d19b623f866ca027404c18750f3854243ca401c26f0062200aa9bc4ab26353f6e39f8fdaa4630aac8a048418b2e48c21f6c3ed06ee076c420888092330f9448c544b882e512a8c4c4b5231154d61669366aa671d5c54f55319b6249cca97c00f2a5b0c5c7c4552b8a8e0582a85c0370176542aa50c535017642d28b8c2e7055a45c28c3c65105660b9ca518001293e461a94ac2c5294144f615f913d11da23dc7a188131eca000494a52218b56488203fc05708d201faa94c2b91c65549e01092e6aa030ae4a8055259ed24a5a884d29727a247fa851d10903ba065c24790a2aa47165c49455219ee6547e8e48912850b0d9c12c8284aa3b494c93c551b84ee4b72597c607165d54662628543093d2cc62748b30aa2f4f540fd55158c0e43ca8e3d1c7252d200e021925510063d92a89c2e311da23dc2d28735115221ac45a893b06221ee4953413b820a04ea829c6570562414aa50c03522164b9a092c2a51eb5040608085df0bae080c2a78124a777088c9dd4f2f841e246245ec6f51e5e22f438f472586d61c92a1bc405286d4e463849390824f0404093519b8e160d9419c4f4f8e123d3a1dfc3bf23350a0614094a0aa2306f4951547faa220154029947eaa2301ec03e827d0259543e2b0850c8937196425c849aaa1b1944260849aa3ef0b9c01a91f6aa170ab485a814b0fda205c42d80a30292488aa84c227015d4f3e02e84cf279d541e88b8f3d1fb95256a4a8be0aa070bec0594b8f971e2e943d987bd0f7e2faaa80c04304de53fe17184c1262d53ce0279316a9db010c98b4735896623b445488f710d63d0c171893b1eca029c188932707d2312c2c093410e6a24d2a6ec81110be4a5aa67c4b31e860b8c49d8f65014e0c44993872f07d2312c2c09341126947be22391ee90af4a5c186c8570619527e79e926ca7170b7c65c492b92563d4256ecadf15ba18a456d4b0f896a4e2c26e4b07960e0e24587516585be459487254918b36102408987a70dd214a20a5cf6923221fac0a592229bd316dc2dd8dfe9bcf2cc459987af1669368e6f48da31bcd503615382b3196533ae67582a7197532c61a38286994f) (ReplayFast.packedGroup 6 0x1c541fc9041193518ee75c863b0c7e1a0634087fd14ee1ebc53847fd8f6a1eec5464681950e2a2c3d88a6e8c7f007424695088c7700748e89466885302d401186850cfe0f141144355816a008c5cb83550d0a54e499f822886ab02d41b580230852405c3858b970d560ea431d94750e2a0e2c1aa463b804a02d45cb8497090a1a1c1d98495078e05941678429202e1c2c3848e5f135a008c301c24112b910a605a8b97092e1214343836b0d560ea424a801d08520ecc3a7820b28ce474428dc2fd07162562214c36b092e12541039201087d1046387851286ab282c1208a00847f3a041ba8dc0816b02d44b3423d828a36e2114d40f047a08fc50e40fd84a63ec207bc3a91c7502d61d48e3b016a3ae407b89830f66261a07bc0f700463ae405a82290c7603f43df8a7d048241a451040fd816a260c07b8023016a08a431d86351d7210441838355068e19a4226844b085228245358a691c6a094c37c85e30e5a17e446d88e110e61ff430880fd0a36149452f442981ee008c35583070752497400e848d015e0bf44ac42299d720a144c140f79d7210740118307016a102c1a383a91c0e08a407b8a05080e1a843d486d90b960be64ee8a870f8229c207bc9091f1a2574484937f068e005401280f71ae625bc06a893e84530d1c75c8023061202d400a802504520c3448482f90f66288c9bf8f8d01ee29747e6899a85f327f45108681048229f2114c7b7085227fa05ad5391cde0ea475c84171c75008e17c80b50e0a08a424b8485089e00542268023091a00947ac9069148e0dbc4c4953920ba273431f850d139e275407b838901aa357205ac2f9016a2f7c75c8669068e180c11489a3089e02d422586ab1e4223544ef8649149d23561ac87b714fe2a1437985e311aa17e24d1c67f05f108a6114860313a2192451947898e1e543a17cc2290c063ae417c86470c92560a186ca8b0f662a1a17cc2290c063ae4ac6864513a502d6114860307523ae400e848d05f227444e4830d13c232843df89d90d56497405a430d9d720ea4301822905f227443c486852a72271c99f830d073a27323c4c9c913a20074246958d13be1f043db89d913c63cb435580b5816a0e2a31fc497090a113c011848d0e8641743c444298f7a1edc3428a8c85f308a43018eb905f210a4a9c8647140910a617c953908510bfe20482fe885308a430183a91d72007424686ab0c8e0e2c05a83fb08522a1c3e087b714e2497454644299d7227743de87b324ba2a2a1fdceb9148a290c3d787bb1492497451d42f98452180c1d48eb905f21aac3238a050e2a0e2ea7f82e705c2341218cce3d05be347217cceb90752180c11482f9090a0054342809a861b0a8471842f9803a12341688a170c8e18fc4f689fb084e1f043db89f513fe3c6c79689eb016a0e2c7188d111f0a32fa147c28f1c6210746f8428f882e10646f042858f7a25fa114c603075225341b3828f0c7e0a1421f84410c92121400e82d126e244cc1149248850b0094301894d051e18fc1d98495078e059414f83a908960c3471b8dab050a1aac72282f90e2a341217cc4b90cb2013c17390c1140605144d1428586ce0fe412c831905f20a14890902a861b180c4a6828f0c7e0b3c14f836708160ea400e848d0852110c18c83fb016a1aac18644298d5610a431f82cf053e102c8158715061b0c346698f851a490c3694b82e1061918fe31f8b62851f25341b3860307520a3ca9c843e851f0ea400e848d07f20ff41fd83f7016a113c22586ab0d0a3f4414789f913fe279434694fe949b1eec51d49dd8f7a1efc5374715803a4cda301ceb3068f0ea4227844b0c4e180c52b87150d0a19fc529834713ba18bc526825d13a5294e227844b150229ec4fd825d047e277a4eec7150d0a180c31383a9089e112c1a3862f13ba54e4529869b8d361872529c485002a294c4fc49dd9d7229cc3db87b5147e2a0c4ee8a6b1f2a13a45ae86d89f2b0d9c88f4a83889e112c310953914f30d0c7ca4a73889e112c542825d13c528fe227844b147e09744e843478cfe3ae4227844b14f21874310869b2a720d0c1a38a7f087e1edc51e47158896189c227860314ae29cc541861d0d5e1a6c75c846d0e292a0e75c844b15022a0c31787bb14f2293431e8a6a94e7295c30186271d7225ec227844b0c3a113c225825d0d36277c4f087af13c5295e313844f089629cc31083430e5526b600a802501f2295c50e89ad1fa6035c64c4ca193c21ecc4f14a738c0625ea2c8c5910a4126a639e90169203290c3148a3c8c874a7c5398b5c8c07180c32189790c5225fa321ca6d0c06189c1d4844b0c8618ac525846d0d5e09c448046438c4e005400e89db0c52274c4d489de8c07189c3218603145d0a3e4ac828f12c5294e04d8a17994232fc15a8cb2941f260c4bf87bd12cd190e31386430d5e27be225956e8e2b293c52887af14a5190e321867f0d02189c1d48eb90db21c5448089ef2b0a55c4152958a940b283c50249ef854624062258e450c0e38da38ac9fd13f627bc3dd84e913e90ea600a801d091a1b0c38a86b10d92526c480831b22f23e2450b83a89203526c48086c30d621c543019588ab1b561c4f04a2f945e2532ac5c44b198e181c66955898d021b24225844f0c3a00548bc83a90c5a0aa4ac2c44b1cda181c73c43a9875239d2a4dc6c90896)) (q (ReplayFast.packedGroup 6 0x35cab08d5d07260e44512423d8e7a05a424a8485089e1134012876f202e1c3c51a856b01ae3cb46ae816107263c94512420b9d7211343db820b050a05a40118485002a08f43c5863f0b22191c04c80dc8c8f0a140b48495004a18840b29395115518fe1428169090a005420180231aea1e2c1428169092a121400a802502ca0de41de809f01ba32649ca82b3240e27fa310c169090a0054201423d850a05a475c8495090a15acab0823d1aba10641cf838d1aa2288c50985c7115508f60b48495004a164479681611e4a188411e8a1301ae289a11ec38d047918864db80d71379164652e80d714450ea61428169016a3ae42278015089a009452183a90b22158452c8603143e03e41cf80d70c41180e75c8285016a290c1d4856114b2008c227844d077228b41c686030672265c06986218ede357219cc71106c60ce2301c169002a009430180f287731c443a183b90f0d180e1b1871102d20cd41a7c485002a0d3a2c8c44d2a76008c3c5828502d2121400a85650e8613b41a7c3cf013e0d3a276c169002a009407c84ec8acb008c3c5828502d2005401287851f921c4453d8a1f01f213b41de824313f513b60b48495090a00540128165080702641a343a982d212542428015004a1414537873d202e1c3c388856b01f2296450f8553064b035c6b74285850a251419283a9267e06ec8cd43a9864a0e9c142894500463ae44bf87bd13063ae42b283d10e223ecc282434f8a2a27ea192c3a7050a251405a80231d720c941d4834f1d6a16445438a1f0cd627ec276824108065632276c1bd09da0904ac34591869e1882276c32105a90d3e75c83a7075225141428565064a008c227844d0ede0d3c3e08a1f0482090c27689fb08070c8416c81b3051d0d3e75c8505143629bc1a7824113b10d3e5ef8a090e7a405c37780231d72113c2258fd114d618a412a834f08061af435a8e75082e3902201cbdf1412008c24a801d004a55547e082ff08064d5c0b38a2b29a21b3c1c5434f889e112c7e88a6b0c520d3c390891511c2485c121868913ea0c8436b45058a0a29dc3db8a6e8a0b1f043dc8a8a89db27643e089de87530e9c142894500463ae41d485650e0a13b428287c712aa27643dc89e28a0b558414244ed875225141428565064a0e9c0118eb9089e11343b787c7048255fa1d4c3250bde13b41e583a889db13b4301832489db0c9437c83a71d721efc142854f128a008c75a875314da276465085630b2227544eb84ed0a0a3f0c45c4325874e0a144a280231d7218fc2278565064a523453487c114f50c96227844d078229a43dc832514fd18fe31f89788c87112c32284e908d918fe01183c112fe188675c83a707671ef44c14285850a0e9e05a8966850b251475c8023074e3f2c1d983cd0c420a1475c4591889a112c2c8462180460f0475c8eb50eae29b4310944d0c8a5592310c9db0c4219145254621802a007475e8f8d04ea01e462943b39d72008c31083c107663ad4323875718f20ab44fb43b380460f0475a863f076619ac11489da8c7f008c1e089c720d208a2310ceb90f7a008c5d789fa874f25144c180230f160f4c1d384298a2a254a1d3c0230f160f4c1d343cb9fce29421e0c44f0e0e18021d9d33f233606dc28a43258ede1f1a105c70f0a21081e2428015013102d610383b3040e008c05a832508823ae424a802507824cac1054325864a3ad205ac0231d6a02d4192c323064902d610383b3003a0dac64d848d1f1202d431a80231d6a1f445ae940d07160b544f243b3890a0054aba809b06461102103c023040e0e9c1d9843307830d544a943b3840e0e9c2144207840e0c8c01182d2840f008c191957505a902d60118eb9092a005401282072aea218c75a80b508661b6c1e5863f07820ecc1e48165296a190c11780f10c41190e24a94b5090a12342758643068e4baca744643936626bc3dd89aa8c7f008c10380b508663ad4aba863e8c7705ec75e43cb88660f1c1e5822d281a27ec4fe87bb13e902d60118207016a0f1c75a8325855a254a05ac0231d6a218c10395750c760c8c1928141016a0ab44fd89c70c5e27da31dc0231d6a218c10395751d7218ec31fd40d12a518eeaba8495004a082e1e083b30792059400a802512fe260c4a287af1a92261c0788369041502d605a8eca8c5b16544554621868e2512103c207090a0054191809b0853008c2be895284bb113c225869a840f008c75a86d3040e1a84a3a836b0852097473a8e41057a0b5c4a9425d80461b4c10386a128ea0dac214825d089e112c53c862105ae15f4316442988823ae42428015013236c47fa878b0d01081e227844b14f2188401186d304ba125c24686a9040e10a428dca2f12f510a6011825d002a007424b848d0da6113c2258a790c421aa41fe843f06d201e47208c5704de25321fcc89512890976227844b04ba190c19286d28753278453e824114410d56a068eb4868f3f4c7de40b599a202d415989a0816b381c5b4816d030e372475e8c212a5a142c80b4023816a1abc1aa802304d2005400e844b01ef4fc49fc40b586aa02d407b83471d9a0ea469082e312b10ea600e9337016b0d1c1aa80b501ee008c13483a907f210a417d83430886146c1378c568a3700542468fb9044641ba214c3a905f90d561aa86ab0752146a1aac42906aa1aac05a83a90c76) (ReplayFast.packedGroup 6 0x49e07b856100461ae410181fd0fce08dc2828971090a123427586c50a32113c87391f30dc217ec100856506ae049c37886f914f50d5e1ae83571485049e101856500461eb4093871f12fd049e101844b123e1fe4093859180ca11ca2b2c991132e263c4c6838f1231080612c83fa83fb080c2428561091a13ac01187ad0a3203dc24b8495089e1134225836f1f261f3c2b485650e9e1bb4377870b04020d24997852503fa25bc0138015003a00944c3859112e50806242848d09d653a411b823900461b1410092770336553c2cac2d112a507f65338993146e295450c80d5074207f22c8c5770aa23bba100c495089a0074246844b050e447c1a58f890a4a16741004565846e08e42008157070a0dbc9ac45618a3227ba2abc68d0f2d154e0138015003a00944b38973042a24fa28dcbd305f91466324896a8a0b1134225902e89db01dca7440f781ee008c24dc485002a1b1c19089530136145207bc015003a112c01186cd0da203da07ec719129a0c14227844b0d761b4430e93f912f6146c03280fc8807113c225825104a62564353897a87fb12648f6407380e6504a1fdc4070d3d0f2e03a939285330a8c14c43b3836a4d121d4c44d2a310d461a88fd8874f111c24d439180ea3112039c93100e5082e29d820a86c70f4c806434f86d24eea19cc4c924550cd62509056864b1c143ed430d89f62102142c3fd0f99033e79a80ce80cf0004033425d855222fa11ec22129e108a6098948a806700cc4e0420b894250ca103c5c51fc9051601890208203111ca3540dd8312369a06bc22913b6273412189c681a709441298a0c81a307646d2409f8c8625aa011ceb900460a140b4809f01a2034c06b80dd02023ad40a28a8d0eae35bc2878590828b3ae41d387b30046027c75c80d101ba0e9c1e08a7d01a628841e582411941037606e809f0e0a035c1428169092a12142278015089a009404c90170ede1d0c0b280f981f22fac65f8175194503e66ae8d4702f2326206ec09f0e0a035c14281690046125c2428015091a1e2c3c2901d0805035e069809f050a05a400a802501ad0346069809f050a05a400a802501a2035e07c939101e1034605a80d701a22854522809f050a05a40118eb9089e11340808fcb07b23e8c3848a350aae0c9206bc09f0e0a26a2068c09f050a05a40118495090a005401280d301a24e442b880f901ba0a140b4801501a6009404f80d1272203e424284950ae2288452d80d71ade154c53883390c410346068828502d2027c0698015004a03c4080802301bb037475a4101892a121422685710e12144206eceb90eae0a141d280d302d202d40118e7b0c8e0f7c06e8e03059210747d040d1850a05a40698015004a03c405a84851332288410780d1073e35746a883d911564e543e5862081a741a404fc97f013e0404069820704161c444d440d3813e0ecc75c409f820200941428169092a027c0b280d3016a008c75c844f0896290c11e8a452aba3ad412e86f10ea61d5c3dd908f147605144dd83fb081252442ca86890d4228dc3d38a050dc209542fd8a3d1202178c78c8e9b1d8a238c28c88f8847b02d4521810101a626a43868711147a0e443178629147d081e080828502d20054012833501f21c3c4d44101804a0a140b48495013e059405a8eb905f2290c52487af148a081c080823d0c7e0d1a11ec0b505f2040450a8a431d7229243d78a4503260a140b48015004a158407c823c82033ae405a82f9040e290c52487af148a0cd40804207840e0a1217cceb9050a027c18682f90f6e28c41c6834f2ac239ba1a7c34f0c7e082a1a7c025050a05a424a809f02ca081c19a834685f33ae418680b503260a140b4809f004628b41c682f92ac20d3c226953b09d90be6142816900460054012878b0c06158450f80f914b2035c6ae409f850a05a405a80231d720054012809f03260be41868743077249bc07c820b14b2287c06b839f0aca55846ae42f99d7202d404f8193050a05a40118015004a290c52487af148a1d0c1dc926f142a03e411e878b1f920ef451e824313d9064e2829058813f02d475c844f089a3e8c4558193013e0be45218a4d1489027e1428169004612542428015004a0ee438780f90ad61e2c1de809f068e4e5406e4193850a05a419c8f26828b28940b48495090a11340a28b4f1b72371444083d90ae220f40c9820512162642069ceb901a602d45074339892a00940b2862d02c10c3618687bd0f6e2a32069c627050a05a40118eb9092a00941d483910e220ee40b289a9066a0d8c3db8505040e0d1c19c8561133629740698d6c840f05a410343638e220a140b48485002a040404f83cf0675040605a8eb90e2226a452487b5147600941428169092a008c1dc8165089a112c1a38d49067215842e885c7132228d4290835d0dea034c0808a36866b008c1428169016a3ae42428015066a1e2c1e7866b013e14543db89ec866b259c38889a9004a05a400a87b70a0a15840798363066a19ae38889a9090a00541e7809f0a2a27fa1c8c28502d202d475c8015004a0e4407c870f0c7e158433589a90a0919ae51d87b51352292231fc28502d2005401280f908231c3c226850c87230a1405a8023089a082c50a83530dee08f43c58387241a245c437953d082228d211eceb9016a0a140b4823d14921ed451d8561146a))) (q (q (ReplayFast.packedGroup 6 0x168c7ce896f26ca55da06bc0d30046121400a809901360d6c3e48987016a259c1e9955712fe1eb43428027004a00744b98711066e03bc3c6893f12de1cb41ae935e81a7008c06980d70e0a0d5c3eb8eb881af009c0128015003a25cc05a8967060a008c227897f0f823ae406b895d0e221b1c36685fb12f2126c37980fc81af02d44b3897f06b21f04011929112421fec79189071292258c1df894504260e7c19e40d385163ae40c9827900461f5c3e482d701a6035c05a8023092a11342468077077e08dc2d180e91e3e25fc4c3894912de0e044b84077804e005400e802512e625fc4c3896300ee25741f7929081af008c1e8842681a7080416b828b01ae008c3888eb90f921f5c227844d01a61d9437685150e5a27ec4e389ff13ea27dc1ae936281af0804011844f01ee035a1c0c3591179034e22780d28403008c13c83d31f5903be077820086bb0fa448a8db300ee1e62145c0b506ba259c145897486bb008c382835686b70f4c7db419386b6064c1abc30112e9064e75c819300461f5c4bf419386b6008c0c98eb906ae0d6c0c98eb906ba008c2ca8381195238cc3b282c71bd90e061528cab0eca0af470f41938e32064a1aec02304f202d42a980e9066e25d44b387ad00460d64106896f12ba49c44a486f5122e0efc437896307120cb406681c707a61de4214435b80461c141ad897f12ea3ae405a87c112cd0d6e13c835b00461c444ae435b80461dd40e3870512fe033401187710eea1eb438686ef016a4a441a9891710de0b64196835b13ee0e7451e435b8486254a16bc0b512cd064e05a80231352064a13cc279004e009400a801d12e60b5c1808eb900460d5e227844d0ed10c0605a896700461ee44d4898685af02d44b380230eea1c1475c828b8f8225fa13cc023092a009489d8279016a008c0138015003a009411a912512c6259c4a28973071a1044557896e84f332744a240b580461f7c05a424f804611343c440e981d21c3c100c44d0ace144a0fec70512fd03de38680d38cfe180203bc2d70401008e0698077002a00741ab807d004619144bf40239d6607f40118077002a00741ab807d01ee0c020fec077002a00741ab807d004625ec227844b0c6e187435c846c81a701dc00a801d06ae01f401180d301ef112c35f86c508d9034e069807706ae009c0128015003a25cc4c1807900fa1254242844d25f255cc485896f0ad2154475740d380ee005400e8357004601f422587e509d218f423686270d6618dc069828b12ce008c4c1835b00ee005400e835700f20c244bc895306ba09044a2895d079a039a069c077129a260c37880230f5a0d5c03280f706b64d8448e885504f2093c0fe80d286bb0e943d686f10e3a24843fd891711ba11343e989870e5e0fa450884210ec63cbc4b78183127e2f24485895c86af008cab486cb29d225aa180c077129a18ac51783c112f10b5e2ba85770a5225c2145c077129908be1178f52840315ec4a441fd803a123428d41f787c636a2093c2e105ce342203bc9830ac201dc274896a81d7149408985a280ef03ac01185610d8a146407b812703ee008c07581fd0aa601dc2b086c50a3203dc10082d500461b14aa7895284030d9caba8cb1087907f603b8e0083ef008c3d6844f08963f444bd8967127e0d9c3f187d505160e044bf898704b20d7438f872f03ee2562093c0eb00ee158401186b90a32113c2258fd10816154c2258e1d1c42559c70740eb890a158424684eb0a3213b203bc4850ac212342758519089603ac03b847281d7080c2b0848d00461ae436284d70a32113c2258fd101ee125400e812706ce1f8c3ea842d086e0e041fc80af0b460c042b280eb1d0a08045338a5f0af626fa075c0f70a321584246812706ce125401187d507f2168c2b286b9085a00740578301046603ac36287e3070210dc10184d7089e112c7e881fd05ae050428242d78702008c21b83670406135c10083571f5e0e54aaf82d6872b0e544f341fd890a005414f8bc30732026c675898f03fa28a21fcc0f7024e0d9c011843701d6155c3ea8497092a1d3c242844f002a1134012904b013215bc376912707f114a6226844b022614a22abc495004a059c825816481d7008c0938437085a03ac1bf41f783ee155a2b2c44d08961482075c0f70ac2008c093843701d61f543f186c50a32113c2258fd1002a113437085fb0aca511c2bc852105ae298c53289f114c218a45d94579892a12340f085a28acb008c093842d086e0df2282ca6314ce297c5328a0714c226fc34686290af63c52075c5190046158436281270fc60e0421686b901ee40ac0754381889e1bbc37886f90bf629ea075c48d092a008c09387d50a2e167421b87e306ce080c2b086c509ae113c2258fd101ee11341008e8506ae03ac1c086e1051a52c42884357892a12142b48eef0ebe3bea075c0230ac21b1424a848d024e1f5428b859d01ee113c2258fd109ae080c1b387e3086e08047428015288e03ac2ca420183fa266c2bb899483fb080401187ad03fa245448f8db311ae0d5c5358a7714121cbc2ab435780461eb42bb85790b8227142aa904b13690806545857714dd07f61ae871e824f080c01185610d72135c22780f7089a007411b81fd0fce1024093857523a21e6c0f083010dda1bbc1c280230f5a15941ab897f0e3e247c46b85bf12e9) (ReplayFast.packedGroup 6 0x17ce2dc84af213a137c45782dd895e111c16e451d807201447ff8fa705b60724187956d042d146615082df1ed513c616481a52609086e20a93192ada086a206cd2300ea390a139c5191ee909ae03a8e3d040a44247604205a43e0b6ca1693d109b9074670081d1040a09ac0e78c5684d7315c70085b9095e111c26b80492772180c01888af115a22c445b908b11320084424811f02460474803806d04d609cc206941905c910367b482ec84e7111c6a08e6b1b3202e478b80bd09aa3fec74482a90392062481c87eb043213c420691b6840b3bc40e8ce010a3a17cc62881cfa77222b47a18f4911324a6412a84af200e22c401088af119247140e781d1009e52ac2dc803124aa44dc1398205228d17ce700851d0d023142297c75f1fa90b767b481c30572195c7a89451285a464491191ad0be617dc3aa82dd0a5e220a345c75b16651a0602493b9115e22c40108eb50c0600c4036806b04e609ac08e8f69088e0bb420982e48cff067c307c0c322fa155a28ece010cfe319c779891309df013ca558031095e22b44588f43113200847a492ef25524a64803925504aa09cc42388e9118a147436e84ef23b2183a33fc6731a66135c35b863e8ce7319c335d1b91ebe3942324cbff0c8702e4642461d8c3a190c91f86c319bd191e91f8cca8c873804321861d0c8e192433586b119dd19ae9dc88ad1e86135c05c918119211926361861c8c8f1ac470086c318d6135c32385b90062422c08f8d211ae6472ca9b8dc88c8f02e476646438c3a1b0c778463f81723b0230ec61d0c7b1aac759461d9d5e38042dc8e3b0c3a3ada31bc41520b518b608f908a8c430984014461d879a4a9a301d3b90c03201c7af45fd879a137a1d8c2b506561d6c1d840d781ae34922fdc8af1ed23b0494b8e3c88ab00e47884399859e468a175c651009e12bc22391ff08264824a3288af115a0bac0808f43113214bc7b9845502060e640ed41958ace153200ac0150329179600a8fda8b8b005486445c1802a537a09dc0150275095e00a8256820b005408240e1802a03822dfc0151a69045600a81148b4700547b04595802a4a722bdc015261d15e600a90628acf005439f4565802a48122b0c0150e81155e00a90268aa700547b64551802a1a5a24fc015093d14c600a8f2a8053005401445298cae50b48048f308a370ae4a0245198e02205a289c37306ea455c6d24505904e414a279c2a52a0913b61548f3a83ab00d40ea449b9e764024a274497809e542a24ad25321fd0a6616f8298849b0934457448d809e111c25a950a8827104c8ff4485922617d4a3b4457a366414a227d54123011136171920885330dd4a7d912883af0a8c32c82e30532217c7bd8f69103a21dc43288fb018e3d94894853906224c9c34981d72682105c49a43e3895e0f8a1f6c657095e111c26d88af115a3da48c892471e86226414d85311ee648d408183ec889700dc3f544498eb616dc477927a88530b7c1518375085110b6299847d215910a6a7d90e4884f206c8504411802a4b1426a918f00a200e487c80b1010a4a740fd834502121aac9464403802a43e42558d3502b244ca1fcc46d1ea90fbe3a6838287d30dd445788ad109a22149418245075b0c1c1d643e389ba0f36a9288ae874f1964299837510c20e9a1e0c7592676244a051c0490a76225c2e290cd0392145c0518fe1200d0efe1648bb6873b0aa419b42e9806212bc22388af115a3d0c44c8f491ee64a6480392db05d21a2c175810304e621e49b6839c874b00c402484af088e22bc45688b11e8622640108f491ee64a64803806d04aa0fc408182731046211c41f88e90c1e179443c92470a66076a1cfc2a922050e76411853321e90e6641f88c10a390e5629d91e68713244c8fa88af115a070c7b48899054e195ca288f51232247ac80387310df2178c8534381882e0c4a176c2ad0cae0bb4a1642e59ed2070c15691492762445482982e50e7650221bbc03116110d7614f833686af201c959433d8eae16dc47a84de849b195c0e1884d1ed219cc8a9824c81ff010c25a803125ba33b426e920904d609cc45788ad03863da47a180a301fe0fc441082ad0cae488c338866f0e661be42f988f908921fac2799190866f0b9ca4f8f3a860307240f890cb1b490be6a3e841714810b5e170826f0542471a145c1971b4109e662880751a35093e728845919b509060dc91e30a8207fe061803d22aa05848be81ff2a7e041c893889101e1084e3d987b71671000e02784bb2286000c7a24201a3923c4a0fec015080e537a0c9c01520aa51b43d34077895e01dc48940fd84e2320207bc26f04ea3992077d2b31c7d03a6161952881af0e2c7a440d38ca2544c33740b58b723aba04fc38b105901de8da8456804f1d7c7374025834a35e2011c52d0c2d007639983e306ed005600a809f004600744b54023849e005200ec44b002a13a4236846f00ca192431382d712fe25bc00e894d0dea008c20183071f61008e01189a90e222f7c00a84e9089611b4324863d1402282c12089c8803b0b5c17c80150fba008a00ac0b512ce009c00a801d004a25cc03b802306021f040fe40779d72008c03b87670ee6405a03bc023002a1214069809b01320f4c24a8027089a00742468025089625cc342955706b625fc3d687c901ae257403b92910e860efc48a85fd1292)) (q (ReplayFast.packedGroup 6 0x46243b588b5115a07244688f4311323d242b982db0c0a4394719871d0cba394c26886ad0d521bbc72d87910f89122601e917922ba4de461742838956022c7cb8272845311b435240efa266468c0b4829f0a39014e1d28912804f009c045862704e64b4475a4027804e1adc045862704e608a49e48489090606ac013803d095e03bc934812f1e8622647b98f490ae64c840e482db0c0a0064029805504621aa492780f081df0a0c045862704e6009c257844701de1374457845705b90a0e045862704e608a40138d1d22420a0c92d4229804e1adc11443899a4e243c68f422984522c3c71d42298712022c3138273004e1c54257844701df06ac01e8d0509aa3f1491486571b5608a48d681e9115e03ba38ac389095e111c26e88af2702195ca3291ad0e5d0e260138627071119ae5878e3c8ccb4e04629448ba77a4aca175c4d10cc909f62a2849e804f022c3138273004e0bac13e93c909563c1a175c0270116189c13981ab05d60ca68978eb485d7022c313827304fa4f24255802705d6390caac8d2285d712ac7e2848a84fb009c335873318b1009e13e808b0c4e09cc013866b095e111c760803d03563e5c24380bd18b61d0c0978f8f22aa45f48c9427d804e19ac045862704e60bac7cb8c5b0906496c8c7828304fa4372175c0271a4a013c1c59208804f022c3138273035600f417580bd012e0a7c39f83290ca2009c33842eb8cd61cfc045862704e606ac01e844723fe104c45a897705d61c547e28c19012e36ac92d90b10e9f0a7c87042eb84060baa38acd0523fe1c54457473f8cd6022c31382730ca212bc22391ff115a113c68e8fc51b8a314c9f5870da2463aea335c08b0c4e09cc0d5803d095e111c399870d0cd602f404b829f0e7e3b043a08fc50e8739e4a148dcc8e8302f410184af088e349473c83a528524acc6e691d31d911cfe5df86cd0e7e425c4a0473f977e1cf67e58ec28cd7189c386873b011609cc223873d1f8a19ac20993811b551cf6223808b04e61cf420991ff115a3d0c45793811a163dcc08081c91b5614ac852473d9a3a47fc4568f43215238f239dd3811cb11c36399808b0c4e09cc39d873d1f8a3e5c245cebf1b96122c299870c8e7b0124045862704e606ac01e8097053e0cdc69c473b9e0e1cce045862725a209ca398cc591aea372c8a28ec68a3b22dc42488b512ee135428e472f97ee31547c88c188e5b01d469943898d1212bc2238c53071238f2332c5450cca127a390cd671ab51c766db91e11cd11c660278c5b1b9a4ee48e294ab1162072476480210a8e44d48ef8d768e2b3da47b7470da22a22ba379c659235919b625784471b72506473c452f8ebe19b4297463d89563b2a277c4ab1d7d09ce06c8cca83a3074406c844f19c5074606c84d719c6323405c83e3196d03660e88e0101b209cc1ae804f29563ac21aece0104e613bc3348eb306ba23fc37944ef8c7a3ad2139ce010e2a1c3438c84ef18a24b1491d82ad1b8609cc73744ef895e13bc0518ffd1d711c668b28e3a8a33146487247158e2a1adc75947158e2a02142ca835c8e2b4e0471d470d810a165475a470b90663da4a7346f3a70200c435b86f28e03454484246f39aae38fc08f85b321151b766ab8dab228a38fa321c375161516f61ba90d681b3074406c8eb722e23adc2de866906bb3144254827906b916f626b93811a3602e471d407180e239e21aed1a3288244ca06cc1d1095238042de804f0c863c1c36e835d18d901c603880d886bb013c018835d1b0e047c40a435d86ba478a36ec03906ba026a321c1d10b7a380475b86430dba48fc62846dd98a200e4a2f8e3b1cde0b8c6fb91a72649190e32186c31d65190e027951110060e7471945bd8b7a1b7469c84d70de201d432146f18de212a416981bd226631b2378c4a9234631b236ecd3909ae3c1c05c82d71cad16f637885bd0de60b3c1668e0118a2346c962813b0db91bc62de86f31c020b3475b88ff0de220047b487008e1316cc9f347078b663bf2379c4a923461b1c6288e0123c61bca380d2971c751bce8dc86f180923d7c89a8d588b7b380426b86f1059a0b3c22085bd1a3604ec2ef86ef0f022c5a377c6371cb6106471945bd8b7a1bbc378413b807202148c684d311fe01447ff82fb20560d0c12f813b00f11bbe16782cd0ddd1bc62de84d70de248fc37986f58172316a379d23f17ed1bc62de86f117de3142378c5bd0952468c377cc6f0d4f31c4737935b186916f670086a7059a01242de46dd9d623adc7378e3b2822370a2dec8ff0b791a9e0248e0109ae1a9c68d80b91d6d1a9e8f185bc8d3f12a4042869b8a76134c24f441f9fda107a34bc03704b91a36154832b023e3ca22dec5bd1cb6355c89a88071ff916f630e85bd0d030b5c76a461da61a462a0e8c61d03a2332a2fbc2c30ebe062484d414b855a052a2f9c2db243d07467598eb51c023abc0e884af0be617dc340868d0a0a39ba346c4f11c751a0670085f3009e4cb46e145058a0a46fa2fbce010b724d0a2f9c0650be617dc34686810a5a12bc2238075055a195ca0d90ad1c660b6c0d290b08d1b17dc03286030d0309e4682460380ea45ec71f45f7895e111c30180750bee36ac296941907d739141f5921e8c0712bc2238d0519fa506435b8d248bef12bc22380751b5638fc29984d31ffe0fae16d82ad07d5) (q (ReplayFast.packedGroup 6 0x12bc223862d00920fc414890928c5b0aa46204601804e0aa46ae45f38526009c0458273254a17cc8bc802b0a6648fc2238601009214749528e6e8c031b0c62b45f39ae6357415483a70d5635da1ccc53310664644a2a4293852636bc14983990a6612bc22386011c85113601785b90c590fc62578837116613721ccc3f101760a4c2268627004e135c01b83990be6076a38ac6fd226517ce01c8037017614cc22384510e5e38cc963851d06560aa441c804110a245a49f84399985e09d49d54293889a0fc41cc82931b9617d44954293922622bc4199093088e12bc8d688b512ee09c41508292873311341f887150e6612ac48988ad1e8622d44bb88af109a009c25782710e7a17cc1cc84ab038244ca2f9c271007212ac397809b053e4394a8a830f19f617cc6de4733922622bc4198447095e46b484988b512ee09c401c87328e7b00dc15a94528e6712ac04d829f05270a4c18747158c4e1c52226c44d1c751cbe0d88d78889b370c22684af0a66111c2448eb48e3b4e045fb444d87e211340458273095e111c0738039257a1c7401b80bb24c620cc3f592c7008234448e88e848e3b02ec95988af10664b1c737444d8e3a11345878dca8e5b4e0460c444d8e3a12ac073803922664af40b4804f089a36e46e6851908fe11243568dce8e3b0fc4332c0bb009e111c872844b102d18068c894ac8913518c26e43f1804e022c1f884891c0209cc3008d57004e351c0458273095e38048df88af115a009c33246fda57a0702332c533095e199437e4601895e46fc4588021004e18049738c008c0312bc8df88b10042009c30046fd895e111c37bd1911ae9199601c84ab01360a7c95e95150cc919b67af8bf48c033d7c601448987e218043368027095e111c37b84891a8d19b6013866d1a8d1bde0138d748cdb14cc01c802709564af404d829f0cda22bc45691150cc919b69598d832246346a332cd771aba1bf46784601804e35640138573895e300c30084dc8a5f3d7c60543f1895e13744568f43004e43946ab4255804e35620edc03909564af40e0809882073dcc7a48573246a0fc412a810303b6239441f451d82ea02ec1ba87ed106a40b224dc26f1b691256027849488af363c91f8c08804f23fc013440daa3e49e21fcc16f07d3072c7ba837507831c2c40b42b18b621872141c9770b6622d4270422983960dd40b794e681cf022c1398027095e111c0298fc5254a039c024822905ae355c6d58e33005e0972114c049254a3f1422382291aae36ac719802f25d908a69528fc50452091e01782a11ebe09bc9d5880101762134a298db8845335dc6a38d5d05423d7c26a90390ffd039e9528fc5180630bc60c8c41031e00dc195853301ce185c62d40e7a54a310415a8fc518320bdc1be837507d22c0455492b309b6039ca408c550b5247a2029c0531a3501de0cc911880a712ac1018077089e014a060c3a509b901de0278447180630bc01b90e50a32205c7a186590fd622b462d80bb256630642d18c54804f01dc06082290e5a03040138229007a314c8bc80bd1d7e39c432b82b123f60f0476086bb1d8508a67ab80bd1cde081625784571d6906ae8dd8bf6804f030403b8027007a022c26b845104e60a0c0d592c9045211c46908e75155a3f140be8dc88183030471e82051d7e0a0c48988b50fea25dc457884d00ee347401380cd289a0ae433282470e5e3802102c0c11c7a4b4470091831ce20a0c138931912ee23c2060c52f00ee009c060820486a70b4c8d1432d8bea091e13892a1048e18cc18986f706a60cb420e8faa840b12bc26b849b07f2103468282050da90fe626b8451122622bc45a81c312ee1c743978e0107f205a40cf81b70b72244c45a897704e24c6474482b90a3a19b21fcc051007a0fe4858472f807a06ac92d90b10e9e025a38ecd231d1e3d4224dc49b0e2b135c22884710cdf0a241388ad4818314bc03b9183095612bc91281ab033e38048df88b5115a22c44bb80210c7a19bc6828e331b56468c060829f1c8a1bf626a90388cdf16e4335c8b512ee12ac257827126323444150951501de39e231ec66b0c7a3802335d2e7185d18f69738271263231021bbcd0506ee2fda297c077004e022c13992d11d9612bc2238d211f8a3724244c4dd0a66518a03bc63d0a5e122403b804f0cd647e476080bd1ce21aec161873d090919ae29780771d7d18f603b852f0cd63afa297c03d22f214ba304c271263114be24480771c7a460c738804f014212bc13882b506324c5a244c0770507009c75e40778c7a122414180270a5e54840e48077095e18241ac8e008c1306ac0979305064608c2297c2831d690d662dc812a80ef013c8fc80cd09ae1a944899521177647f403b88af116a072408183f105b6181430488c9038621344bb87f50e2a38042dc94ab0bea14bc15685f50cea19bc32783591c8a1e7471f435984e20c4c123863306b21bf238ac1ab025e08cc97a82308d4b4574721463d89120a0c01384d708a211c40a08b1f0bea4de462c449ba37630ba244c027011609cc24d8489045306ac097803d09ae114496482288937022c228827303560a0c0508027007a135c35292c91f2e18f404b8e7518ae11c414f875f1642126c3c586bb0e811a960138489a2ba3952141c2830912013c14191f9230612ac257923f279238042dc91bf2956) (ReplayFast.packedGroup 6 0x3426b8391072a19248ba8ed0872b00341f1821b00e20a441c8816b0412009c257844707d2012489a87ff0042226445890071ffa145c76983950e610fa605d8bff210a3fec91d8041039200dc2de8e88872305ac05d8f7522de125440c8f4318fa227445692fd246a3ff46428517072a321a148c0710412086c1f1800d0952009c1488c0f007201d489983bf013633d40b48e89053e0fa2148c203004e135c1488cf5017248ec6ce92e71d123fec400816f05520dd40e4870a85233dd4a93881880e311bc05d8209059a48fc10d862707c6080c00684d708a211c43588291017248ec5758391009244d408f807110010e46154839085230a4424491751a49122691f829117f511be104923f04360f8c101802709ae11bc3588489017235da244cbf523f633da237c29107c508260a78e4307c6053c2378039001a517c719816f0436080c2548027010a355c05d80370656122468291a308220a7c722837504124682244cf75092a206471f889d0b2a4bf4722446f87c6086c0a78e43004e053c6ab800d010a30bc8ba86dd0b2a391210dc3e30406086a12ac14f04a90f8e700814f001a0f8c2268e33254a390a226d23b23ae3a221f1ce0107c605d400681b3202a135c228841388de2ab21f1c027001a053c7008d7523ae355a1acc1bd22650cb625784dd116a1fd44bb88af109a0ae4196421b811609ca0a7c14f08a2022c06c821b09ae0eb41ac84af09ba22bc42682b9006e17d49054359829e022c06c84af0436137445a87f512ee22bc4268e01001a12a41ac43ad8c4e104a10dc21b029e019426b845101160364313847104ee0c14032862705122b52123c305070e10542208b8a8437091c60c8dcb0072053c04580d91c020c1400684a9010a517c1d68cfd00a244cc20881691b72086c2d9813b1b8d086e27088b5116e25dc424821a875b013c7b394ab1b8e16546e643998c0e43ca123c14f001a091c1cc808b01b2380418283e30de2114404580d90c4e38040b5830509ae0eb4a2f81bd007211c414483f184e22d2a1d6c08b01b2380418284a9075a468c208829f095e09c4a8a82931cf10eb61d68c4087c70c145fb80390de2517c68883ad84e20a4a1ccc247029e00340138c0319e212a489981bd23460a7c04580d9060a009c25782d3082254546bb4247829e0a447004229854608a20a7c00d202a1cb4123800d202a009c1cc814f0ae50e662578247001a06cc80a84a9088e137445781c3115a195ca2893ed0ea21f2c62a42478732376c1cc800d202a021412383ad1832012413b802f1eba01b46e680210d5a16544588dcf2976371a123c3e3254a091c0068399202a009c6a686ab07e10f8e0068399202a307c1f186ab18450e661cc800d09ae40543138451082711c418286270cdd0eb6182800d202a189c14484d708a211c40138c0304ee2b521ccc3990176003480a8413075a3e0c015956b18b1104e1cc800d0366405418284d708a24a9420986ab048e316c35f86a688270c142388289155a2b540ba826f18910eb61cc800d0cca02ec80a80372ad62fea1ccc0271aea00341cc9015004e135c22883ad07e30fc47af88011ed24a5c6bb43ada54a405435590b31aca11c41da86428733003480a8027095e0e64876866c8733003480a8027075a0e649bb83f187c630421d6d377181d0e660069015004e02142ca90e510323d0c01088ad0a5e53842d88f5f181a1afc6094359a3460a7c1964293854200dc950832b06ea08244334291aa3e3dd212ec721186d053e01780490cae12bc223891309120a9c45788ad116247d494d85350a7214dc0e188990042178ca28900700d61be442740c98fe611fc965400d801a009c0458d6f1b8a02ec0648e0104e605ac6b38c5304ba244c45788b5115a070c41989771e86452c7ba8ebb1a3a134c03a8fa71ffe38f40e482db029e40fc29c8537054e24aca28939f0df217c4493425d801a009c6b780c91c02359c62980391d7e13bc38a40c9801a37140138d6f095e111c064825d052201d424b8d1c852300340138d6f1b8a032412e84af088e38f42448b0f0a6a1c3468e425d807202ec75f84ef247e1cbc04d91331c7a39c414f816906560dd401b825d1a3a448c75d853502a620e4428885f111209141d6829484bb00dc223804f0a3211fc28e40c9801a37140138d6f18a6032412e802f009212bc22391bb02963af445786b723fe3b0212ec00d0ce50326013800d1ade00bc0248dc5088e3afc06492a51ce209743588ec08193009c0068d6f005e371405d956b1c7900361f882930116003470082730192372c102c4af06b10326182876b0a6612bc8df88af004e111c37b844d2322114a006cdc305260fc40068039259212bc2238eb5285239ba006c5f302ee135c228800d0c4e11c455681b109ae1144313847102822c7c10294e2801b104c22384af0be60124064802f02ee02ec29982910362003455142918732498a006c291001903262f9802f009214cc2578447053e0b24064851d1d1103260648e6e8827111c62c8c5708261adc62d45f3804e35b21f8c29307e248fc01384d708a2351c60c844d1c024a946dc832b0d8611c46e48b0504ea4b0c56a43f1852648fc25784d70be60fc470091bf0ed622c401086b125ce1bd45fb43f189ae48fc228862708e20b348bc92a515d600ac30080bb0a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2064067806886bb100c0ed80390e5e12ac1ae85be881b06c489743f98396109a1f8c00d1d45040e08192b887db138c12243e985be0a8498b43e3a78e0f8a02ac34b06860154065856087c74f8c2a686e50bfd0eb604480c300510e96138818f0702105c80783b0872b16bc9f34391a84e38ca1bbc3771d010e262388ad486ef1bbc70b8de2865b0cb4627435d89aa021c028921f1f4e00e489982f502b2070489181e30bda00a427f80ca82bf00640af432d84de09d472742bb84de0aea194c2a119650ba68c38eb685cb0a9487742dd80a20a465e98f8884fb11b49ed42738a1644720b1c19b06f6058a135c66104f9097627d852084ab322c8918cce849b0dd44f4421b8542404a102c1dd2465077e3f48d32822f0724299811683ab14fc24f400d83aa00320e8c8092651073e05d8494835701440d541259ed204920d5d3d528fd053e8418d6c825700d414a82970e7211fc32d90d90ab21bec281888d114624b446f87610bf2440a08dc19129b5035e3568f0480e30adc01a80538b6e551a006c00d1995009e87e912c801b009c02981a70019009e045802704e6035c006807100a612a489984d703561c0405c91bb18b5035e02980d70019009e0388053004e0034073cdb1002612a491d854103bd01c60068053258a046c617807101ce046c0068fc51a15046e029800d258a046a090c1a70a8212a484c856f0cfa007c89d411b8242003404584d708a2046c7e283ad03a10486029800d258a039c029800d09ae114408d8fc5075a0d7208dc0e70e39040e40e82df28b5039e029800d034e035e2a0952103920584009918481830ab4551406d8a5a16ac47792b280a70034013805300da035c06080e7247e01d42788d3d19e6344c48985f5006e0b0c12640e78182035c313806d00a6003426b84511a3a3f1423880e70d6218fa073c6270282513458f40c1801a014c0368d1d018212bc7e2826b1d7e100c8bd8e010bf64a0475d40c1801a014c03680d71a3a3f1470080c11d7e12ac62992e717ba008476088b10b461ab478784e08183009c48985f504ba508445a406d80a6003425784d701820c1406b862700da38042dc91bf115e22c401092e701ce01d405c8c5b0d6204ac22940e797ee48fc2788e8f1a4617dc688406d81ae189c0608053001a009c7e2819900da44bc27881411d1e053c55980e719e9035e029800d011609cc7e28d1a80db00340cc912f1f8a348c0068fc517ee01b48ff947d25660e24692406d806201240068fc5004e33c41828143115e22b44588f691132008494c806b00da094c090811b05ca0bb2060c053001a12bc06b81030072073c70091bf115e0304102821b1c86180c201852d222a391210dc5b900723ad4012866a818312bc8df88b512ee0034682827101824c6469180251a21073e31380271f8a066488281411d1e2acc6828cf11a46063c4898d11039e22ba081c627001a009c25784d708a211c414483771f8a38048df88b5116225dc01092e70c7a300c61781a503060fc206bc053001a022c1398fc501ae441469c800d011609cc7e28d0b001a022c1398199220a3f1401384af1a4233c426e88af0386073c6888103217634920e7c38705b9040e688875f031e2adc359878a81af003404582731f8a014c38e8d04818317d42dc8913116a1fd44bb88af03860cb415c8271217e060c2428f31062618cc9be875d0eaa194c20d850328921c7a029c0270116014c70082730182035c75f81cf043648fc0818ec122ea314a10dce3d1ece3b020e7c08b00a609cc0608e0101ae013c00684ef1d7e168ca558eba81af013c006814323f2035c0e78719247e3b420e7c0d7009e52ac00681cf1d6a12ac2d1923f18a9035e25791bf115a3d0c02791f90142035c25791bf115a3d0c02794ab001a1a9425585a321ca38fa081cd9117ba115a06cc0251c6503060458053029e09ca029c00d00a603040a780d881cf063c74440c18182014c00680d983320ca2060c0c1089e3ada060ceaf0d12080c00681430cae122c48980e71159014e029814f0182040c06c8e5104061cec17491fe81b303040818e510d12003410183a528fa4acc06c41038182040c2278e448207014c71e8669001a06641018143185e0ab498282d3070e0fb42db85ab01b3396c4878e3e81832c3c029c0d926f20364029804f001a457406091f9187d039e7a188990205036606c821b1c8638f403280e684374ddc06c40c1a20a390a029c05326f21a94006910522ba30ba029c0d926ee03643448203095e014c0608e6080a7036471e80650142009c02940d981b212ac35240d9801a49dc8ae8c3701ce30f2006c00d1b8501c604591bb01b1003600680710406022c06c814f9226028e457802f838600ae32b82ad1e610036015802f001a1144700923b0366135c80a8e6f02ea104a017c0a3001a38040a7802f1c7e4c1c685402f805600347009015029e01c4617802f009202ec29a84af088e42d2051c071091a00ae700802b001a01c40138cf1260e35c429a915f295900ae0068e010366405403886690952009c2578255247636c404e802b053e300c2068d710b8e1f2c05190710ea2070ca278d76814706cc2548085241e134405182098bca1f2a038c14f001a12a41f1820900e2086c0328039077e026c744829f07f2114a10dc29100e2082410d83e30406) (ReplayFast.packedGroup 6 0x10445c686ef051e383222bcd1d26ee38f220cc26f04ea3902208cf0f1bd238321f0c409240d0ebe5cd87b317390e061ba82d106fa2dc21abc47515a900460088ea285771d6c06e84190392410c1d740d787e201c462f401180e20fc400880d718bd0a0e20b85b119f1035e06b801106ad035e355801100e2035c3588c2f17ee4e2c62b40d781ae0044038808725e2165462a84b109e630ba008c01103ee1aac15d828301ae0044258955b0062334413a8c8b26aa328a15dc01105764bc419442bb80e2004414192f1057632cc3568cd5297622d44bb941d061d0a0e14180110062035c03886b105120aec4a585951976323ca8d8ce88507004406b80870b2a3372008c6ab0702004406b807107e21ac4144828307c209d44a585951a564b6472443e19c961044696428387e2021c2ca8e9880230e0435580d70d6201c41418289002209d44a5859505562604888401187c2252c13780f700220aac6f5894f27820b421f0c5951df10a0e141838189620aac888428381ae1ac435580870b2a3be402e84cd1c7e456465c41eb88ea406a06bceaf05060f8403880d703d616dc3568c5c81af0a0c06b807117f50c4e0418c268507035c1f0838104ea1ac414183130b6e1ab469d43138626342a208c26f056e010c887438188de035c1f086ab1a6e07ae01a84b52671035e1f081eb00e2115c20892f117c20b6c1c085b701ae1acc6384381806a30d489682b70701104622b841108df16dc35580d6882307ac1f0841117c1115e0f583e125e22f8416d8cb91c75104616d8035055634341c0c493070220421f0c3570d620f841378cb687c301c41f08ad50d5611d21f0c0710d560a221c0c479219d0d762db861c86af01c45f94313a25a0f8427042838086484a126c3571ee102de028807509aa02c4237812c80e33a8c03883f1016e01d435584ab08220d747cb91a3053e38041268eb3243e0b6c138830f12ee22d44998eae849b01d41268e3724223902126c4ab243e43e42df84d500a20a0c313824c816f332c05b807103d648440958eb3225a20444bb82b704e24ffc246412daa2e02ba05bc071016e448c70040b7999607ac03880b7062604b4908805109aa021c7dc8f891d7a41b4126c30d04990c4e038812b80ea38ea05bcccb03d604ac03880b7025a4844759412da83a32e205bc03500a201d426a80b11f1202bc9ea8de11b5604b416d81c902f60aac22b8b5f0126496c01d8e33101224dc0d68f41016e03c2126d25f243a118a0fbc3f119ad04ae1268071019201d41f8866903ee07c47f582db062648441c08cd11d7a390489682b70b72061c408880f12ee214442f88cb273e04ac14a8e731ae50e0671d8271054232e410d830f199a11e42854313819219a474b8381198e38dc2dc8187265232e4408880f12ee214442f88cb273e04ac14a8e731ad107de1268071019201d40f5921103ee334476284ff1d7907de06481430cd212541388521006a44b415b8811101e202c999897710be232c457831327fe4a0475d85b9030e4e3c23b847921b2156437d81f705351486064849504e2333466792b3116a25dc3568cd509c70a849ff44959c7e38f427f8cb2850701d4723424d80e20814700415b82e2072c25f85af01a250d2038c0711d450346422884310663d0c92640719a3607ac24a8085007248fc908807102b6556ca2f859501a209347208dc91cea3b14438816f0b6625b44219422849b02142ca803928be556c1268283039653e427188ac892f16cc75842839b8e0a0c290424da47e38ea068c4b51c0e37846f88e0504e20ad4068849682b712540f5921100e238040ad8ebd0b7209344a38dc8849b16e4908923f1c8212ac12685a31d8a39d40e981891fbe3fbc459937282b701c424a8e0102b6093429745378b72251c6e1415b80e238040ad852f9b861dac75745218c1236e2285c9c3237d056e24a923f00e207ac70084ab0cba021483d8039099a015c25585a30bb24fec27088b5115a25dc7a188a702b63a143048e3e82b712d429580850cba074c92c858705b61e4435686a90dde11045b6815b0c41140e15b954689ff00d4258808289df098423144e39e860b7c92c448ba36247c21c0c2ab054232d2126c039004901c603884ab0072026c14f872f27924054882923f03d648443568e3b049a37147388ebd1d860c641388381292e21921d2ccf11a3e0ec4688424d9cde3acc6b683a51d7107ae1f88e9480e301c4697807109161ac466c92111dda4e2c72640719a3601c40f586ad19964f0475882ab09c507ae24580710d62556c9088a17049a13bc2ca81eb06fa0b444f495811cdd13be50b8eb10d5a138e01a95470b623ae2126ca1719a232fc6518cb304e2138c667859503d60932271c4b503b2125e16f91a8892b346c665848b24221ac4759938b1c7501c66658d1b0d623abc71d8071091b1ab475c448b8d56122a126c2d106fa0932245c3f10d62331c68b8e9b271638da244c6ad1d4112161f88ed688ff12c425a8d2a88df01449ea834502120a1c83744579966355c6d58af51c7d095e12b82868193129c2a085be806f00dc1ba82a90a3a02ec06443b1831e105c3ad900b245e0ec21fcc4bb009e0fe2229c4a706761c5c3be8570889f0dd4209c4711711104680a841085330a8414c440388822b02068c1d301a1033e13792b91e8e)) (q (ReplayFast.packedGroup 6 0x4e9c0428595095644c474080f71836319461980d717f207641f7903d16d60b7c5c28fd7080a4d7403040d781923a0403880f70022033c3588c33056a19749d38c1b065a0a240428595095644c41f7903d16e2035c5a4816f02ea30a49688c0481af06cc06b40f78022021425591310cba033c9d383ef01923a0403886b1065a0a2407b86ad05522dc40a9838d07260e6c5b98b6f078a2e020a9cb4703660ddc2208b7281ef00c40088085095644c432e80cf274e0fbc06480710d620cb4144852b053e3a046e0823f01ee35ac19580bb02ea0914930815281ef4b440dc82951bfd035e02e84cd010a025405880af025a17140898f1d0475033e35580710192318c06486b101ae004406486b1019e4a9435682cf00e20cb414480f70022021425583a5226103de2ee8e3905422de46f48eac819f004404284ab2262033c1f780c900e21ac41968289047e2b42067c0c9019e1ac406bce3926ee3462067c011010a12ac89880c91d0201c43588fc50a8e0cb498d8ea71c723a946ff8d6b031216bc20a811f1009032635581eb0022035c03883f1019e1ac41448471189a1ac435680850b2a032417c8e371a2e0ac475040c9859e1ac43569183010a165406492a5049609d40be8b74819f07ac03883f1189a0fc400880d703d61ac4042859500620d5c067828304ea03dc23f8e491b5a4d5468342839cfe3ba46e98d2d0532392a067c3f103d6004404280d70b2a0d5c23f803100e21ac42a081a7019e09d41ae80f781ee0fc473682b5050612221aece491a0e4aac92a8e0100421ddc45894bb1cb5033e0d3854100620a2473f8d2d1c96010c13788ff1afa114c19589cb019d0d5e03883f10022035c0f586b1051212ac06485bf07de0d5c13a835d089e39b21aec0d7019207ac1f88dbe86af004425585bf01ae03241f7807107e207ac35882891cfe374c725837504de104a0f5c6ab03d50a560b78b48852705d455441eb80e2004406b86b1051207ac14a865d059e06f48c186b1010a4e9c2ca92a506ae0d7413882931832300c9338c2686bb31ec60f8c0d24ce30b21abcc39182a30049338c24852b004406b807103d61ac404284ab226219749d3859507de0a5404285950d6230d41388c41056a1ab462a828318b90a566248c7b183e30ec1ba8709185a4b440d98aa902ea30320f5c01101ae54440f542939b8e38146b882a102d62d1a125cd731d8a37248a28e0683d707ac12582750022021432e80d7274e1ac42ca829305420a5435693771a3e0a0c6934295a6ee3442149c275006234140a384b51769092e00880d703d60a4c13780710d620a2432e93a7010a12ac898859507de0a84356824b03660a5423a82a104de2d2c5c48393071a34fa14ad3771a290a4e3588e5483d701c4358828903d609d41ab41eb8d5a0044042865d01ae4e9c03886b105121654149916b1c660aa40f542938d5a0044042865d01ae4e9c03886b10512165414f81eb04de0d5a125c44104960a4c14a8df91b4a38b41ba835c85273a146ef8e2905263652125c4410372092c14a8df91c5a144c1aec417170d0a562d986ef19f1092e7428ddf16b238a20f5ce331cb636d473284b10b620dd426d88af1ed2507414a41038e9a0dfa06bc07107e2040c62681030022035c35583f11d2e460c1d88e9b126622c40108bf1023e35a2081c07118a21aac0f586b108ae004425580d7059e1ab408181eb0d6201c463a8ef10cba0214268849f0a860bac95293cf0c0a1864376877f27b217bc31887f5116a13846f48ec283d700c400884ab0cba021408184d1093e14ac2d180d70d5a0b3c8c186b103d60d7413a92dd1a4e33c467e85b728fa05dc45788b11192213401085590ab62fc43a880d527b217bc125435d9c823484767804306b907ae0388011020612ac32e808509a2127c02e93cf0d3a3eec2cb81ea820701c40818c5300e2004406b86b102061ab43558c2f18ba31541f492a5184d0fa662b92b3116a25dc13884e287634a9470041038022035c35686ab0d62460c03883b118ea4a942088d6f1c06040c27043b18022035c952801101ae1ab435580710bba1ab471586b1059e460c144841916f205f61508e5b1aae37847fe8103823e4a2a06bc10302fa035a07bc47f1a56392407b838980860fa217ccd2b26ee39220bec17d04de040c35880710d560a241c4417d87e2040c3588e46820701c43588011076211e43558103188212ac2d18085226214ac6298c350d5a0ad40be827105f231720becbfd183e320c0be844888f301c400883b1010a12ac89886ab08ea548c94443b18d56040c3588071188201c461782b508ea314c3568c730bae31745dc875b0d0a2f6a081c011095602143588103076244c429580710d5a1aac144835704de31d413a849b0722396c0be84491a1d019e428882900cd0ebe1d78b8c88ef26742d58b2a876301c43558be10d3a4f3a1d2c05d099a2f84494869d27f90a3e1378dea82071aac3568011010a12ac89885470d620a3c20c8103074a347471e8ebb1d860ac602182b0874b0ec49bc8d27074a34121d8cecf1cea39046b983b11d89040e237829f020611dc68e8e3d063212d4a764477a6f2349c68282f91a21040e6908ecf1cea390425a8043082e040a237c03d033e4d9a147c0710d621aac14486ad0022021425591310a8e3f142ee84410832) (ReplayFast.packedGroup 6 0x35ac47d804b26823ab40b9907521e902b62e98469036a148493584370ef6492c96f84f517620f7c31a86130e2e3e8c3f34027804640540fb8559004e448c0568e931d4e12dc0c580110d7e3aac1d58eac831702b401385a71ad6448c75382a503161b5c26a820509123ee2013c027001a345c25a8f3d024a3ad412ac0111d3d009e68c80271d2502b60119015015a03b412a81f681db15cc3bd843724d606d42e99123047204d47c580ed22420f643f340ad804640540fb80230ae6174c12a82dd001a39b40568035078a36fa16ed1230ae63a4c754818b1d4e12dc1cc80111d550956112800d1a2e4e2c74d42259a324e2c754418b8046174c80a835522463a9c279818a80ab1eb4234901500aa53f404788111206089426592df0c0a104c75b422590123d0c40889030b4a12d475b8fa5289e24ec063858108090156234807f00aa18e42cf41d79d6a0fe4896405588d2015c01d812f035e244403f911b0c7224bc230402384aa075c01180391d46015400884ab226610b413e40559d46075c89180231d7612c412a8fc51b8a14d418c8ebe804709540eb8fc5224600e47518055002212ac95e92b12266026c216829f004606ae0068e9e80ab09540eb8fc52246014401c80851d463ad41d386d50dae10442d3932125f612140d892c1086e44cc14f848327aa3ee416e81ab0392089402a86450dd21eac3f38751095a126ca2788ed1e82432c6e1449b8822448c74f849b1d9112b620891231ad2126c6b84485a5620d4474a844700461d0a1d3d12300a200e404282f709aa02c487c921f03c61a744c2948508da118c497852300521bac11d41d784aa00e47518485002212ac88292bd01360a7c0eb8d1d1a4a33f468884b3074d075e17e838b12ae12d47378dc303ae3ada242cd1b1d462c3c75a427d801a3a5a12acea309c60954666800d1d2e2f840f382db19723af212ac4e304aa2f840f382db259e332a12ac4e322463a8c12a85a71996003474c8d690962488212acea3091a3a8c271825522464ac413e852884ab448c02880a1010e004426a84ad1d6a3e2434c849f0a56121412a8cc719a212c42239479232d121624284f7801a3a62271cccb1a36138c68d80111d46112475a40f3a24e13dc079442d885a2f822d3c051007604bc990459f89964b7a03fc03b025e01fa2b9c6db00221b621fcc81107f220222b8c0bb08fa46722adc00d1a5115660068e948337066c11a442d80ae0bf44949245043a096403c43a78cb20b84216402380463a1473e852d088e185a011ce95088e0e9c0118dc68a8700d49b441e780a211a40f344e39d6e04961718659054a0494a51881709c514e629c8b651ce114e60c892748a5f14bc73881791b8914be0c8957c8a53003474c8e97244235a21f9d0c501210c564188f4c809b12fc2d7852d20d601344638651250d01360e9852d20d6062446388cf1e86229c9438849227e4bbc05385870caa0864026879707e60c52093c1271ec51486241848f076514766f28c35023e356228dd1951011144e08f8d6c8a17216445743f992ee240c7a183f8833b4d0c68d40ad833a15040ee9251218602b424191072741140e70092411b8513fe7008e6d02de36fa279d0151992174c0da84371f3608d46b581c903ba420c6e0418ba02a332401a8e8103160f146e0418ba02a33240ce88d903ba48dc0c58d6a840316cc100418b856e3a0416c818b125e2d12100c201254d138e0008f6486330a9c32b84e3088e3a5c2088319065a3af2271d0ad0c2e0b6c90f8ec086330b6c5f08318899b4d0c68b449b8a5a12c42239486892b10449088d24892707e455e448d801a331a242c4b1001a121474b4233832e08ca244d0371b8112162d583e6849309c42fa824888ff458429343d9a1ce0f6223ccfed1f0d11c6351846288af060459f4453a8de318a227d3431a3d112625a8f3c88330b6c137851a881322d420488ac88270b8c4164411807211a449144098e6a25dc48194ce880b204448189771012347ca678ec887f30afc32882e3098244f47c08f65127637dc06393270d22094c308804b07ea438a15ec415057a414c47b886b20210fde2fa8271006a214a1f8c2af2af10fa6260916c87bb3b9c3d18747093d0f160bc82af06ea2d7c04982db10222024056885f1e820724a7343b1897a0eae3c982e10709019e19582a90a6a14741ba8175205a20e40338834874b004472c43a3a04a3dfca2543858cb20e1494b43a1a9ba44b21cdc5b1096217f21cbc0350a050e4e021839c871b19641739117070b4b8c34943778982196417382a921590d7e02182e724d90d76081837d0112127a1abc17107f1056e299815a86a30c1407442dd80ea0b72073c19901cd03f613780fc860307a4180432d855a14a217cc6af00210ac63818350852b0d2c83b4283898245da125c4910b4d0916949859e847f411ca6390d30f822cea109cda30b6639720f5c3970755076621f8230838b4eb410993df163105f65708ca715bd054e5d28e67173103de204819281af186c55b40cf97aa07145f487b317a10326a6393ac80e32c0c583838f07422c02030c40b07462eaa008c0c9090a1aac00880cf010a12ac898853f0cba4e9c0309183059e06f43c194d700e20e14038834107ee35541ef407187ba0f6c1af8d5480c303240388011019e1ac419682890cba))) (q (q (ReplayFast.packedGroup 6 0xd72036c75700d9048e2238036819b3a2c80c8ddc8183151c33f405398a2033402981250182048c259865902ee064473785330cb21e54154885f08fa21da0c8cfc51b9636e4166912f22f20aa400791d11b8e16ac461844713e64ad46df41778182048c7e284b30315048e7e2840d25920b240d8800f013a120c75a86591f120b6c09182ad285a217c7bd88b511da19c42aa92a6824719647c482db23a212cc0bb8533055a048a0bbcdc7055a14b4091c99f215903060608123032212cc0bb92d1225e05a40ed835f102e3da40f081d71cdd07862768db883b733f46888cf10a660aa42b841779a46372c0eb8e88824703040c884b3040a048c67e40c18322103416481b1017a3ad4060820519fa05dc6784191833244bc0ed81911a460e4c744419183c2081468890bb031e169467888b523a64acc0c841e18ca206644a188c303220784a95921900263c6c04b809915920a7c18b85cd212e2a941738d2683b7066489792c90592004c04e9395090e05941b98eb503224acc4578f69188d06461028d1e824b033402981250322380426b80b90966153c0ed8b29044a085c299821b1d3a3a24494865906ea07241da89610902428210bcdb9042e372a112c2cd095645e404e803d0381085e2598d9683b716e426b80b9096602f464a8dc30436085c0ed86590449076e6b4811f03b61b0c74d42258b7212cc49481c9212a210c7a68d6c842f3a746ba89290cb2047c0e48217212a210a10dc4b30ca231dc0e489291d2906460c88e0083af14cc259865906be205c419887900164b1a0c8c053019a049425981911a36010c0eb83e92286205c00586f283af0e746dc4191824a06442dc84b30592075c8c181b71a46372c02183e90a66072c0b8881701a2086421388c9081653520ebc1250322346c9bc81d71aea1b0c6b941d7808612cc0eb41dba3fe201c5f841d79aa6370a0c8c5b9254e22b47a188af1ed21a248de82ad285a0d7c64b90970d9a349a092c1250322135c05c8e0103ae3ad4166917908de003c9f284b30cb2076c736868d1ad1076e2dc8be112520b6c0e481db1e9a086c6b882a90a5a254485641db9fde43ea0ebc1a525463ad20c8c1d71a35049626b81db0172049411288af09660642112c1c31ed242eca4a8e6c843739b46ae892903923d32092c65109660b24a2281a5013a025c241800f1f120b6c10d8e05055a049210dc445237d076e0ed84b303ae34042828d1083b70b240d281db040b010c0fbc2ad066d076e2598d01237e0ab4457909703863da4693944f276210d4a6941d780860b9c259926d1e8622b40c8d1bf1c0103366288eb7019a045a0c5ce6f01ff40646e140cd80a6033407f8d1a824b2544461411789ae045a091d0191a21033626b80cd18b600447fd908525e231640208c4d088e12bc0918c5503e230648e19429180602f4620412389ae004462c82ad25e2313432b937b11da3cc435b8c56819b135c00680cd25e23ada066ce9f019a46f435b8e9a822f004475a40cd9d3e004497940539996033408b8c41032209ec408885f00a6316c09184ed17ed048e01a805318b612cc0068c4d024a0c4a029c0350582048c5fb80530d76317208bc0cd022e075c0ed818b2049076ea838d1083af045c00682ab1a1a204442f8e9525ee2f8208bc4d701da3adc75a82c5022e480a0b9c37920f903360668c50824b4dbc4948c19039205ec27e86592951048e00681d6819b033409195071a35045e40588af067a045a091c0cd09ae048c0088d25244e1b0c76641238a2a3ad4686880b115e0cf475b81178d763ae2066c0cd24ca52e2066c1251d6e3ad42ac82f3022e477440588af101e3fbc408885f10a2061c2dc80a1005a0e1c0ed8fbb019a072410c8217024604747fe82c5285a0bb41f2825111260fb43f74117801a135c0fb80110596045c70581ad02e637340bd82ab154507de0fb8e0b1c120b14901880b115e0cf435d8e0c83ef003497981f7210a4bc48d586b700823a641268e9a83ef00340b981171d3e37340d69293240614cc0bd89432562146a0f3cdf1055e44420edc5b91f760724289821683af4bc46264117801a35dc7058173001a3a7c6e681171251062e4048f431fba346a0b9d36f03ba3fec74f41278e9a127a092c4d701db004475b407f80a2107c23c807880ab134c0288087095645ec8c68fff2266076c17d902b209e097c298404b9ed24a5c6714023804638ea013d0151995008e0119015004e015c02a832900962f840f384cf05b603b4668925127aa32fc138832d19460e0475a80112055012e80a8cc908a2080c64584b505be0494668921108d2334c32c929721e60e148a083370436216c7bd860504a60fd4025826904da3cd443292df10e60cfc03f83110996223c4738c99199e18441cd839f0841049664582df04e20cb48e68eb5015b00446694055804e008c80a805517c2079c267892905b603b492883b505a20aac5738cb929950156013812702e601541d08d2480ab009c011812702e60e2c25a8055015a1afc15281251efa3b5426f83a30b6239e49e08ec8815b049465c8ecc80ab009c0119015024e05cc36a8eb506aa0b5436b80ad00a905ce00892111d6a195c2248f391a41049e0138203054a089468c92111f0a0b7c755826904da196488b84c103ae0e3491890eb00fe3da409386bf07ea) (ReplayFast.packedGroup 6 0x3804006824d007210448c7917b1f4e36fca7781c902e240ec03c8933023207ca126c00d003e331c908846919a64cc425992a70c0a50aa0c0ceaf013e135c00f8023137215d46598603082236ac71b8533088e12bc0c0409f89ae007c01189b9013e09b41548057099611a422f860526861254259824c84db007c645848d096a484415c84df04da334a04fc4d7003e008c4dc800d1c6e015c265921108d2117c7228605254e22d4481809e85530034266427989ae007c0118de4814706ac01780a283ef135c00f81e780463802051ceaf1d66135c00f80231372028c27041ab999606ac00f8039050215620d5cccb005e3abc0d581e7003e39bc278801f00ca380429b827883cf26e4759801f00ca075c45781e709bd075e3af81c303ad06ae00f803925923abc73781ab115e007c03284dd03cf12d413c41ab8ebe070ca6082c30ce900be0178ccb00a712a400f835909520d4c00f402f80a60abc665801f007212a404d829f010a159432792c5077e0bac1c1913302d201d470080d30d76484400f92c500720efc03a8141005e344467e8e8f06ea2c32017c01f007212a404d829f226605a496283bf1cde12d401794c303ee3722017c4b5005e22bc0f340d3801a39b468b82a91b7d014e157805301a606aa16ec2df207e52bc43240d39d6e034c00f84a906b10b2e0d3856e81a7007c06985590996104423492df0c0a38ec1a88e011a360b0625982e308262414481886b103e22d418880c7041a137a069c01f058204ec1a880d31a360b8c25991ff0c1650fca5f88b50c5625dc81f8e7481a7192c0698d00858338cc3068e408357014c24681ab19c612cc265801f08d24b7c30290f3196506ae26b86d480a7007c0298ccb00720efa029c01f00ea0abc29d80530996332c0428039258a12a4140809b2266127c14f81690c9e06ac6e68e0b1a4a0aa473c41ab803e01d43058e8f05ce194428591fe80a7007c03a848d258a06ac0068d1700a636fa157c027003d03be0779280855701d42ad42a9896a081214ec051256e134c0fa8f8920563d2c17d429b9ab2394c9668dae8527391c13d8edc851716cc76d426da12e1022126d42b254d007e628826d0ab2007c145824c84db007c137826d1a350a2e20c8be084ff151c24f427d8d46127a13dc27105424732126c24d18a109b625a838884d30b8410dc21b1b11094e13b91cc84a30a7c981424d9d6a007c26b801105ae3ada087d1e32646043a112c2b52629086e08f8e2082e705cc14542178a82068c307420586ea07de0e5870b102e470400394f505350606a3184da82eb12ac04284d304d607c4a228e7722b602ca0a5d17f0259052626b83a4812f00f40cf931b012e121c0ff4117896238fa089c2f1242902f602e84cf125204b408984ef0b89007e00f8e3a817306d49cc401f803e3142033c1cb2281014e1738651096a47fc90488af115a3da47a18c4b053a0524053401f8ab2007c029811680bf4794225405380a6017c00f92f11d5e02e40ba88ff00ce00c4102814b023e33b2033c4a925e2021491d81b301ce019c05e8175a37a348205ec0bd26f2372205ec14b26f202f473a414ba37a35ca05cc6b7003d019e1f7945d20f500de8e094f7102d007e02f8053003e019c01b827d247623fc05c8e01001a39b46b48e9d0552047c19582cd1e5102e647f91d71f8a113474e8ed11aea372c22380490d2d00de01b923b11fe02e4700800d1d3e39b46b4811f03020cac0d48dbf034e2a9a05cd23b260e3f146d8800f278a0df495881b311fe00c491d80b91cda35740ba8db88173195c95880b91b8602f61ba8292817335dc6b48d471ae2111c3ca8535215500de7608e971dca135c05c8fc51b8a012422386510062052c44d88af200e136428b85a9017a35bc01b80bb1ce242d40d884330a6a473c75d40bd9f8a37147cb80bd0906121c738879510be21dc29a895b1d7505d6742844700925282033c05f003e014c75781f7247623fc26788cd095201749ea812500ce04e473782a902ea144c5498a97059a53aa0bace0923320b34573406791fe00c48eb9307036611346e58d751d8e0dd40ba89a700cd08168de8e0683ef017c00f80531d5e07dc47f8be102720c5c7008513055a2a4a0fbcbe1062e49ca00fc05f00a607dc7578d1b040a085c75b8eb51c0235b416684b50436069c00f91d50f1e0dcc0e490812766205a10dd16f1b85085e8eb8eb4840b00f40dc83bf2a6a3a2476883931a4507de68d804303ee3ada0d4c1450fe220aa02fc00d1d2a017c97881a883cf4f0c75c41a99a36017c66584d700223ad415984b52221017e029821719963abc12885591d6e086c26784d708ea4cc4944801b049a129c10281e70f06380411285410352017c44341e789ae11d46a784cf094e079c112857b007d08960168eb104fe370a0f3c4b303cd081625384cf00ba021c29d851f093e197c3518fbb0b2608142a980e304e600fc24e421b801a00b426b821b08ea0892128ceb70d86093636f8eb48437134c949821b27964f8473682db16be36fa112d39d26624a241a283432225086e0da84330b8e473a10bceb71a36541c66542058a76147c2c985790efa15a20f0c3ff0249014e0298e3a80db4e1c231404d831201b402641db91da3e7a0ebc2c320e5064632c91f6824f1d2c0934177847600a2092c37f0e96)) (q (ReplayFast.packedGroup 6 0x52d2074c4c308ca407a06cc5d1296a0bfc14282348003000422940d380023a0205ec0011afd02e60008dc0816f000463140b5800234ba054c0011a61003680a800d191a4e6c80a8cd708d61b04367890d0d96405465b8ce119ba3394171865120ea23ec47e89050202227440f92350afe02a2056c07b003614c2012c0251d5d023e63388031ca10096700807f1996405404780251a42200c62b4025804a3902047c27b1c760096989830523ae023c012404b991a1a245f98cb72152012c40b40a3807243541909300811f130c9cd8e3b010717440d99273010a128491d91d70da2039c1918239046a529c7cc87e10412483a03fc0011d45014e0008eea809b0004726402b80023852012d01508e60092013c00119b1009680f81b30ba248ec3688b548047170c25084c50a764c742ce81e51fc6149405c93cd0e6d007e0138e00801b000466c90151c29000626b800100223adc00682e50099003602984d7003e009403a8023005600040088e01016a023c01c84ab234644cc2088055257a01fc2ec8e3b001a2c5c20a8e6c80a7135c00f802500ea008c259802b00020044041808f00721044a2f88ff258a04ec029800d051617f2047c01f004a01d4259802b19660b840068cc708d24cc430280d2805700ac05b4083809a0c140fb402b809a0b94015804d060a07dc05a84d7003e008c0008011010600e4255802500aa468c89985d9257a01fc58b841504f639d2015c04d060a07dc00684d7003e008c00080110106021401c945f004a04ec96280bd05c200aa041c04d04f63342029c29b1c65013671d801f00ea00960128d1a805739b4a058dbe804b4d4c0518053011e013425a84d70002004400f8083015a00e406c84df116a25dc77a876b1bba00940158e8a81b3135c000801112c9028e07480a300a6023c02684b501b20f9c04140e98146014c047804d096a135c0008011003e020c056803928be036426f88b710923bf474581d3286223fc6c440d989ae0004008870681474d4c026808f00a6020c29d8001094e12d405184cb015a021424f864f01b2137c4578f6905be510a06cc001003e00e4a2f84d7002216a40908e8b164a3772051c00d09ae0954000408382920002029c0d90146023c02684b5006a014c0418e3c81b3028c047804d221212d4000801f28c232dc26f8039115e3da4728876b09da03646d74053872e44b415b8811101225dc7a1805281470644047804d0406028426b80010022007c2ac80e901da03bc01c945f092e0bf41c580a308821bbc2ef8bc681df32cc1008cce81db007c02b84690002023c25a80a109ae0044265838b2496117c302826101a6021401c802904a2043a069c32901a503a671d827b1d65023e05b8191011e007a026c04d016f135c0768000809b064402640a38d7e0002026c04d1c02007c00084d7004648fc0088cd3003e000426b8023247e12d405180b719ca1e4ca5d88b50cb20b9c97440b78002007c26b86c70045028e00f800109ae008c91f8cdc809b000426b8011003e013402b84cb014611a422f80b7195e388400f8001247e181425a90f304f1034e26b800100224c0c66940a38146135c0008011003e382c6568e07247e09ec6f0404d809a3802056c4d7015a000205bc01f0002135c36180228147135c00f8023011f191c000404d803e000426b8023247e1232015c2df2649000675a801f0ab201349088eb700020b94015801f0256346a029c2e3018e0834188404d800246bc759402b809a156400f800100564844174402b800200d404788110b4a00ac759404d86060002017c4a9016d0006017804d19960004051805309ae007c0118e01001a034c94082b9115e3da407780e9092a120c68b8fff0cae4002077c00d01a60f34940405380a6028c017804d09ae007c0118ccb0002045c1098e3f003e341471e84110a5a38dc22383eb003e104471b84470a5a43a2074c00d003e12540698e9f1a2e16cc07740d3803e347c2088e9880a7332c02680528147028c050804d0002003406985b303a64a044568f4324b2007c1c59211099a38da069c01f09ae01340f340b78a820b2a051c02f009a332c00080a3096a028426b801f004638fc70282b9001a3a6490884691d92544c17182c1289e18143a892df0906123c05b8ebb091610248df40b7837a4ebc22740a3805e013474284d7003e008c71f8e0501d20b72026c0011996013400f803905020aaa026cccb000200bc00f807500720a0405180b70406074c0068657055a034c74b804d1cda0b24278849281a70034101801f00ea00e41df92c509fe034a05bce01003e00e41408e95003e405422394891d5d028e00f8039050213da04fd4cd1d190006017809f1996135c00f83050046050475884b1000211dc2ec84df115a229c0518051165a1b54a2684d521f2115490f852d039211b434e92ff0b09028e26b801f060a008c00084770339000600f803909ae0c140118001258a02dc36a40019d62135c00f8305004638047598d1b250252ac4578001109a092204fc02f003e135c665809f0146008c109811709be22bc0e1802b1c81028e04f80a309ae176423b814129822cb2051c09f003e00e49648eb11d5e3acc73781d727ad027e71d801f202a01d4962814103f233fca608ac6805f06ac01780a309ae007c0118eaf1372027c02884d30302) (q (ReplayFast.packedGroup 6 0x116405b8e0f22ca379205bc037016e007c03f88ff22ca3b647d49032816f01fc00f84591c7500be252803d010a067c0618547020203049478dbb02ca198c1db80f1027e08ec0174037995e06a465b803719b601fc7d486b919c900de0d48cb719ae013c25d8caf0cd2025c03f801f0142040c6528f75103a0a9c16f803712ee4e7c6608ce5040e082a04bc07f0372048c00f80a1039e025c70f8e1b016e460c6d282991be9025e0d3807f003e02840eb809703b239f476d8ed902b637420ecc0a119fe007c03f81d71ee6205c4198f6903b23a141148dd683b3007c03f81d705f23bcc74483951bb5075e8c181b7251e4ddc63641cf8352048c0dc81a700fe007c0508e571bca391c02980b7230636bc0878e6e8373048c0d5c2f919c1048e0d48e011d62048c71d41a791fe007a06ec2f91d6903460e584bb0d72034406e8e5a814f0b7c151837511760f04053401f85f23ad400f807f0d7a1ad40c0ce3b03023aca0c5c6b500fd05ae35e8cb6803f314475a81a9034e06ac0d381a902d601fc00f8e951996380475784bb00721294ab19277031505ae0b581ab9d2a55ec71d416b80fe3a546b68e3b199612ec027928f02d63abc6a98dc3034a0af4737416ba1aa4a3c10180a102d506a635e807e8067195c159803282d74b140de816b03f233fc10186b926561bbc56041a798a201fc75a92110282119c90881a3a9822c7a085c13b0215067618684fb0a463c7c1a2834903b1060613b8180827700e4947813b045624f20cad45d07de127a0c0c2a726e905e637294b682572cc45f140f3894a04ac23380f282df204442f90b682d7170c04285950a761344254928f021606f435c8551024216749e684f50e6d058e94781b9021505860448541093d052625193ee828f065424f4145860a2b142e78637080504ee23390d082571294042893d25c24e342c586950c81048e16f81d3097e029c9c48816820b129447540f3898e03cc2754103820a040a090c5c30a7640c498e41038942131c04485410346030c7e7915722fa155c1bd93a30a12040c07a914f0b9e0ee2082c5c30942131c0448104822f17d41569384822b23cc4658bbc821f0dd41ab40c189a20302082c2eb0207150404485091fd103ce35c85da815b128410b4057a51e00f404293d30986119c02b80ac81df00e437e928e816f11bc0cf88ff230612ac94780b7098a040a05bc0c3033e00f405b80f3250a4e8c0774103a3060302080c4c504fd03be0cf80c302c2040ca0040e7a21a1902017c089005e0eb206dd1ad102e470206cc2e31599031e74c8e851ae2048c6e340bd83620b249db40b9a55a3a1202ad23f00a902de0cf81fe814b05e41f84053849e014a051c4b9280d023e1a18294801b00342df4083801a168a031c1890575017e1018246809b1a0c2d0404b8ace1e12017c10500c5006e0cb82348023152c0b1400d89460042000c00d199612a4101808f0002006c0d38541014a000404182030d120bf40178139034e130428e8d59186a010c173805e8037023c000801b0096478c14f804d0146460c05b950100ce376a05bc0671839028e02684591006028a026d1e3053e11640338dae8097000402581bd2476013460388031ab1013602680b9183a008e0e58023018d013661a8daf017605ac06d951d0a020cd4729404b8d9e01346038d6100963562026c04d016e02e608f80ee816f0134051c2e30d1231140518c1c809b30d46d78e6f028a20941f44001820202e447f81a7016e080c09c8001017a03bc02680d9077e004c073878e81b3069c06980d908ad040605b804303960fa440b8101106602dc01880bd01763fcc23d87ea811f006c101868900fe4f4c235928f258a1b3c486816919fe07e408782e3011d043e47f8d591ca6391c0e78dae81cf07240734101a3c60a7c8a040a5a3c609048aa917d0b8621b41de904c80bf039c052898b0392017c40b40e7834e4504073829f06e64c8c00991d48147105417e80a281df00c4021826f2201039e260865905ce526405340d989520cec38887172829028e1c3820303962afc4b48afc811f0bf455f401b8036346a015c4b90731006e015801b011e31ac4018e54811f09ec71d401b80560214344803900fe435400d829f1d66130471d82e304e253cc149404b85c609bc8548415056a0c2a015c02b0d9248fc10182cd23c604e423a8001153500ae68d802b00fe116491d8141010639bc025820308b204e404785f518a2144c54e408f9b0e376c8b78c6c810748ec22c8424809731ac6c281a91bb100ae2548039077e461404d829f1cde00ac0518eb31d6a193474a402b898202e432c816f0409009e8b28cd6804b170c436401b89864e3497084670036243408a400d801a3864012800d004e014c0158d33011e4c4c252928f27a611ac93b816924ae39446c08ed91dde3cfc6ea402b804a00343678052804f336c006c025001a009c681802b0d12012c6f282e315fd012e2358c2b10063792013c6cf0055008ea928816801b0094006802700fe1b0468d8023005f200c62840238d1206cc011804b24e60a7c921801301d2174461882d3010647541de802e8107051c141404ba62617440d9923b0106039c5aa81b3095210ec6a58235294e1f847cc4027804a012c013402381d214ec36586c101b2008a025c00d0d9e012a076c1b50f06) (ReplayFast.packedGroup 6 0x13247d3928f247e01447ff804f00aa05640a540ff8956021403384c9093e0be407586c905120e4407f86c51d1a042c2208df10dde16ec5c6410b80ce3f14122854c81ff019c25580850992127c17c80eb0d9203fc7e285cb0a9903fe255808500ce132424f86c51d1a16341c882890bb6163c05780b32622003c17d92431e6e0d041b1872b02f903ae03384c90956467c95192bd034a003c2a680af0b1e165c91e86c90d8203ac23940ef80ce380c6a88e071bfa382c61383010bd64fa2075c067099201b2073d37f26a21cda005c00b28e102d6043869a81530a9412940a78b5e452c0e683148147195c96b905281432b7c1848af68003000405a40738032003c07840678002346a021c0431ca200040ef4057854a43c4051404f951201449478039043a0f2c03c404398ce013c02180570d1201fc969846b07960b6c8148ccd16a644b2027c04f00af09ec75e404f8002013c05486c11a79013e03f8c670d8211ac03980390742339a021c0011a650026232948e8007002424f40018086000c07380a10002029a021c0031d5d008e0258567285d00261fe80cd0b39000e053804f0006002475a81230006013c0b884c10292002402b80231cae30d402183e91aa6205c6ac883323064ea47374023809e008c001405780fe052486a829f0006019c027c057009e36bc03f8149094a4c6c02780570006080c0778c350a3a03aa077c057009e052403f90d502160a7c8b98e4681d7000c027868904060284032813905fa0b9c54a404f8246015c6e18eb51c7601fc0a485e11cde000c03f814908b2013c3688d6d05861d7c1958eb91116513a02bc8030cb2015c628830500fe052425290d5251e0b4c47581a5021614646e840578cb21a2403f8149094a314402b931b0216146474a40578006080c0a4807f0a9e03bc28c80571ba103663748545019a03ac2ce40cd8a8a1d1424f40c18dd6199c1d440779b0e3c1c0608c6c809f06240c18d608007013c001813f1d69013e0278eb28007029c0a4807f1c02036403b8003019a558c06dc03918a1033670080d9019a01dc00184c1009e052403f854f188a3a1c86a813b0d960a7c73e802723dd000e17183050ca2130400180a12152205c43c82fd12ad01de06c814900fe380402785330a5a540425280db24ee01dc63440db9bb230746eb846b261503660a4807f1c02033473780bd1c750336700875f019a130407f40cd870e052403f9313094a066403b8eb11ada14b40c7832b01b60dda027c16502d6380405380cd009e114400190911136070c0b7875f1cde0364628416f8c4e5304a5940cd829201fc02784bb094a4a3c93b81b1019a22842998dc2819b000c066416b82ca380474a814900fe04ec0b58c51014e540471d416b80fe052409d86690a9e02f473786d10f1631443348627028253043af82c304ea2f141908b9e82cb029c0b28eb500fe1b247b38e3a82cb3ad43138165029201fc7008e9502764a9401b8c51044a39ba0b2c07f0d9238ea06cc627029201fc05080bd05120bf406c864d1c6d058e2d6868a82b7111c6fe410390ea21e449c88fb020505260738cca827f1b0403f41238d9201fa087c65120e9040e34786290f85036e4d8842b1349002606d80090982040c06dc5330ca2130406d950d000e20eca6c41038016450a080cdcd1b9221ec6df4077833248e403b40e78322029a044c08901cd03ce22d845c81a312842b440c19e0245d476f409f813e3a1205bd1f30fcd029e0018eb6814b29e4a394097a8ae034a048c1dd05de428c0cb843302e608c2031c3bb1cee06fa029c4d3287900be267805d25262f8449493e3061a419a013c6692092250477b401f8a5a009a001c2f91d6a007c03f802f2626332c00186b51d66529462886bd1c765034aa2402f9d6a00bc665807f0d7a38ec15f805302de140a029c01f00fe1af471d8e01014202447579417016d00be75a807f000600bc628818b00fe007c22c8180806f09bc1388c6a805f058c0794027a32a1d5c0ed400381ba3a54001807f2af6001635e8e3a8007007c03f8003262606ac03f8003003e4c4c013816a800701fc017803700a6001404b80a7009e12ec00f8eb51b86072c00191c11d5e205c0a488331ed20294737400580a600bc74a8e01000a072c6e14053806e020c75a8e011d2a00bc050801f00fe024401b854700a639bc1638e6f005e028400f807f01223abc01b854701864ca4408880f11123fbc03180b78d723ae2029d08903920acc02940a785f2387a01bc03701b9025e17c8ede8123022426381030942150432e849e806f028401b8cff005e3a54002c4bb1ee6205c0028dc2806f380400f807f0cd20284081802f006e55ec03f8ed9282e40ca029c3f3030e3aba01bc02f003e01fc33480a1020600dc7378185058e0244404880f1e86232c75881d320d63dcc76c4037803e01fc33480a1020600bc75780370d7a391a01bc187088e12ec01b852b056646540e840378cd2022c84481c90a2a0fca017c02f006e01fc00f809708b2014c70f8e0f1bca36948c184291be9014e04b801f11fe00bc01b8053003e01fc0eb80b71db2374473e81cb02e2029a05bc2f91bb63bcc0878e8880a701fc00f84591cae391c0298daf230614cc0b880d11cdd025e01b81aa805f00dc04b807f003e0284041802f19c100de00f807f006e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a040ba82d7043505d654f8a99083a1d5c70f41038272147472d95331cad00e6033815300720a7204ac0670d9612942e4923d02a6019493f809525f2192c0818ada812b019c03284a50b9248f497c809504de38ea04ac067094a172491e927f0d9653bc0a98ad902ea025498f417580ce134c0fa9553157608345694095810e2b6c17d834304c604dc2b08a91012a08545658ad30786090c567417180ce134c921800f1f124f54815928f18a23abc0a98dc31c0238ec0b8826f154102160a98eb90886380471d841d22cd01c60438067094a134c0a986c5005605d41c381c10d9211040ca924300e2003c042409d80ce129404e419b80ce0c6c19092d51e650276921952f0139040e13a828e810b0be4042833280a70064081805282eb019c251815302ea00ac1c381c10d0a0272069c0d300cd014e029806682cf53bc292410380ce040c2a3807f02ce1a640b5416780ce0064081807f05ea139c1fd941e8207019c0f884d30165006603f86d100ce066426981f101660bcc364801909ce040a00cc067010e07c42a3801902ce016402e84d302d6049c0608525049506669f28066832f305c03340c1810e1ba40604087810e019a0c9c46718a106462508cbd0ad5063e0a0867707c6127a0c5c7050e51062637586e30a210116183841b104204740224185a7aa1584799418383ba066a0c0d22905ee02c409f415d880205740fd41738dc250ba075c793097a1324043805d12522f8436781c905b603ac469810e82df19840b5c0870992127a07fc79301fd020e041943c824b04940f783ff0165035e3c184c90d8a021c25181530ba206d41ee86c10a0e4dfc06b4165899254c20aac4d3010e017449485930b1e118c08892ae82a7054c03341218942131429d800301b20304292812106921e920a9c07f048a01fc0f485cd09a64a4ca7793cb02a61e7c2038ff882a707a459393cb02a60bec368807e82a701fc35c824480d700b46868811101a25dc0108311206a01aa0a5c7050f0905266c58e2281a31324043804d01a104fe21881ad20fa04fc2ea8238827f10c426481ad20fa0cbca62823901ea01cc1468f8924de4d2a09dc4c9203d04561538657022a42e2085c34b00b20a42081ce770e92507a07fc60717cd03f63c98651097a153c29685ad0eae29d45f681031a8a2f92077c1f527e903ae2c385890a56145c23892ae81a7129426481f11cee51140f080b2816f1294475803d08b24112021c7a503ea010a052cb3509d22c8a000c4d3098a0002051c3750145005e0da84a10ba21b4caa183b3234a10dc29f954b002e02dc11a4017836a005c11c8f8d1f1649aa04bc065027102161a18290809f45fc055812d0522055412f8028806f101c0c9402b80ce12ac334808500561b843738661006e015407780d31d0a13242b3849f0e8e03ac34382cd012e0be43608e331d1a013c1448391027639e43c98ba101fa029453c872517c218945d38629174503f65c88ba90e462e9a075c02b01de03ac06940ef8cc212ac167876d0d0e01fc075c6c1278d0156269826a806f00ac37386e10dd2019c042857909925444069402b80fe1b2403380372a224e0c47f802b0072014417c9015053a03ca015c03700ce544426486c51d1a03ac0158f831fe249cc80f85d10366003c17c86c124fe47cc3428f3305220e442b680a506864dac5c7402b8d820be403380372a220e4414484c90d8a11040758e851c663a349c188ff0956021406780ef093e03cc007805d00b60164921810b0abe15741a083af026e16d4015805481e713240a58f3281df0e441448e331d1a1104077813909d2523c02a802b0dde2e2a077c4990cf22e3c9bf856881d7019ca8888ff099212ac04285950d3e4c1c2e1853b121a1b14360867924fe15a40018e8d08820e447a789250b362e3a01bc0371cdd00ae6fd802b1bf1033e8f987ab0087101c059403780ce01fc075865d09224a9495192bd034a003c7998037025a1b248bf403781d61244033807f257a003c05792a3034a3ccc9a493d5233e460c952865f0cba15d402186c12436143c23185930b361b24922902b0cee1b141a18fc70e5600dc11f8e5a806f00dc5688ae315ba2b5c56f871b15b1010e075849100ce01fc95e800f015e4a8c0d28f3326924f548cf9183254a0b3c32f865d093212ac0428f2100861b24148902b0cee0d0ca6486c50d8219e400a8c9b07ae466c06780ef01fa03cc20e80ff171d03ce6cf91631911033e73180cf1bdd010e03f8067257a003c79980eb254606949a486c900ce4af40078f330cbe19747908491015e4f548cf9183254a0b3c24c84ab010a0a448158343299219dc36286c10cf2005464d83d72336010c07780cf038a03ca07fc4e9171503ce76780f304de2b72079c02b18c1033e72d8e410b762e4c27480ce8087010c63a8e0322c605f46c940eb80fe019c25580850992127c07583a90a9203fc36480f31d0501b602e806c81e738cc74284fb0dd61b9403384c90d8a0be43608fb51d1a013c3d18289072217fc2d6813b027e13a407982670e462e4a09fc1530e4a0eba09dc3b11d21042e148805903f6540a07fc06709924a9495e800f025a0d2c36484c905f20a42075c4ab010a019c264849f05f203fc0758e8281ff1b04255808500ce132424f82f9009e03fa02acdf31886458c6af404f80ce) (ReplayFast.packedGroup 6 0x21c267928926622f84494830d04f9006603f802f0032370a017c06700b200cc264808f01d643740988d6d00ce3ad4017801917d600e45f082db0cae024201cc0671d6a016435e802f00e200645f5807518a200b499a8077101200e474f40779d6a01640388089097a194403b8e948113019c328802f00322fac0468be0806701640a980331d6101c60a98eb080671b3c01940398032111c25b943b1b8500ce033803300b200bc03a8c51005a022c00c80390ba204ec51c847301f22f842be82db017100e601986d11d6a00bc00c8fd31d5e3ae4033852d005e01d462885ad0eae0acc038403380ce0164264808f01d63ad40a986bd005e437403a8c51005a006405e809d027e1b3c162852f01261b4440780a5119600e404f8089023600ca05ec06700b24e7404e806700b203ac9ce8be105b63ad401782ad0992023c03a8c51005a006409f852f0173024c05c8808813f027c73840b98032370ca4b8e6e814b019c03a8c51005e00b476480b91d75023616d809080b31b440178eb50032016499e8eaf1d72019c017807518a200b499a8019101e232c7008bbd1b85016600c8dc300ce00bc03a8c51005a380475c816d011a202445380a51d62016408a40a580ce021c25084c900ea14ec07786cf121a170c073801508e6029411f400380ce021c26485c30a76000a04ec5d1035e48b2048c06700ea3144017802d0566437c99a407780ce02ec017853500ea31440248447005a1fda02cc4bd0f2616d4a2c401f9562007c54740399d8a3b2c76794cd1d7900be03f86c91d6a019c03f80ff0cd213243678039094a059404e80770442078c01784ea807301fc3688cd501fe024401c87570eb232fc0da8ccc8073016401c807f0d7a195c16d80bc8123016401c807f0d7a195c16d8091017b0ab43388cd311da22a4087409180ce03fc03f814d1252078c9ce805d00720c5c18e84c9011e1d443ac8cbf00ce006403a93f707b60cbc9a4803f0271016607f8153199d00e6033807f01fe1b3c36886bd02a601d46288f3317c2003c048805906423cdc01c409180ce01fc26480ff01d6023c21c90dc80b3019c03f8f3300b2010426480b317c203fc0a980eb0d7a1b443678019064e0a7c095845902ca02f404e835b047a04040338669003201d46289049018e2ccc2d680908203019c03a8c5100323a3408080a31d8504ae033807518a201fc07f86d117c204aa0a6c06700ea314403f80ff0da204ae35e81530d9e00e2089c12b0f6e2f3a075c0670992044a017c0670d7a054c264801900ea350c2398f33005e0444075816a8273021c37486e7019605da08ac6bd1d6d03fe07f8cca8223019c13285e927c605aa07fc07f00ce1af4367807518a2006432b82ad01fe044408b884b1ef60a5c16d8be10201044600c80ff0d9e372207fc06701fe48ec03b81c9099202740b486cf00ea314422c91bd022a20e46b980bb0222053208ac2ad10be488c088c3751ce903fe03380770392132404e81690d9e1b4422c801900ea314400281c105923cdc0078f3305b650b442d885d1e6a20dc46581171b9203fc6c68e2522963c3207fcec5219653346cd40fd868a453205fc0870f561d140ea40a580ce0c745f04019803201fa044c06700ea314476180891d2d00e66688ccf00723352048ce971d7a022675d80bf1d8101de03384c9015e02cc00783171e6d00e666380bf19a500ce033807518a23bfc2968ea116b63b5200fc2151555006636886bd00ce1b24264807518a2029403b820303ba4dbc01c80b305b600647848f0b1dc61944846401980ce1b24101803926de3f1400c807518a2024400f8eef1df633740198d82803f007c783889f1dbd007e0448447096e02fc77a801f19c5022676c8cd7006635ea03bc067010e029436780190992040c364808f00ee01744948be1063a0c5c044852308c64a2413286a309ca1b8c0b5804b02b205741ed81eb1cdd01de0338019014a1b3c364807518a201dc77f8f051e123c2c77b8ee30a5a2d6a03bc0670d9e13240478623003202942ed80771c363bf477c8edb166e2cba03bc019014a176c36780770f5203f470e8f03166e4efa07ec0670d9e13240478623003202942ed80770f521b2407e8e1f1e0e3b7c59b80fe81fb006436780a50bb601dc3d481111dc203f476c411180ce1324081808f00ee01d462886c900321b3c1a680a50bb61ea405f8ef50b5a1d5c599878b26a210bc11f408980ce1b9437486eb0c3e199c99884e5011103ae033805d17b2118a052c0670d9e132404784a102c204447fb807700321ea43648eb9014a3adc7588eb300ce01d462880bf00ce01d47008e950b6a03ac99840a59df6387c78387930b6a0292081c06700b207b405740959a86019a042c0670946152c0b7407780ce132417881ef016501c60168f76807300e43678f008073019c7578e0103ba00e47fd8eb68073019c7e286511996019c9b780191d623a549bd82b30122202484f8d6c800b054c70080390d7201c47578eb51b863ae408a8004807300e436781531c02019c01c8071028201d436884d3011e3abc252807727e62f840aa8eb9033616ec18b8b6080ef050423981a300ed00e603380711d5e53bc25284d302a603040658171038200e4628809502063cdc0078f8927aa0a4481583430109040e0a98039027231441e983c70206)) (q (ReplayFast.packedGroup 6 0x14b4a344089802e01240048dfc80b7129404d80cb2485009e252809b248602f404680490176005c0f780b700b6072c0fa812b080e03040cd86cb0b520d8c013808911fe46140de855d00ca05ac0b9872702263a340a484231685022601384a50136490c060819b06c6012436580171d6a38347018757164101de00b80490012056c75a8177011201dc25c8e031ef2520a013c4a50136490c060819b06c6012436580b700b604ac20381f5015607bc05e808d0176002400b8eb501a6176c00281b703d2009c58d40d3829a12940cd85a90d9602f42a788ff121a06f42b1814500ca07dc0f48b1315322c6c58e8b150df6047c08e8fbe819706f408540c1809202ec05b805b0256101c0fa84a50136490c08583d309d21b2c32280c9033902de0f79243094a02f40468017015e006406980c1011e02dc06540bb817a01440ae80db03a6073435a807da93a01f2024c049022e036c92181bd0175045e02488ff002e045a024c017016e02ec0028049022f05341378059022e144c7004117812e2a4205dc17702163cdc06d81210299012605e805101b602bc0e69243020e500a018c4a50baa066c3658590802f3ad400b8117094a3e5c0cf81530062036c04d9563021500c60188eaf1d62370c6b68e950a5a02ec22384b7009242d208bc4a5001206140c782db285a216c79a81171d650596a4e821d00f1005e2528f97017a05dc0fc81bd1b6217440b2813b002e003c06d80e70b2203dc0a686b503de04f411c840b04363ada090c26f00b22b2a086c10b013503a60288133011d009625080b50b86000409086670ef600940c48736802f03a40e78016820f0d14086810703e601e2110c16b03061a640aa421b85c209bc42b41cf839e0612058c10301620d3210bc6b900fd049e093837f1759084e05e8051015e03ac106d4e509d202020c5c18b28721cda105c53b0b86128405a827301a107be1a183410255057605e805102b90756028803b015e057403e954900f5063e0c9802e826f02f40a985d105f2063c0ea406580ca04da09ec065027900fe032803e80b3019402c407b80f6314203ec07d18a101e603c8c50810302046284135826a3142099c13318a1074e2358c50825f04bc628403b80763142028c05118a1067634081d2828b080c0a24181830201fa090c5c30241008e248802280c7018c0e3419582a60672092c97d0299010e02181ee8007128400140d9824a0652054c0a9029902de05b807e8003000406c40ad815a01fa0bbc2a102990096012807e803b0e3c00e406d818e01b2004c177001101ee028807a80fb014403e407980a201e2082c10500fd0046075801084134c4c03f40ef82a603bc6d2420780fe02f40a981f6840b0174063846284030d9c08d40cd80ba02f406641cf8d32073a0c7c18f02d9075605e82f901a201b404690da832f02f417c8541032e040c06890db00d9073e0c2816d00ba02f434e80cd839e118c272830d03a9010e066804283ff03ac11941bba18e4d34059400581a600120c7c30d00d9009625081bb0ef600920bbc46502ed060e05e800d03f9020e000808282272c8c5e68112819f02f406787450a9605aa043c53b04b9019e043818e809f060c03340198032019c043804e81e700640798066819f033c033406d803201b40334125824a019a021c04300cd035e06b806680130064004806683fb0064148806682d705ac03340178032005a0c0c18100cd04ee09d806683f74f7403340b5816a019a0fcc01920050156043805500cd034606880668243021c09040838032020c03340d9810e0362066c0870199008e043802283ef11fc033404b810e012a031c06300cd067600c819c832b021c0ca4147810e051a0fac01928e507ce043801904ad07c600c912a83df021c1ee41ed80324e1c03341eba452019a096c12d00cd07a600c86ee83cf021c0fe41e5803208ba0f1c01914f10056043801483c300649d241dfaaa6019a0eec0870b81076e5a8806683b30ce403340e1810e0382006c00d00cd0136043804c83af149c03341d5810e19020e9c0191cb507467fb80668213042403341cfa662019a0e6d3d500cd072e00c942483874afc03341c1a46e019a0dcc019248a019a0d5cfbb00cd06a68618066834f4e0c03341a3a15e019a0cfcfc500cd066e91e8066830b2f8403341778c2a019a0bac019265505c6043856682df0bdc033416d9252019a058c0b100cd059e452806682cb3fc4033415d9f12019a0aac0190da5016e02d8066829b006471d413f810e127a09cc0870a6104ae00c82fa815702ac0334127803210f2091c0190881046e00c8442822b006421f410f80320b42085c01905a5040600c82d881ff0064143405180a2019a014c087005102ce0598066815f02bc03340f79e66019a077c1f100cd03ae0ee806681cf078c03340c7899e019a05ec4c900cd017602e80668173006472d82d71b3d0296033816708fd027e1b89436813b3acc13a8b6f16e655345c140919d6609d45e08b7f0c522df2047c067010e13240c2408d80ce006408540899bf6389c0518e2e80ef384c70880a31be501d60438127172901c6033805b04b23cca035caf315962bdc3178eb2806f021c03380f7006e02ca02cc019051100e600c82d48067019c15f908303923ee405780b318a2010416d806a8033048c00c402f80ce) (ReplayFast.packedGroup 6 0x1ae02b807f017a1eb4035807b806e128c01c406b8002059c417806a80db4d1c1f080b280d72aac0a6841d1c01015e000850f0f5a015c1e983cf00d6176c0b38d6d105e49f45558ab9276a1edc55a406b8f5a0534700841d047e2aac58b8a4704222a6202bc0010f5a015c2ed805d80ba2c7458d87b1162d017602e8b3d0f7e2cd202ec7b30f722cca02bc0010066059c4178ab915561ecc55b4055802e01fc05e87ad0246029c1e4836b00aa015c02e4063859e002202ec0010f5a176c6f38b371c01015e00087ad00fe005c02a80bd014e0dac09183c902ea059c6628057000a20ba02bc7ad002e01fc05e809b02460f24053836b06d2015404280b70299015602a8015094a0136026803880ab000405e80a706d2048c1e481df03c205d42ed8c93006e0a3425280f51996096c6c08e1902fe49f2021c72b06e20dbc03c401780fe010c57d801715d21ee457884e915d5005e0218afb002e01fc05e87ad014e0dac5758af70f6a13a4578404380fe02f43d68043002a00da021c07f09ca2baa00ac0bd00861e8400a86a10b3202ca026c0bd09460be40214017800201fc05e87ad02a6053400b8afb115606ec01b816f03d6128c9038af9209210c41eb8ae906c20d943de80a0802f000403f81530f2201545788017009a3aec35a87931d81015603f8153017a015457b87b715d2089c0eb8abd15de160c75840558f5a41a45368cc325c901360a985ad1d6100fe075815f035203ac24780ae806700040a98062802f2bc457d87b50f721ec457b8ae9064a2be2009c6cb00fd000e15f90508003000c75a8003001201fc1568ccb0002053403d907e800300040a98097002e00ec00981c1000601fc28a8051017a02bc017c1c90053332c6e1814f1d61005e001807f0002005c03c8071017a053475a85d103a200a404b81531996370c758803300aa35b200bc00100a201fc05e80af01ce07340ae85d1026a04bc10e8017005e0644047402f8e1e51ec0ee4017800204bc028800300fe02f4057834f026a00bc0ae84a102a6073400b85d100521f9c0f58154805f0004028807f017a02bc2e88029015600bc7c5821d0ad900be03f802902ba01e41b7911e805301fc00081d30275000603f800100a202f40e6815d03a61ad40fe949d01020754a72402584be0eb4a7240018002173c2e18051017a0734057815d0942000c274808702aa1a640b0400182ba014405e81cd0942000c004818f000207dc00b803902ee2bc45778afb0aee3ac2000c4a1000605dc00480b500021a640f7949d004a199c0c581010bce01aa00ccaf115260854574400380fe1b04001803f199600640548eb280330be403f80030d82006401f8ccb029a3acc07d8ee0803301fc360802f032e017400c8003007e0be403680f3041600a200cc07f0112000e01f8ccb05f2129c001815300fe1b04026814d00323a6476280571d910066001805100fe02f40e6815d05f2527404684a7009a1b04a4986c502a602fc05781d1007e006407c80831cdd0066001805100fe02f40e6815d05f2527404686c50032129c02686c1292617440e8803f199603b40da85070a7a35b42888beb0e26035c5a68ece810b00ec03c4083829a3ae47598e951d6e1e4c20b860717ae087c5b34055825e00ec0d7807903e208e2001c4a7000601fc026c6c1031d000e02882f9094e01343c1807f017a1b140ae81cd03fa000ca4e909902c24e5c139820c809b013402a805f8d8a01fa02ac07f0246020c2a0805105f2129c05e815d00320214067816b0306073405681ef0cf619e4038821301923a341998126809b014403f86c500070be405e8002807f0be4253807f017a1b143609511034e01340288077031e000e05780f3007e000a026c07f2a22069c25380bd01b21b04362802b029a016413780a5024601342c8805f17122e2c20b8422809b01fca8881a7017a23fc01582f9094e01740c2816d00da07b40e680f303de0c3406680550666013433d8126814b01fca8886c10d8a0be493981b302761a14a5a819500da1642043cbcb01fa447c040403f817a52f404380a509ea0342014c0c700ba05b40c282f9094e0c3402681b90ade15a412f80e3007e00a2017c4a709d200ba00cc6c10032057205bc26f02f900660f7872a801b02f407b80af01b6490c00c8107001a056409640ab8fae4d42053c1df0235026e0ef8200812f036c6d8408d807604bc03c40898d8204ec09b859080f720444068977004209bc0204077817a014405781cd02ba036c0b2924280b700ec097807a80830c3c64f82db008203da024c0091995009e6e1895f1cdd005e35080be801301fc02486b5009202ec00b84a5017a0024007803d01ee07340f7949d004e010c08d805a80cb09bc5888ae30f661edc5708adf02e2052a02dc0bd011a01940a6826f15c62a4456981490f6e1ecc56f8f5915c1009e36580488013012405d814d0012009c252809b2486005c75a807700b6022408281a5078e0f4c002905f0d963bfc05c80a71b9d0226252810c80ef053447f86cb037a025c09181e9153209a457e405b809202ec0a682d71d8100269218049029a002400b815b00b6022403b8105034a00146d28e030a66381470584b70c2d01de024805b01561b2c03b40ab8112016c00b80490012056c05e80270166053475a80ef1bea380c7028e0b096e))) (q (q (ReplayFast.packedGroup 6 0x144082840b03f60f5c3628038801b01440e680b1003d001e05e806a800b0044365800d19960014759800b002200b4003800f23b6203401091391d29003e000802d1d2e4a545ab8ebf0d5a3b02003c019000a00b4005814d0022476c408885f000e3ad41528f5b0d5a3ada003c14d057e3acc002812505b606ac0e48275005a002c8ed880d0042001c2898068800f0afc016800b23b62034010881110be16942078415000e011c95d804510fe3e7c9a79222801b002c0a6841500290016005820300a20014007800d0011003e00886c5001d00660008eae801f05dc05e80510022002c101801b0002002c101800f037e20bc01c8aa2801f003c00080190a1e02f402880af0016080c0a1803915da2a4c57b814d041e4d7c20a8aa3122a245c0e3815710fa21bc573801d05622be41e88ae4803302f402880af02ba00440058203004600048cd850f0016080c205817700722b94576814d082a2a4c00c820f01aa1f6455190791ac1008ea72809e803f01440e681fd293a009403c4005800202f402880110016080c20580050b9206640df882f003e006ea7280178d7207f2005c00b0023003c75c400b802e022c700807f001600440bb801b00021b1405e8051015e07240ec81ad1d6a3abc6e18533004d006e02881d9017a02bc0e4802e80230004700807f017a002c02880af03b205742ea80170116102c11c812f068e0044aa48aa0802301fc700800b00a2076400b808b0baa102c11c812f017a02bc0e4814d02a60c24014400b8002380403f85d5002e102c015801b0016008c01882750d960042018c5d504720464016806f02ee442a011ce0100fe1754205800b0472046400b908700464182005c07f0d8a3ad40008e0102a601fc362840b0baa00ac00d80bd002e00c40e48169035a05341529087102216944048f410066002c6e28e710a6a05441c79005042e3b02005ce0100fe102c2ea802b0036370c700815300fe1b1420585d50056006c05e8017006207240b481ad029a0a94843880900664aec00582171d6d00ce0008ebb1d8e371c0518e848063054c0b68237046a02cc098812901be081c07281e715863ac200dc0eb003500ae0008e0100fe175400b840b006203ac02782370a7200aa018c0011c0201fc2ea86c5002e022c2058347210e20247a0802b046e072498480011c0201fc00b808b081617541a3802b046e07240a682bf011600be0a98028805701fc7008017210e2034010802d017a0464015821d204602ba015c07f017a04240118aa106da04f2011c001002e380403f814d128600b4362815304ea0c2404986b90d963ad44048ecd1d8a51c475e40179c0201fc6658017001e008c0188eb88047002417c8076802f003c700807f002e175475c40178002003c700807f02da039c0bb82090a1e06140cf84a5029a02f40a9840b0336073c0c984650222019c1378059002e033437286e923e6008c9db8b7716f606c410e80750dfe0cec5a08091013a02ac030402380c619ec085400d8d82003200bc523040900560158008801f05dc00740118c763722007c001002e1eb400a81530022003c1e3822d009a3ac475781631cdd003e0088015002e008c000807f017a077c0a681530f5a018c25281a30132045418f8037044e003c06d836b009a03dc137808920922e92011cccb00023abc00a8153004600440a68eb11ada14b42d6818d12361d6c737843103d643ac75b40238022005c00a80230cd2082401c40238f5a01fc05e8023078e087c0f180b301ba07d2011c7ad00fe02f40ef81e1004600bc11183690212076c1a6402f800201fc0a980bd01ea07fc14690651d6a128c33d813e8047077c116822703ca01cc057401180fe00cc2738001002a01fc3d68153017a008c02e81bb0066129400b84a302de1e9c0808011030202f40dd84a50d4200bc0594033804600540a9807f017a1eb401b81c5002a008c01986e10dca1eb40a9807f017a00dc01e8b2116461ecc588403d8002054c32280950e5603dc0ec83430a9a0882019c0010f5a1c9c1b783710e4600540a9807f017a00dc0a686c10c8a0194040402380fe005400b87ad0046000438280bd06b61a1463f84e70095008e00087ad00fe02f400a8153002e0d6c7db8063077a00fc019805102ba02bc0e4802309ca016c014402380021a140bc81470d32008a019c001002a1eb400b835b1f6e0ef401f807f00c61a1475a8179017a054c0368751029a00cc0a3864f0ce223dc409907f199500ce03f84e7047d005600080170f5a015401980631f6e000403f807b000a1eb4252801500ae00f402180870389010e03f80bd0f5a01440ae8043015e020c03e408986820d0c17c812a810f01fc27487ad14da05345908b230f6609bc5c5405780c61eb402b407b800201fc2528063017a1eb42ed803700af013402e4033802e00cc087404d80023eda019c00100aa005c0198057038601347008ccb267a053420e8868809b01fc3d6804d00f60be401c40838192163c273869902d501ee3d6807f008600ec03d807d0191010e01d80bd00d6010a03ec0bd00a207340ae84e900f901ee03f80bd0f5a1a140aa806b83a6075202bc03300ae00043d685db00fe02f411f805d0e0a291c8348f5907a60ef41a280f500e604b427c850c80af01fc05e87ad00f500ce03f80570f5a02f4035803300f5) (ReplayFast.packedGroup 3 0x485e401783b201fa00ac0050431003e0008ebe801b000475e400b815e02f403f400580fe002c0028415029900167378001002200140058105001a0534007805904de1b140a08adb2aa251348ee8811101a25dc01085150081003e3658010801b004436580bd00a2001401d815d00220054006801700f2003c09c4017817a01440e6815d0d72527200ac32f002a021403880fe802b02f4028815d01c2003e12f8016801b000400780bd00a20734002803b02ba0414008800b0406102c0628133001a1b1401c83d4801b00ec006400f800a00ec05e8331001e030c0d0810301d203c2007c005066200443ba86e1017a)) (q (ReplayFast.packedGroup 2 0x5341fb800c8037006c0048eb302ee053400c8dc3006a09c40bd90f68013002466540159ac60052005c1c90015006e16d801a80170074005401b8006006a00ec05100070044009801d0cd201240a6801d00063aca004c01d0cd2002200eceb5000f017c0084005800e01fa001c0050005006e0ae807e8003) (q (ReplayFast.packedGroup 1 0x140064011802600240c38e008017002c00480130022053400c8eb11c0216bc00a85428023014c00840138022007400b40118022004c00d400d8012) (ReplayFast.packedGroup 0 0x2c00980070012000c0008011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30551 : (runProg 6 (evenMask 217) (s30551,get4 s30551 0) p30551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h36 h38 h44 h72 h82 h85 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6541 u34 34) u44 44) u98 98) u108 108)
  have u89 := (R (R (R (R Z6542 u34 34) u44 44) u98 98) u108 108)
  have u59 := (R (R (R (R Z6543 u34 34) u44 44) u98 98) u108 108)
  have u123 := (R (R (R (R Z6544 u34 34) u44 44) u98 98) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30551 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z4372,Z776,Z776⟩,⟨(R u91 Z1591 91),Z6752,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R (R (R Z7446 u34 34) u44 44) u98 98) u108 108),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩⟩,⟨⟨(R Z192 u72 72),Z3595,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1034,Z4700,Z1034,Z1034⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6879,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u120 Z2792 120),(R (R Z7705 u44 44) u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3823,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1199,(R (R Z4826 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2117,(R (R Z7072 u34 34) u98 98),Z2117,Z2117⟩,⟨(R u57 Z2955 57),(R (R Z7827 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z683,(R (R Z4042 u8 8) u72 72),Z683,Z683⟩,⟨(R Z1496 u89 89),Z5325,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2398,(R (R Z7272 u44 44) u108 108),Z2398,Z2398⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3403,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z807,Z4464,Z807,Z807⟩,⟨Z1629,Z6776,Z1629,Z1629⟩,⟨(R Z2644 u123 123),(R (R Z7472 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z300,Z3661,Z300,Z300⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R Z4752 u8 8) u72 72),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z1933 101),Z6921,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2841 120),(R (R Z7740 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z579,Z3864,Z579,Z579⟩,⟨(R u120 Z1240 120),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7133 u34 34) u98 98),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z703,Z4132,Z703,Z703⟩,⟨Z1513,Z5407,Z1513,Z1513⟩,⟨Z2431,Z7296,Z2431,Z2431⟩,Z3257⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨(R u18 Z898 18),Z4542,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1656,(R (R Z6829 u34 34) u98 98),Z1656,Z1656⟩,⟨Z2687,(R (R Z7648 u34 34) u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u18 Z1112 18),(R (R Z4773 u8 8) u72 72),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1974 37),(R (R Z6985 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2897 120),(R (R Z7757 u34 34) u98 98),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z3978 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1379 91),Z4937,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z7167,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z720,Z4242,Z720,Z720⟩,⟨Z1537,Z5494,Z1537,Z1537⟩,⟨(R Z2461 u44 44),(R (R Z7354 u34 34) u98 98),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z977 91),Z4628,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,Z6855,Z1815,Z1815⟩,⟨(R u101 Z2734 101),Z7675,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z488,Z3784,Z488,Z488⟩,⟨(R u21 Z1152 21),(R (R Z4797 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7019 u44 44) u108 108),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z666,(R (R Z4003 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1422 91),Z5178,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2367,(R (R Z7241 u44 44) u108 108),Z2367,Z2367⟩,Z3180⟩,⟨⟨Z754,Z4308,Z754,Z754⟩,⟨Z1553,(R Z5780 u36 36),Z1553,Z1553⟩,⟨(R Z2487 u108 108),(R (R Z7424 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,Z4396,Z783,Z783⟩,⟨(R u91 Z1598 91),Z6758,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2604,(R (R Z7450 u34 34) u98 98),Z2604,Z2604⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3603,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1038 u82 82),Z4726,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1892 101),Z6883,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2806,(R (R Z7715 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z546 91),Z3833,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1212,(R (R Z4838 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2150,Z7110,Z2150,Z2150⟩,⟨(R u121 Z2975 121),(R (R Z7831 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z687,Z4060,Z687,Z687⟩,⟨Z1501,(R Z5353 u36 36),Z1501,Z1501⟩,⟨Z2407,(R (R Z7276 u44 44) u108 108),Z2407,Z2407⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z815,Z4484,Z815,Z815⟩,⟨Z1635,Z6785,Z1635,Z1635⟩,⟨Z2649,Z7479,Z2649,Z2649⟩⟩,⟨⟨(R Z326 u5 5),Z3668,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 (R u18 Z1100 18) 21),(R (R Z4756 u8 8) u72 72),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1940 101),Z6934,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2858,(R (R Z7744 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z592,Z3874,Z592,Z592⟩,⟨(R u18 Z1321 18),(R (R Z4876 u8 8) u72 72),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R Z2222 u123 123),(R (R Z7138 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z707,Z4148,Z707,Z707⟩,⟨Z1519,Z5417,Z1519,Z1519⟩,⟨Z2435,Z7306,Z2435,Z2435⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3475,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 (R Z906 u17 17) 18),Z4552,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6835,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u120 Z2692 120),Z7655,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3743,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1135,(R (R Z4783 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u101 Z1988 101),(R (R Z6993 u34 34) u98 98),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u120 Z2901 120),(R (R Z7761 u34 34) u98 98),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z634,(R (R Z3984 u8 8) u72 72),Z634,Z634⟩,⟨(R u91 Z1388 91),Z5076,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),(R (R Z7181 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z724,Z4260,Z724,Z724⟩,⟨Z1541,Z5596,Z1541,Z1541⟩,⟨Z2469,(R (R Z7358 u34 34) u98 98),Z2469,Z2469⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3550,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z989,Z4652,Z989,Z989⟩,⟨Z1854,(R (R Z6864 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2753,Z7680,Z2753,Z2753⟩⟩,⟨⟨Z498,Z3792,Z498,Z498⟩,⟨Z1167,(R (R Z4802 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u120 Z2054 120),Z7027,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u121 Z2940 121),Z7787,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z671,(R (R (R Z4010 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨(R u91 Z1426 91),Z5191,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2376,(R (R Z7248 u34 34) u98 98),Z2376,Z2376⟩,Z3188⟩,⟨⟨Z759,Z4322,Z759,Z759⟩,⟨(R u27 Z1560 27),Z5850,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z7429,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z790,Z4416,Z790,Z790⟩,⟨Z1615,Z6762,Z1615,Z1615⟩,⟨(R Z2618 u59 59),Z7455,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3615,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1051 21),(R (R Z4735 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1896 101),Z6897,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2829 u56 56),Z7728,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3841,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7118 u34 34) u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),Z7839,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z691,Z4080,Z691,Z691⟩,⟨Z1505,Z5372,Z1505,Z1505⟩,⟨Z2414,Z7281,Z2414,Z2414⟩,Z3211⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3441,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z824 u72 72),Z4512,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1644,Z6820,Z1644,Z1644⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7633 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R Z349 u72 72),Z3691,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 Z1104 21),(R (R Z4761 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1960 37),Z6940,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u120 Z2889 120),(R (R (R (R Z7749 u34 34) u44 44) u98 98) u108 108),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z603,Z3881,Z603,Z603⟩,⟨Z1352,(R (R Z4886 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u37 Z2284 37),Z7146,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3111 57)⟩,⟨⟨Z711,Z4183,Z711,Z711⟩,⟨Z1526,Z5441,Z1526,Z1526⟩,⟨Z2443,Z7337,Z2443,Z2443⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z941 27),(R Z4584 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,(R (R (R (R Z6841 u34 34) u44 44) u98 98) u108 108),Z1765,Z1765⟩,⟨(R u37 Z2703 37),(R (R Z7667 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z471,Z3750,Z471,Z471⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4787 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1998 101),(R (R Z6997 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2905 120),(R (R Z7766 u34 34) u98 98),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z3991 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1397 27),Z5085,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R (R Z7192 u34 34) u98 98),Z2341,Z2341⟩,Z3158⟩,⟨⟨Z732,Z4272,Z732,Z732⟩,⟨Z1545,Z5735,Z1545,Z1545⟩,⟨Z2476,(R (R Z7363 u44 44) u108 108),Z2476,Z2476⟩,Z3297⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3566,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u18 Z1002 18),Z4668,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R Z1867 u98 98),(R (R Z6868 u44 44) u108 108),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7691 u34 34) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z506,Z3813,Z506,Z506⟩,⟨Z1182,(R (R Z4806 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u57 Z2080 57),(R (R Z7043 u34 34) u98 98),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2947 57),(R (R Z7819 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,(R (R Z4020 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1430 91),Z5315,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2380,(R (R Z7252 u34 34) u98 98),Z2380,Z2380⟩,Z3195⟩,⟨⟨Z765,Z4340,Z765,Z765⟩,⟨(R u27 Z1570 27),(R (R Z6721 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2542,(R (R Z7434 u34 34) u98 98),Z2542,Z2542⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z801 u8 8),Z4440,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1622,(R (R Z6769 u34 34) u98 98),Z1622,Z1622⟩,⟨Z2632,(R (R Z7468 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R Z295 u72 72),Z3642,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4740 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R (R Z6907 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2836 120),(R (R Z7736 u34 34) u98 98),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨Z565,Z3860,Z565,Z565⟩,⟨Z1232,(R (R Z4856 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2181,(R (R Z7129 u34 34) u98 98),Z2181,Z2181⟩,Z3052⟩,⟨⟨Z699,Z4116,Z699,Z699⟩,⟨Z1509,Z5400,Z1509,Z1509⟩,⟨Z2424,Z7287,Z2424,Z2424⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3447,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z829 u72 72),Z4526,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1649,Z6824,Z1649,Z1649⟩,⟨(R u120 Z2680 120),(R (R Z7644 u34 34) u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3707,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u18 Z1108 18),(R (R Z4767 u8 8) u72 72),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1970 37),Z6976,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2893 120),(R (R (R (R Z7753 u34 34) u44 44) u98 98) u108 108),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z613 u108 108),Z3887,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1357 u82 82) u89 89),(R (R Z4901 u8 8) u72 72),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u37 Z2296 37),(R (R Z7155 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z3123 57)⟩,⟨⟨Z715,Z4210,Z715,Z715⟩,⟨Z1533,(R Z5466 u36 36),Z1533,Z1533⟩,⟨Z2450,(R (R Z7343 u34 34) u98 98),Z2450,Z2450⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3519,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z967 91),Z4612,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1811,(R (R Z6845 u34 34) u98 98),Z1811,Z1811⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7671 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z480,Z3763,Z480,Z480⟩,⟨(R Z1147 u82 82),(R (R Z4792 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7009 u44 44) u108 108),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2910 120),(R (R Z7776 u44 44) u108 108),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z648,(R (R Z3996 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1401 27),Z5127,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),(R (R Z7231 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3173⟩,⟨⟨Z739,Z4288,Z739,Z739⟩,⟨Z1549,(R Z5755 u36 36),Z1549,Z1549⟩,⟨(R Z2483 u108 108),(R (R Z7379 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3302⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3577,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1014,Z4676,Z1014,Z1014⟩,⟨(R u37 Z1880 37),Z6873,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 Z2781 120),(R (R Z7695 u34 34) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z510,Z3818,Z510,Z510⟩,⟨(R Z1195 u85 85),(R (R Z4811 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2100 121),Z7056,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),(R (R Z7823 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z679,(R (R Z4028 u8 8) u72 72),Z679,Z679⟩,⟨Z1476,Z5320,Z1476,Z1476⟩,⟨Z2389,(R (R Z7256 u34 34) u98 98),Z2389,Z2389⟩,Z3199⟩,⟨⟨Z772,Z4352,Z772,Z772⟩,⟨(R u91 Z1584 91),Z6740,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2562 u34 34),Z7440,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z4376,Z777,Z777⟩,⟨(R u91 Z1592 91),(R (R Z6754 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z7447 u34 34) u98 98),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3596,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1035,Z4704,Z1035,Z1035⟩,⟨(R u101 Z1889 101),Z6880,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2793 120),(R (R Z7712 u44 44) u108 108),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3824,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1200 u85 85),(R (R Z4827 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2124,(R (R Z7075 u44 44) u108 108),Z2124,Z2124⟩,⟨(R u57 Z2956 57),(R (R Z7828 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z684,(R (R Z4044 u8 8) u72 72),Z684,Z684⟩,⟨(R (R Z1498 u85 85) u89 89),Z5326,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2401,(R (R Z7273 u44 44) u108 108),Z2401,Z2401⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3410,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z809,Z4468,Z809,Z809⟩,⟨Z1630,Z6777,Z1630,Z1630⟩,⟨(R Z2645 u123 123),(R (R Z7473 u44 44) u108 108),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3663,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1097 21),(R (R Z4753 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1934 101),(R (R Z6922 u34 34) u98 98),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2845,(R (R (R (R Z7741 u34 34) u44 44) u98 98) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z582,Z3866,Z582,Z582⟩,⟨(R u120 Z1242 120),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7134 u34 34) u98 98),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z704,Z4136,Z704,Z704⟩,⟨Z1515,Z5411,Z1515,Z1515⟩,⟨Z2432,(R (R Z7297 u34 34) u98 98),Z2432,Z2432⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3469,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z901 18),Z4544,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1657,Z6830,Z1657,Z1657⟩,⟨Z2688,(R (R Z7649 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z437 65),Z3721,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1113 18),(R (R Z4776 u8 8) u72 72),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1985 101),Z6986,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2898 120),(R (R Z7758 u34 34) u98 98),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z618,(R (R Z3979 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1380 91),(R Z4992 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),Z7173,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z721,Z4246,Z721,Z721⟩,⟨Z1538,Z5496,Z1538,Z1538⟩,⟨Z2463,(R (R (R (R Z7355 u34 34) u44 44) u98 98) u108 108),Z2463,Z2463⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨Z139,Z3539,Z139,Z139⟩,⟨(R u91 Z979 91),Z4632,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1817,(R (R Z6856 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u101 Z2738 101),Z7676,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z492,Z3786,Z492,Z492⟩,⟨Z1158,(R (R Z4798 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u120 Z2043 120),(R (R Z7020 u44 44) u108 108),(R u120 Z2043 120),(R u120 Z2043 120)⟩,⟨(R u121 Z2932 121),(R (R Z7781 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z668,(R (R Z4004 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1423 91),Z5180,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2368,Z7242,Z2368,Z2368⟩,Z3181⟩,⟨⟨Z755,Z4312,Z755,Z755⟩,⟨(R u27 Z1554 27),(R Z5786 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z7426,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3373,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z784,Z4400,Z784,Z784⟩,⟨Z1606,Z6759,Z1606,Z1606⟩,⟨Z2606,(R (R Z7451 u34 34) u98 98),Z2606,Z2606⟩⟩,⟨⟨Z247,Z3604,Z247,Z247⟩,⟨Z1040,Z4728,Z1040,Z1040⟩,⟨(R u101 Z1893 101),(R (R Z6891 u34 34) u98 98),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2819,(R (R Z7716 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z548 91),Z3835,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1222 u8 8),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2162,(R (R Z7111 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2976 121),(R (R Z7832 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z688,Z4067,Z688,Z688⟩,⟨Z1502,(R Z5363 u36 36),Z1502,Z1502⟩,⟨Z2409,(R (R Z7277 u44 44) u108 108),Z2409,Z2409⟩,Z3208⟩⟩,⟨⟨⟨Z35,Z3418,Z35,Z35⟩,⟨Z816,Z4488,Z816,Z816⟩,⟨Z1640,(R (R Z6786 u44 44) u108 108),Z1640,Z1640⟩,⟨Z2651,Z7482,Z2651,Z2651⟩⟩,⟨⟨Z343,Z3670,Z343,Z343⟩,⟨(R u21 (R u18 Z1101 18) 21),(R (R Z4757 u8 8) u72 72),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1941 101),Z6935,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2886 120),(R (R Z7746 u34 34) u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z593,Z3875,Z593,Z593⟩,⟨(R u18 Z1324 18),(R (R Z4882 u8 8) u72 72),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨Z2276,Z7140,Z2276,Z2276⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z708,Z4164,Z708,Z708⟩,⟨Z1520,Z5431,Z1520,Z1520⟩,⟨Z2437,(R (R Z7333 u34 34) u98 98),Z2437,Z2437⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 (R Z907 u17 17) 18),(R Z4568 u36 36),(R u18 (R Z907 u17 17) 18),(R u18 (R Z907 u17 17) 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6836,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2693,Z7656,Z2693,Z2693⟩⟩,⟨⟨(R Z455 u89 89),Z3746,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1136,(R (R Z4784 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1995 101),(R (R (R (R Z6994 u34 34) u44 44) u98 98) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2902 120),(R (R Z7763 u34 34) u98 98),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z637,(R (R Z3986 u8 8) u72 72),Z637,Z637⟩,⟨(R u91 Z1390 91),(R Z5078 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),Z7182,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z726,Z4263,Z726,Z726⟩,⟨Z1542,(R Z5611 u36 36),Z1542,Z1542⟩,⟨Z2470,(R (R Z7359 u34 34) u98 98),Z2470,Z2470⟩,Z3293⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3551,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u18 Z992 18),Z4656,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1863,(R (R Z6865 u44 44) u108 108),Z1863,Z1863⟩,⟨Z2771,Z7682,Z2771,Z2771⟩⟩,⟨⟨Z499,Z3799,Z499,Z499⟩,⟨Z1168,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1168,Z1168⟩,⟨(R Z2059 u72 72),Z7028,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2942 121),(R (R Z7797 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,(R (R (R Z4012 u8 8) u36 36) u72 72),Z672,Z672⟩,⟨(R u91 Z1427 91),Z5196,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2377,(R (R Z7249 u34 34) u98 98),Z2377,Z2377⟩,Z3192⟩,⟨⟨Z760,Z4324,Z760,Z760⟩,⟨(R u27 Z1564 27),Z5851,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z7430,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z793,Z4424,Z793,Z793⟩,⟨Z1618,Z6763,Z1618,Z1618⟩,⟨Z2623,Z7458,Z2623,Z2623⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3616,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1057 21),(R (R Z4736 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1897 101),Z6901,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2830 u56 56),(R (R Z7733 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4850 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2168 u98 98),Z7122,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2980 121),Z7842,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z694,Z4092,Z694,Z694⟩,⟨Z1506,(R Z5376 u36 36),Z1506,Z1506⟩,⟨Z2415,Z7282,Z2415,Z2415⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3443,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u72 72),(R Z4516 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1646,Z6821,Z1646,Z1646⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z7636 u44 44) u108 108),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z3692,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 Z1105 21),(R (R Z4762 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1961 37),(R (R Z6972 u34 34) u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2890 120),(R (R (R (R Z7750 u34 34) u44 44) u98 98) u108 108),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z605,Z3882,Z605,Z605⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z4887 u8 8) u72 72),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u37 Z2285 37),(R (R Z7152 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3112 57)⟩,⟨⟨Z712,Z4184,Z712,Z712⟩,⟨Z1528,Z5443,Z1528,Z1528⟩,⟨Z2444,Z7338,Z2444,Z2444⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),(R Z4588 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1786 u36 36),(R (R Z6842 u34 34) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2706 37),(R (R Z7668 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z472,Z3754,Z472,Z472⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4788 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1999 101),(R (R Z6999 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2907 120),(R (R Z7767 u34 34) u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3992 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1398 27),Z5094,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R (R Z7195 u44 44) u108 108),Z2342,Z2342⟩,Z3160⟩,⟨⟨Z733,(R Z4276 u36 36),Z733,Z733⟩,⟨Z1546,Z5736,Z1546,Z1546⟩,⟨Z2477,Z7366,Z2477,Z2477⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z175,Z3572,Z175,Z175⟩,⟨(R u18 Z1003 18),Z4670,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6869,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2778 u38 38),(R (R Z7692 u34 34) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z507,Z3814,Z507,Z507⟩,⟨Z1184,(R (R Z4807 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u57 Z2083 57),Z7047,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2948 57),(R (R Z7820 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z676,(R (R Z4022 u8 8) u72 72),Z676,Z676⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨Z2381,(R (R Z7253 u34 34) u98 98),Z2381,Z2381⟩,Z3196⟩,⟨⟨Z768,Z4343,Z768,Z768⟩,⟨(R u27 Z1571 27),(R (R Z6724 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u18 Z2548 18),Z7435,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z803 u8 8),Z4444,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1623,Z6771,Z1623,Z1623⟩,⟨Z2639,(R (R Z7469 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R Z296 u72 72),Z3644,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1902 101),Z6911,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2837 120),(R (R Z7737 u34 34) u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z567,Z3861,Z567,Z567⟩,⟨(R u120 Z1234 120),(R (R Z4857 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2185,(R (R (R (R Z7130 u34 34) u44 44) u98 98) u108 108),Z2185,Z2185⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z700,Z4120,Z700,Z700⟩,⟨Z1510,Z5401,Z1510,Z1510⟩,⟨Z2427,Z7289,Z2427,Z2427⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3449,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4528,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1652,Z6825,Z1652,Z1652⟩,⟨(R u120 Z2684 120),(R (R (R (R Z7645 u34 34) u44 44) u98 98) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3708,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1109,(R (R Z4768 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1971 37),Z6977,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2894 120),(R (R Z7754 u34 34) u98 98),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z614 u108 108),Z3891,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z4902 u8 8) u72 72),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u101 Z2304 101),(R (R Z7157 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3124 57)⟩,⟨⟨Z716,Z4212,Z716,Z716⟩,⟨Z1534,(R Z5467 u36 36),Z1534,Z1534⟩,⟨Z2451,Z7347,Z2451,Z2451⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z970 91),Z4616,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1812,(R (R Z6846 u34 34) u98 98),Z1812,Z1812⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7672 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z481,Z3775,Z481,Z481⟩,⟨Z1148,(R (R Z4793 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7016 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2911 120),(R (R Z7777 u44 44) u108 108),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z657,(R (R Z3998 u8 8) u72 72),Z657,Z657⟩,⟨(R u27 Z1403 27),(R Z5151 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),Z7232,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3174⟩,⟨⟨Z747,Z4292,Z747,Z747⟩,⟨Z1550,(R Z5772 u36 36),Z1550,Z1550⟩,⟨(R Z2484 u108 108),(R (R Z7380 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3303⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3579,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1021,Z4684,Z1021,Z1021⟩,⟨(R u37 Z1882 37),Z6874,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2783 120),(R (R Z7696 u34 34) u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z511,Z3820,Z511,Z511⟩,⟨(R Z1196 u85 85),(R (R Z4812 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2102 121),Z7057,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),(R (R Z7824 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z680,(R (R Z4032 u8 8) u72 72),Z680,Z680⟩,⟨Z1483,Z5321,Z1483,Z1483⟩,⟨Z2392,(R (R Z7258 u44 44) u108 108),Z2392,Z2392⟩,Z3200⟩,⟨⟨Z773,Z4360,Z773,Z773⟩,⟨(R u91 Z1585 91),(R (R Z6741 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u98 98),Z7442,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z778,Z4380,Z778,Z778⟩,⟨(R u91 Z1596 91),Z6756,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,(R (R Z7448 u34 34) u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3599,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1036 u82 82),Z4708,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1890 101),Z6881,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2794 120),(R (R Z7713 u44 44) u108 108),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3825,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,(R (R (R Z4828 u8 8) u36 36) u72 72),Z1201,Z1201⟩,⟨(R (R Z2138 u34 34) u44 44),(R (R Z7108 u34 34) u98 98),(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u121 Z2973 121),(R (R Z7829 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z685,(R (R Z4046 u8 8) u72 72),Z685,Z685⟩,⟨(R (R Z1499 u85 85) u89 89),Z5328,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2404,(R (R Z7274 u44 44) u108 108),Z2404,Z2404⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,Z4472,Z810,Z810⟩,⟨Z1631,Z6781,Z1631,Z1631⟩,⟨(R Z2646 u123 123),Z7475,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3665,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1098 21),(R (R Z4754 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1935 101),(R (R Z6925 u44 44) u108 108),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2847,(R (R Z7742 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R Z588 u44 44),Z3868,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u120 Z1245 120),(R (R Z4869 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7135 u34 34) u98 98),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R Z3100 u123 123)⟩,⟨⟨Z705,Z4139,Z705,Z705⟩,⟨Z1516,Z5415,Z1516,Z1516⟩,⟨Z2433,(R (R Z7300 u44 44) u108 108),Z2433,Z2433⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3470,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 (R Z904 u17 17) 18),Z4548,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1658,(R (R Z6832 u44 44) u108 108),Z1658,Z1658⟩,⟨(R u120 Z2690 120),(R (R Z7650 u34 34) u98 98),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1114 18),(R (R Z4777 u8 8) u72 72),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1986 101),Z6988,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2899 120),(R (R Z7759 u34 34) u98 98),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z621,(R (R Z3980 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1381 91),Z5058,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z7177,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z722,Z4252,Z722,Z722⟩,⟨Z1539,Z5497,Z1539,Z1539⟩,⟨Z2464,(R (R Z7356 u34 34) u98 98),Z2464,Z2464⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,⟨(R u91 Z980 91),Z4640,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1850,Z6858,Z1850,Z1850⟩,⟨(R u101 Z2740 101),Z7678,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z496,Z3787,Z496,Z496⟩,⟨(R u21 Z1163 21),(R (R Z4800 u8 8) u72 72),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u120 Z2049 120),(R (R Z7021 u44 44) u108 108),(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 Z2933 121),Z7785,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z669,(R (R Z4006 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1424 91),Z5184,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2371,Z7244,Z2371,Z2371⟩,Z3186⟩,⟨⟨Z757,Z4316,Z757,Z757⟩,⟨(R u27 Z1558 27),Z5842,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2499 57),(R (R Z7427 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3375,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z787,Z4404,Z787,Z787⟩,⟨Z1609,Z6760,Z1609,Z1609⟩,⟨Z2613,(R (R Z7452 u34 34) u98 98),Z2613,Z2613⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3613,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1041 u82 82),Z4732,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1894 101),(R (R Z6894 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2824,(R (R Z7717 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),Z3837,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1223 u56 56),(R (R Z4843 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7113,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),Z7833,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z689,Z4068,Z689,Z689⟩,⟨Z1503,Z5366,Z1503,Z1503⟩,⟨Z2411,Z7279,Z2411,Z2411⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3433,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z819,Z4504,Z819,Z819⟩,⟨Z1642,Z6789,Z1642,Z1642⟩,⟨Z2656,Z7485,Z2656,Z2656⟩⟩,⟨⟨(R Z347 u72 72),Z3689,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R Z1957 u98 98),(R (R Z6936 u34 34) u98 98),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u120 Z2887 120),(R (R Z7747 u34 34) u98 98),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z596,Z3876,Z596,Z596⟩,⟨(R Z1330 u25 25),(R (R Z4883 u8 8) u72 72),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u37 Z2278 37),Z7141,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105⟩,⟨⟨Z709,Z4168,Z709,Z709⟩,⟨Z1521,Z5432,Z1521,Z1521⟩,⟨Z2438,Z7334,Z2438,Z2438⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u18 (R Z908 u17 17) 18),(R Z4572 u36 36),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6839 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2697,(R (R Z7660 u44 44) u108 108),Z2697,Z2697⟩⟩,⟨⟨Z459,Z3747,Z459,Z459⟩,⟨Z1137,(R (R Z4785 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u101 Z1996 101),(R (R Z6995 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2903 120),(R (R Z7764 u34 34) u98 98),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3988 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5082,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2325,Z7184,Z2325,Z2325⟩,(R u121 Z3150 121)⟩,⟨⟨Z728,Z4264,Z728,Z728⟩,⟨Z1543,(R Z5714 u36 36),Z1543,Z1543⟩,⟨Z2471,(R (R Z7360 u34 34) u98 98),Z2471,Z2471⟩,Z3294⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3563,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u18 Z1000 18),Z4662,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z6866 u44 44) u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7688 u34 34) u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z501,Z3810,Z501,Z501⟩,⟨Z1173,(R (R Z4804 u8 8) u72 72),Z1173,Z1173⟩,⟨(R u57 Z2067 57),Z7031,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7799 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z673,(R (R Z4014 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1428 91),Z5261,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2378,(R (R (R (R Z7250 u34 34) u44 44) u98 98) u108 108),Z2378,Z2378⟩,Z3193⟩,⟨⟨Z761,Z4328,Z761,Z761⟩,⟨(R u27 Z1565 27),Z5852,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2532 121),Z7431,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,Z4428,Z796,Z796⟩,⟨Z1620,Z6767,Z1620,Z1620⟩,⟨Z2626,(R (R Z7461 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z290,Z3619,Z290,Z290⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z4737 u8 8) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z1898 101),Z6902,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2833 120),(R (R (R (R Z7734 u34 34) u44 44) u98 98) u108 108),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3858,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1228,(R (R Z4851 u8 8) u72 72),Z1228,Z1228⟩,⟨(R (R Z2169 u98 98) u108 108),Z7124,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),Z7844,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z695,Z4096,Z695,Z695⟩,⟨Z1507,(R Z5377 u36 36),Z1507,Z1507⟩,⟨Z2418,Z7283,Z2418,Z2418⟩,Z3231⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3445,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z827 u72 72),Z4520,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1647,(R (R Z6822 u44 44) u108 108),Z1647,Z1647⟩,⟨(R u120 Z2678 120),Z7640,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z352,Z3694,Z352,Z352⟩,⟨(R u18 Z1106 18),(R (R Z4765 u8 8) u72 72),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 Z1962 37),Z6973,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2891 120),(R (R (R (R Z7751 u34 34) u44 44) u98 98) u108 108),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z608,Z3883,Z608,Z608⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z4888 u8 8) u72 72),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u37 Z2291 37),(R (R Z7153 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z713,Z4188,Z713,Z713⟩,⟨Z1529,Z5452,Z1529,Z1529⟩,⟨Z2445,Z7339,Z2445,Z2445⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),Z4592,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1787 u36 36),(R (R Z6843 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2708 37),(R (R Z7669 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z475,Z3756,Z475,Z475⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z7000 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2908 120),(R (R Z7768 u34 34) u98 98),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z645,(R (R Z3994 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1399 27),Z5095,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,Z7196,Z2345,Z2345⟩,Z3166⟩,⟨⟨Z734,Z4280,Z734,Z734⟩,⟨Z1547,Z5737,Z1547,Z1547⟩,⟨Z2481,(R (R Z7377 u44 44) u108 108),Z2481,Z2481⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z183,Z3574,Z183,Z183⟩,⟨(R u18 Z1005 18),Z4671,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6870,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7693 u34 34) u98 98),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z508,Z3816,Z508,Z508⟩,⟨Z1193,(R (R Z4808 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u121 Z2093 121),Z7050,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R (R Z7821 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z677,(R (R Z4024 u8 8) u72 72),Z677,Z677⟩,⟨(R u21 Z1455 21),(R Z5317 u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2382,(R (R Z7254 u34 34) u98 98),Z2382,Z2382⟩,Z3197⟩,⟨⟨Z770,Z4344,Z770,Z770⟩,⟨(R u27 Z1572 27),Z6731,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u18 Z2554 18),(R (R Z7437 u44 44) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z804,Z4448,Z804,Z804⟩,⟨Z1626,(R (R Z6772 u44 44) u108 108),Z1626,Z1626⟩,⟨(R Z2641 u123 123),(R (R Z7470 u44 44) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R Z297 u72 72),Z3645,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R Z4745 u8 8) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1903 101),Z6917,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2839 120),(R (R Z7738 u34 34) u98 98),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z570,Z3862,Z570,Z570⟩,⟨(R u120 Z1236 120),(R (R Z4858 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7131 u34 34) u98 98),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R Z3074 u59 59)⟩,⟨⟨Z701,Z4122,Z701,Z701⟩,⟨Z1511,Z5402,Z1511,Z1511⟩,⟨Z2429,Z7290,Z2429,Z2429⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z894 18),Z4532,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1653,Z6826,Z1653,Z1653⟩,⟨(R u120 Z2685 120),(R (R Z7646 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3716,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1110,(R (R Z4769 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1972 37),Z6978,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2895 120),(R (R Z7755 u34 34) u98 98),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3974 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1363 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),Z7160,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z717,Z4220,Z717,Z717⟩,⟨Z1535,(R Z5468 u36 36),Z1535,Z1535⟩,⟨Z2455,Z7351,Z2455,Z2455⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4620,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1813,(R (R Z6847 u34 34) u98 98),Z1813,Z1813⟩,⟨(R u101 Z2729 101),Z7673,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z485,Z3776,Z485,Z485⟩,⟨(R u21 Z1150 21),(R (R Z4794 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7017 u44 44) u108 108),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2926 57),(R (R Z7778 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z660,(R (R Z4000 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1404 27),Z5175,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2359,(R (R Z7238 u34 34) u98 98),Z2359,Z2359⟩,Z3175⟩,⟨⟨Z752,Z4296,Z752,Z752⟩,⟨Z1551,(R Z5774 u36 36),Z1551,Z1551⟩,⟨Z2485,(R (R Z7381 u44 44) u108 108),Z2485,Z2485⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3589,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨(R u37 Z1883 37),Z6875,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2788,(R (R Z7698 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨Z512,Z3821,Z512,Z512⟩,⟨(R Z1197 u85 85),(R (R Z4815 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2106 121),(R (R Z7058 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R (R Z7825 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z681,(R (R Z4038 u8 8) u72 72),Z681,Z681⟩,⟨(R (R Z1494 u85 85) u89 89),Z5322,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2394,Z7261,Z2394,Z2394⟩,Z3201⟩,⟨⟨Z774,Z4364,Z774,Z774⟩,⟨(R u91 Z1586 91),Z6744,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z7444 u34 34) u98 98),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z780,Z4392,Z780,Z780⟩,⟨(R u91 Z1597 91),(R (R Z6757 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2600,(R (R Z7449 u34 34) u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3602,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1037 u82 82),Z4724,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1891 101),Z6882,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2804,(R (R Z7714 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z544 91),Z3830,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1206,(R (R Z4836 u8 8) u72 72),Z1206,Z1206⟩,⟨(R Z2140 u44 44),Z7109,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7830 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z686,(R (R Z4048 u8 8) u72 72),Z686,Z686⟩,⟨Z1500,Z5352,Z1500,Z1500⟩,⟨Z2406,(R (R Z7275 u44 44) u108 108),Z2406,Z2406⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z813,Z4480,Z813,Z813⟩,⟨Z1632,(R (R Z6783 u34 34) u98 98),Z1632,Z1632⟩,⟨Z2647,Z7477,Z2647,Z2647⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3666,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1099 21),(R (R Z4755 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1939 101),Z6926,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2850,(R (R Z7743 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨(R Z590 u44 44),Z3873,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1248 u72 72),(R (R Z4874 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7136 u34 34) u98 98),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z706,Z4143,Z706,Z706⟩,⟨Z1518,Z5416,Z1518,Z1518⟩,⟨Z2434,Z7301,Z2434,Z2434⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3472,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u18 (R Z905 u17 17) 18),Z4550,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6834,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u120 Z2691 120),(R (R Z7653 u44 44) u108 108),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3742,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1115,(R (R Z4778 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u101 Z1987 101),(R (R Z6992 u34 34) u98 98),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u120 Z2900 120),(R (R Z7760 u34 34) u98 98),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z628,(R (R Z3982 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1387 91),Z5073,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),(R (R Z7178 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z723,Z4256,Z723,Z723⟩,⟨Z1540,Z5535,Z1540,Z1540⟩,⟨Z2465,(R (R Z7357 u34 34) u98 98),Z2465,Z2465⟩,Z3291⟩⟩,⟨⟨⟨Z149,Z3546,Z149,Z149⟩,⟨(R u91 Z982 91),Z4648,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1851,(R (R Z6863 u44 44) u108 108),Z1851,Z1851⟩,⟨(R Z2748 u85 85),Z7679,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z497,Z3789,Z497,Z497⟩,⟨(R u21 Z1164 21),(R (R Z4801 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u120 Z2051 120),Z7024,(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R u121 Z2939 121),Z7786,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z670,(R (R Z4008 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1425 91),Z5186,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,Z7245,Z2374,Z2374⟩,Z3187⟩,⟨⟨Z758,Z4320,Z758,Z758⟩,⟨(R u27 Z1559 27),Z5846,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),Z7428,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3376,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z789,Z4412,Z789,Z789⟩,⟨Z1614,Z6761,Z1614,Z1614⟩,⟨(R Z2616 u59 59),(R (R Z7454 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3614,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1044 21),(R (R Z4733 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1895 101),Z6896,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2827 u56 56),Z7727,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3839,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4847 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7114,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),Z7836,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z690,Z4076,Z690,Z690⟩,⟨Z1504,Z5370,Z1504,Z1504⟩,⟨Z2412,Z7280,Z2412,Z2412⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,Z4508,Z822,Z822⟩,⟨Z1643,(R (R Z6819 u34 34) u98 98),Z1643,Z1643⟩,⟨Z2662,Z7486,Z2662,Z2662⟩⟩,⟨⟨(R Z348 u72 72),Z3690,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1103 21),(R (R Z4759 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1959 37),(R (R Z6939 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2888 120),(R (R (R (R Z7748 u34 34) u44 44) u98 98) u108 108),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z602,Z3880,Z602,Z602⟩,⟨Z1345,(R (R Z4884 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u37 Z2281 37),(R (R Z7145 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z710,Z4180,Z710,Z710⟩,⟨Z1524,Z5436,Z1524,Z1524⟩,⟨Z2439,(R (R Z7336 u44 44) u108 108),Z2439,Z2439⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,(R Z4580 u36 36),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6840 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,Z7663,Z2700,Z2700⟩⟩,⟨⟨Z462,Z3749,Z462,Z462⟩,⟨Z1141,(R (R Z4786 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1997 101),(R (R Z6996 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2904 120),(R (R Z7765 u34 34) u98 98),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z3990 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1395 27),Z5083,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7185,Z2329,Z2329⟩,Z3155⟩,⟨⟨Z729,Z4268,Z729,Z729⟩,⟨Z1544,(R Z5715 u36 36),Z1544,Z1544⟩,⟨Z2475,(R (R Z7361 u34 34) u98 98),Z2475,Z2475⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3564,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u18 Z1001 18),Z4664,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z6867 u44 44) u108 108),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R (R Z7690 u34 34) u44 44) u98 98) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z504,Z3811,Z504,Z504⟩,⟨Z1180,(R (R Z4805 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u57 Z2076 57),Z7032,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2946,(R (R Z7818 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z674,(R (R Z4016 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1429 91),Z5314,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2379,(R (R Z7251 u34 34) u98 98),Z2379,Z2379⟩,Z3194⟩,⟨⟨Z764,(R Z4332 u36 36),Z764,Z764⟩,⟨(R u27 Z1566 27),Z6719,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2541,Z7432,Z2541,Z2541⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z799 u8 8),(R Z4432 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1621,Z6768,Z1621,Z1621⟩,⟨Z2630,Z7467,Z2630,Z2630⟩⟩,⟨⟨(R Z294 u72 72),Z3620,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z4739 u8 8) u72 72),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z1899 101),Z6906,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2834 120),(R (R Z7735 u34 34) u98 98),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z560,Z3859,Z560,Z560⟩,⟨(R u120 Z1231 120),(R (R Z4852 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2170,(R (R Z7128 u34 34) u98 98),Z2170,Z2170⟩,⟨(R u121 Z2982 121),Z7849,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z698,Z4112,Z698,Z698⟩,⟨Z1508,(R Z5379 u36 36),Z1508,Z1508⟩,⟨Z2421,Z7284,Z2421,Z2421⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3446,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z828 u72 72),Z4524,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1648,Z6823,Z1648,Z1648⟩,⟨(R u120 Z2679 120),(R (R Z7643 u34 34) u98 98),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z406,Z3696,Z406,Z406⟩,⟨(R u18 Z1107 18),(R (R Z4766 u8 8) u72 72),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u37 Z1969 37),(R (R Z6975 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2892 120),(R (R (R (R Z7752 u34 34) u44 44) u98 98) u108 108),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z612,Z3886,Z612,Z612⟩,⟨(R Z1356 u89 89),(R (R Z4892 u8 8) u72 72),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u37 Z2294 37),(R (R Z7154 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z714,Z4204,Z714,Z714⟩,⟨Z1531,Z5462,Z1531,Z1531⟩,⟨Z2449,Z7341,Z2449,Z2449⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z964 91),Z4600,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1788 u36 36),(R (R Z6844 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7670 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,⟨(R Z1145 u85 85),(R (R Z4790 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2011,(R (R Z7002 u44 44) u108 108),Z2011,Z2011⟩,⟨(R u120 Z2909 120),(R (R Z7769 u44 44) u108 108),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z647,(R (R Z3995 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1400 27),(R Z5117 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R (R Z7228 u34 34) u98 98),Z2348,Z2348⟩,Z3172⟩,⟨⟨Z738,Z4284,Z738,Z738⟩,⟨Z1548,Z5746,Z1548,Z1548⟩,⟨(R Z2482 u108 108),(R (R Z7378 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z187,Z3575,Z187,Z187⟩,⟨Z1008,Z4672,Z1008,Z1008⟩,⟨(R u37 Z1879 37),Z6871,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2780 120),(R (R Z7694 u34 34) u98 98),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z509,Z3817,Z509,Z509⟩,⟨Z1194,(R (R Z4810 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u121 Z2096 121),Z7051,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),(R (R Z7822 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z678,(R (R Z4026 u8 8) u72 72),Z678,Z678⟩,⟨(R Z1470 u25 25),Z5318,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2388,(R (R Z7255 u34 34) u98 98),Z2388,Z2388⟩,Z3198⟩,⟨⟨Z771,Z4348,Z771,Z771⟩,⟨(R u91 Z1580 91),(R (R Z6738 u34 34) u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u18 Z2559 18),Z7438,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3390,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z806,Z4460,Z806,Z806⟩,⟨Z1628,Z6775,Z1628,Z1628⟩,⟨(R Z2642 u123 123),(R (R Z7471 u44 44) u108 108),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨Z298,Z3649,Z298,Z298⟩,⟨Z1095,(R (R Z4749 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1904 101),Z6920,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2840 120),(R (R Z7739 u34 34) u98 98),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z576,Z3863,Z576,Z576⟩,⟨Z1238,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1238,Z1238⟩,⟨Z2207,(R (R Z7132 u34 34) u98 98),Z2207,Z2207⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z702,Z4131,Z702,Z702⟩,⟨Z1512,Z5406,Z1512,Z1512⟩,⟨Z2430,Z7292,Z2430,Z2430⟩,Z3247⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3463,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u18 Z896 18),Z4536,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1654,Z6827,Z1654,Z1654⟩,⟨(R u120 Z2686 120),(R (R Z7647 u34 34) u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z429 u25 25),Z3718,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1111,(R (R Z4770 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1973 37),(R (R Z6982 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2896 120),(R (R Z7756 u34 34) u98 98),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z3976 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4908,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2310 101),Z7162,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z719,Z4224,Z719,Z719⟩,⟨Z1536,Z5488,Z1536,Z1536⟩,⟨(R Z2460 u44 44),(R (R Z7353 u34 34) u98 98),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z4624,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1814,(R (R Z6849 u44 44) u108 108),Z1814,Z1814⟩,⟨(R u101 Z2732 101),Z7674,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,⟨(R u21 Z1151 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7018 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7779 u44 44) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z665,(R (R Z4002 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1421 91),Z5177,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2365,Z7239,Z2365,Z2365⟩,Z3178⟩,⟨⟨Z753,Z4304,Z753,Z753⟩,⟨Z1552,(R Z5776 u36 36),Z1552,Z1552⟩,⟨(R Z2486 u108 108),Z7388,(R Z2486 u108 108),(R Z2486 u108 108)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z191,Z3591,Z191,Z191⟩,⟨Z1032,Z4692,Z1032,Z1032⟩,⟨(R u37 Z1885 37),Z6877,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2790 120),Z7701,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3822,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1198 u85 85),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2954 57),(R (R Z7826 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z682,(R (R Z4040 u8 8) u72 72),Z682,Z682⟩,⟨(R (R Z1495 u85 85) u89 89),Z5324,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2395,(R (R Z7265 u44 44) u108 108),Z2395,Z2395⟩,Z3202⟩,⟨⟨Z775,Z4368,Z775,Z775⟩,⟨(R u91 Z1590 91),Z6745,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z7445 u34 34) u98 98),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30551 ok30551)
