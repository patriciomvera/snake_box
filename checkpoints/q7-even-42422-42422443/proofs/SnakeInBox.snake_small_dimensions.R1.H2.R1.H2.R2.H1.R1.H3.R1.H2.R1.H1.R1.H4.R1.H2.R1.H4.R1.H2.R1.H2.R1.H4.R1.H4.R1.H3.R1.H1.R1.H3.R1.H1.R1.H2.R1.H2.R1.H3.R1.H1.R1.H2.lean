import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s27798 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (node (lf 10920940892388331929636) (lf 954868681635692608) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731143) (lf 1152998479011282956) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 120957285662756) (lf 2023651) (lf 2023651))) (node (node (lf 5436219407) (lf 1008892087766876188) (lf 5436219407) (lf 5436219407)) (node (lf 105564995961000) (lf 98415820800014) (lf 105564995961000) (lf 105564995961000)) (node (lf 53332555767837) (lf 792711605111881742) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492573) (lf 140746078945348) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 50031738740763) (lf 1135014320159031342) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 1062947930162167856) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134706081112293) (lf 990873288056537108) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157564759124410592) (lf 8781650099156684619868) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8191210140627843072142) (lf 1135024766928781398) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 78074720927756) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 8560027928508030550048) (lf 16846266603) (lf 16846266603)) (lf 3391803))) (node (node (node (lf 873787397950750854) (lf 3391869) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 163834346455074) (lf 9150611991234194735176) (lf 163834346455074) (lf 163834346455074)) (node (lf 101553901350691461298487368) (lf 122055186694156) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8389566517) (lf 96762392510512) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139004465171) (lf 878297595452440606) (lf 29139004465171) (lf 29139004465171)) (node (lf 16443154581) (lf 1112516661242298388) (lf 16443154581) (lf 16443154581)) (node (lf 9298154428528259072156) (lf 108861181181966) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16980549853) (lf 1153051255569743940) (lf 16980549853) (lf 16980549853))) (node (node (lf 51129237069837) (lf 1008913531397734458) (lf 51129237069837) (lf 51129237069837)) (node (lf 1482909) (lf 130853897093188) (lf 1482909) (lf 1482909)) (node (lf 9076870068535266394310) (lf 130851816718356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260685)) (node (node (lf 6510092321) (lf 1117018061242564708) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 8191020978444014092300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856897071) (lf 1044923081460056096) (lf 62129856897071) (lf 62129856897071)) (lf 3211591))) (node (node (node (lf 10134610055) (lf 878294296514854936) (lf 10134610055) (lf 10134610055)) (node (lf 7449485359) (lf 9150621013826612281444) (lf 7449485359) (lf 7449485359)) (node (lf 134155184283858) (lf 5903624714399380570126) (lf 134155184283858) (lf 134155184283858)) (node (lf 1040503) (lf 999895880608383024) (lf 1040503) (lf 1040503))) (node (node (lf 954862087250813074) (lf 86870747643934) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466519) (lf 1112497970349654048) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161129118) (lf 8707854072781503954958) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099733975230) (lf 8707908146763358076998) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805813397) (lf 1026927930309902400) (lf 10805813397) (lf 10805813397)) (node (lf 17114341567) (lf 140754065293392) (lf 17114341567) (lf 17114341567)) (node (lf 62129454227529) (lf 96767358402586) (lf 62129454227529) (lf 62129454227529)) (lf 3293467)) (node (node (lf 1008911880453079192) (lf 1135043458626453624) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1925325) (lf 8560009903114404757516) (lf 1925325) (lf 1925325)) (node (lf 70926084202605) (lf 127554087092256) (lf 70926084202605) (lf 70926084202605)) (lf 3359063))) (node (node (node (lf 1171471) (lf 1135014318682636312) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1112497969007476748) (lf 1450033) (lf 1450033)) (node (lf 6241869851) (lf 7305631307199385174030) (lf 6241869851) (lf 6241869851)) (node (lf 9445854497302812360888) (lf 8781650074967428808752) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7895918115861830975622) (lf 1035935127954047016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 1112519960850972708) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 6493992585651732906004) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590849) (lf 1071984262045827152) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 105014166282395) (lf 1135017070347386952) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575585) (lf 1112516666208354398) (lf 12953575585) (lf 12953575585)) (node (lf 136904835899593) (lf 990876586591518746) (lf 136904835899593) (lf 136904835899593)) (lf 3244331)) (node (node (lf 1026919682362613922) (lf 900812291967615016) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 6241755205) (lf 792710505600253964) (lf 6241755205) (lf 6241755205)) (node (lf 70926084153393) (lf 891802890871013412) (lf 70926084153393) (lf 70926084153393)) (lf 3408231)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 9371954901322555981888) (lf 11342766245) (lf 11342766245)) (node (lf 7449731087) (lf 8191246158425383026700) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 130852890460196) (lf 2056403) (lf 2056403))) (node (node (lf 5436219425) (lf 1035935127148740636) (lf 5436219425) (lf 5436219425)) (node (lf 1532083) (lf 1062947927880466446) (lf 1532083) (lf 1532083)) (node (lf 105181121531399715726983244) (lf 8560081961807954444302) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224768221) (lf 15838576708) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 102815008792731) (lf 954870335466537012) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953542837) (lf 135802974158916) (lf 12953542837) (lf 12953542837)) (node (lf 1099005867797004452) (lf 108861583835156) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 1157563659344150720) (lf 9445795942803289505896) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 2214846493) (lf 123154631360608) (lf 2214846493) (lf 2214846493)) (node (lf 97926090784102505085681668) (lf 8707502790911056789516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68726792478821) (lf 792721500716531744) (lf 68726792478821) (lf 68726792478821)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 11879620749) (lf 1026937270790029396) (lf 11879620749) (lf 11879620749)) (node (lf 14430150867) (lf 140746884644876) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 1044931877553078320) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801187861) (lf 878304192522305566) (lf 46732801187861) (lf 46732801187861)) (node (lf 466967) (lf 806241100657721370) (lf 466967) (lf 466967)) (node (lf 69825498701911) (lf 990869989521752078) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 1044943972181082182) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 51129237020685) (lf 107214866874426) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671697354908) (lf 16577511494) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 9076870067985174806694) (lf 8707908119275567382548) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211535)) (node (node (lf 123705863954589) (lf 1144039659006836836) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874311) (lf 693631312992616460) (lf 57729796874311) (lf 57729796874311)) (node (lf 110620845065368920025317422) (lf 891800692518862880) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3244363))) (node (node (node (lf 11275534470) (lf 878304192119652376) (lf 11275534470) (lf 11275534470)) (node (lf 131403519221927) (lf 1144050653250650224) (lf 131403519221927) (lf 131403519221927)) (node (lf 134155184283796) (lf 8117234003248553295886) (lf 134155184283796) (lf 134155184283796)) (node (lf 2089207) (lf 1153018270220681264) (lf 2089207) (lf 2089207))) (node (node (lf 2080579607) (lf 1134993976845107230) (lf 2080579607) (lf 2080579607)) (node (lf 1368215) (lf 999887084515123232) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 5903651739295679725588) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841401) (lf 15570108496) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14832378013) (lf 1116998270033264704) (lf 14832378013) (lf 14832378013)) (node (lf 12819226783) (lf 15570722920) (lf 12819226783) (lf 12819226783)) (node (lf 57731139051561) (lf 8707655920994969059354) (lf 57731139051561) (lf 57731139051561)) (lf 3490079)) (node (node (lf 11208532131) (lf 1144052856904466556) (lf 11208532131) (lf 11208532131)) (node (lf 1925327) (lf 738667309266403340) (lf 1925327) (lf 1925327)) (node (lf 62129856913489) (lf 8707908125872637149216) (lf 62129856913489) (lf 62129856913489)) (lf 3277149))) (node (node (node (lf 9961593105864873598982) (lf 756690508633669660) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362477615) (lf 12013633548) (lf 4362477615) (lf 4362477615)) (node (lf 14832853203) (lf 8707583856803861233678) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 108857020432452) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 1144021519011135528) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416622761) (lf 891811144321777712) (lf 12416622761) (lf 12416622761)) (node (lf 15504007331) (lf 8707601874500905631764) (lf 15504007331) (lf 15504007331)) (node (lf 70926621089889) (lf 1153052355081388112) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 105014166282383) (lf 1008922877850550356) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526433) (lf 1112519965414375528) (lf 12953526433) (lf 12953526433)) (node (lf 1117020816129425608) (lf 1071941381092147226) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375413)) (node (node (lf 6912598055) (lf 8486529186987256873000) (lf 6912598055) (lf 6912598055)) (node (lf 6241755149) (lf 8560081960708442816524) (lf 6241755149) (lf 6241755149)) (node (lf 111225898279995991999184944) (lf 1062939679261229092) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 9298276011418640646208) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040845519) (lf 9395896332) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 8781641061171104284708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1116999920441557020) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1112485874916261908) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890978005) (lf 891790796243107854) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599005) (lf 1062970465587003460) (lf 16980599005) (lf 16980599005))) (node (node (lf 8043618171440365453450) (lf 1035935128759353396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532061) (lf 2023492) (lf 1532061) (lf 1532061)) (node (lf 61029942616135) (lf 999880487445594132) (lf 61029942616135) (lf 61029942616135)) (lf 3318163)) (node (node (lf 4362346527) (lf 1117015865977405536) (lf 4362346527) (lf 4362346527)) (node (lf 56630687899719) (lf 5903624713299868942348) (lf 56630687899719) (lf 56630687899719)) (node (lf 13429734148749317144652) (lf 8560081971703559094304) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 15906250893) (lf 9150612004428334268512) (lf 15906250893) (lf 15906250893)) (node (lf 14430134419) (lf 9445723834631716569100) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 891809488611885104) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371454885892) (lf 900827138461597726) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123072213014) (lf 999897533902471194) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664121374) (lf 1152999578523009038) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358985951) (lf 120959567364166) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10805813403) (lf 1135014320964337722) (lf 10805813403) (lf 10805813403)) (node (lf 4362592287) (lf 1466448) (lf 4362592287) (lf 4362592287)) (node (lf 57731273498697) (lf 9445453626350655242266) (lf 57731273498697) (lf 57731273498697)) (lf 3227925)) (node (node (lf 106113677893785) (lf 1135033563021803622) (lf 106113677893785) (lf 106113677893785)) (node (lf 876621) (lf 8117261023746805940236) (lf 876621) (lf 876621)) (node (lf 140203773452463) (lf 10738073632) (lf 140203773452463) (lf 140203773452463)) (lf 3178833))) (node (node (node (lf 13423149208) (lf 1008913529116033048) (lf 13423149208) (lf 13423149208)) (node (lf 131403384938639) (lf 1112467182681440268) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 693632413309550606) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872528070710259515496) (lf 129754184122416) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10671562903) (lf 878297596123529256) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 90167939989540) (lf 1515577) (lf 1515577)) (node (lf 53332555735073) (lf 84672327663636) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808625) (lf 999920069864292432) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8117288054694580748428) (lf 1144019867797536832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 70922862469153) (lf 16577839214) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500509225) (lf 10335322138) (lf 66527500509225) (lf 66527500509225)) (lf 3309861)) (node (node (lf 55528894275619) (lf 756690506821730332) (lf 55528894275619) (lf 55528894275619)) (node (lf 1925339) (lf 8117306059743079727116) (lf 1925339) (lf 1925339)) (node (lf 62129856716849) (lf 7305703376888051138596) (lf 62129856716849) (lf 62129856716849)) (lf 3277151))) (node (node (node (lf 927837190347636870) (lf 878300893853155356) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62126769446953) (lf 999897532962947084) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569883) (lf 738668409583337486) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 1044943972181000260) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893333) (lf 900827139535339566) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 12013928496) (lf 12953526425) (lf 12953526425)) (node (lf 59930430971941) (lf 792714903646765076) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002361) (lf 140752253354076) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 105014032031887) (lf 116561319690324) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197695649) (lf 5460875833932270125068) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020815994978472) (lf 129752707727386) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3506485)) (node (node (lf 15503515811) (lf 9150620980841263448104) (lf 15503515811) (lf 15503515811)) (node (lf 15906480269) (lf 891789696731480076) (lf 15906480269) (lf 15906480269)) (node (lf 1007733) (lf 8707755005684329529380) (lf 1007733) (lf 1007733)) (lf 3162479)))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 954873079682203720) (lf 15637815465) (lf 15637815465)) (node (lf 6510223437) (lf 1062926485121794060) (lf 6510223437) (lf 6510223437)) (node (lf 8121131093) (lf 9445777891021384646692) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161191059) (lf 1144021518205829148) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 135799618797588) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9298167940976811344076) (lf 1044913185855406094) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17249050861) (lf 1062977062656868420) (lf 17249050861) (lf 17249050861))) (node (node (lf 18143888236557) (lf 1144021519816441908) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953493661) (lf 127555362160708) (lf 12953493661) (lf 12953493661)) (node (lf 131407277777063) (lf 1153002877057892372) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 4362346525) (lf 1035953271707844708) (lf 4362346525) (lf 4362346525)) (node (lf 127008023044231) (lf 7305577262904345001996) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484325) (lf 87966299488288) (lf 16980484325) (lf 16980484325)) (lf 3260741))) (node (node (node (lf 1171591) (lf 702645114081869848) (lf 1171591) (lf 1171591)) (node (lf 1941645) (lf 1144037459111051360) (lf 1941645) (lf 1941645)) (node (lf 51132995510293) (lf 8781695091172493295628) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 8560181059691454447664) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525703317) (lf 1008913529518686238) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515671) (lf 806241101060374560) (lf 1515671) (lf 1515671)) (node (lf 122610245099679) (lf 129751902421006) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358756543) (lf 130855172161606) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10537361549) (lf 963877535526600768) (lf 10537361549) (lf 10537361549)) (node (lf 8523341883) (lf 127555362160720) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243881) (lf 8117306067439661121562) (lf 62129454243881) (lf 62129454243881)) (lf 3424537)) (node (node (lf 864779649745649816) (lf 138547794247792) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12175328519692063703106) (lf 720652910756888588) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 1144045712696787118) (lf 1071944679627030560) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3342673))) (node (node (node (lf 1155085) (lf 107212585173016) (lf 1155085) (lf 1155085)) (node (lf 1071953480082833550) (lf 806241099718197260) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108007568553853078) (lf 8707556835206096961550) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259417144) (lf 8560280138883256778800) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 954870334661230632) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 999897534573559844) (lf 8120639541) (lf 8120639541)) (node (lf 141302345474209) (lf 720657308803399700) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023743041) (lf 1153042459476590672) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52228882915343) (lf 1026930679290298440) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806492703664705503264) (lf 1112516666074136668) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 128108608659625) (lf 1062934181703090202) (lf 128108608659625) (lf 128108608659625)) (lf 3424553)) (node (node (lf 10773348927598900822020) (lf 1008892085954936860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436448837) (lf 8781388846397831544844) (lf 5436448837) (lf 5436448837)) (node (lf 70926084186193) (lf 8191147092427720228900) (lf 70926084186193) (lf 70926084186193)) (lf 3391845))) (node (node (node (lf 3288457229) (lf 878307490923020316) (lf 3288457229) (lf 3288457229)) (node (lf 11879702697) (lf 1112485874513608718) (lf 11879702697) (lf 11879702697)) (node (lf 68725987057755) (lf 8707601871202370748430) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114816699) (lf 122052099571780) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416458905) (lf 1026927929101942830) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 999897535378866224) (lf 16711622809) (lf 16711622809)) (node (lf 64328208785445) (lf 8707655917696434176020) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304358772929) (lf 129757942218856) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7010483411371519295630) (lf 1144030866671910996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 565315) (lf 6493893502061884063756) (lf 565315) (lf 565315)) (node (lf 909419) (lf 6493992592248802672672) (lf 909419) (lf 909419)) (lf 3424567)) (node (node (lf 57727112241189) (lf 8265096210403906191418) (lf 57727112241189) (lf 57727112241189)) (node (lf 6376005711) (lf 999876089398984716) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 1044925280483409956) (lf 2056437) (lf 2056437)) (lf 3285391))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 10920940896786378440740) (lf 1008911877164236864) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5302181903) (lf 891789697402585100) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 122056797306916) (lf 2023635) (lf 2023635))) (node (node (lf 3288604685) (lf 1008913529384468508) (lf 3288604685) (lf 3288604685)) (node (lf 434227) (lf 78073312182286) (lf 434227) (lf 434227)) (node (lf 68725987057741) (lf 96766553096206) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619436) (lf 14764703812) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 50031738707987) (lf 1144021519413788718) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325083) (lf 1112518862144634928) (lf 12819325083) (lf 12819325083)) (node (lf 130307766132901) (lf 1044916484390289428) (lf 130307766132901) (lf 130307766132901)) (node (lf 1157564759124410560) (lf 8707908158857985982556) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8191210140077751713934) (lf 1026943869671735392) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1859779) (lf 8117206980551277395980) (lf 1859779) (lf 1859779)) (node (lf 16846282987) (lf 8707601881097975398432) (lf 16846282987) (lf 16846282987)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 163834346553390) (lf 1035937872975020104) (lf 163834346553390) (lf 163834346553390)) (node (lf 5839167571) (lf 127552744914956) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 11811717168) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 810734803673841694) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 1062947928283119636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9298167940976408625308) (lf 8560181040999756775438) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980484317) (lf 13288210502) (lf 16980484317) (lf 16980484317))) (node (node (lf 18143888187405) (lf 1026922978950807610) (lf 18143888187405) (lf 18143888187405)) (node (lf 2072757) (lf 135805658841156) (lf 2072757) (lf 2072757)) (node (lf 9076870068535266394278) (lf 8560280123490093989908) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293453)) (node (node (lf 87046201075363972919820312) (lf 1117018065000661092) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1646665) (lf 8781316788803793485836) (lf 1646665) (lf 1646665)) (node (lf 69826572574767) (lf 1062937480237973536) (lf 69826572574767) (lf 69826572574767)) (lf 3227975))) (node (node (node (lf 11208351879) (lf 878297595049787416) (lf 11208351879) (lf 11208351879)) (node (lf 3154436111) (lf 1117018059967430756) (lf 3154436111) (lf 3154436111)) (node (lf 120960574963860) (lf 6493920524759159963662) (lf 120960574963860) (lf 120960574963860)) (node (lf 974951) (lf 1044931877553176624) (lf 974951) (lf 974951))) (node (node (lf 954862087519248530) (lf 107212987826206) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564839) (lf 98417028759584) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 9445723835731228196878) (lf 1843297) (lf 1843297)) (node (lf 9445881518900173848766) (lf 8781695123058330501190) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 121506840682645) (lf 1035935129564659776) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325103) (lf 14765416540) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 8117360110635189665818) (lf 62129454227497) (lf 62129454227497)) (lf 3326235)) (node (node (lf 1008911880453062808) (lf 1144050654123114616) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1679499) (lf 8707583855704349605900) (lf 1679499) (lf 1679499)) (node (lf 62129856946257) (lf 129753110380576) (lf 62129856946257) (lf 62129856946257)) (lf 3490135))) (node (node (node (lf 2080497671) (lf 1144021517937393688) (lf 2080497671) (lf 2080497671)) (node (lf 35737416622121) (lf 98415686582284) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 720654011073822734) (lf 6376087579) (lf 6376087579)) (node (lf 1153058410315284664) (lf 8707908134668730171440) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 107213658914856) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 1153057305299779620) (lf 8120639529) (lf 8120639529)) (node (lf 7181475939) (lf 738671707312914452) (lf 7181475939) (lf 7181475939)) (node (lf 70926889525345) (lf 1153049056546455632) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 122606352326811) (lf 1144024269602144328) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115691323553) (lf 1112518865231642718) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835899561) (lf 999883785980477466) (lf 136904835899561) (lf 136904835899561)) (lf 3309867)) (node (node (lf 1368103) (lf 9150485872852442087464) (lf 1368103) (lf 1368103)) (node (lf 7315497029) (lf 96766418878476) (lf 7315497029) (lf 7315497029)) (node (lf 62129454063665) (lf 90165322743844) (lf 62129454063665) (lf 62129454063665)) (lf 3424615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879653543) (lf 1116998268758130752) (lf 11879653543) (lf 11879653543)) (node (lf 14966972615) (lf 8560181039900245147660) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 140748495257636) (lf 1859795) (lf 1859795))) (node (node (lf 1225005489071439884) (lf 85771236016156) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1466531) (lf 806234503185203220) (lf 1466531) (lf 1466531)) (node (lf 105180088500219139439820828) (lf 8707655914397899292686) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17249050875) (lf 15972810820) (lf 17249050875) (lf 17249050875))) (node (node (lf 6862900449933387776138) (lf 1008913530995081268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581243) (lf 12013142084) (lf 1581243) (lf 1581243)) (node (lf 1099008066820260004) (lf 8707754996888236507156) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162371)) (node (node (lf 35736342749213) (lf 123152819290179) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681079912863791333380) (lf 8781289767206029213708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930661) (lf 96767761055776) (lf 68727060930661) (lf 68727060930661)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 15906250917) (lf 1135023662652325972) (lf 15906250917) (lf 15906250917)) (node (lf 14698586323) (lf 8191345237617185357836) (lf 14698586323) (lf 14698586323)) (node (lf 16712114405) (lf 1062946276330995760) (lf 16712114405) (lf 16712114405))) (node (node (lf 83417800140907063963435012) (lf 864777999202385950) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516135) (lf 98416626008090) (lf 516135) (lf 516135)) (node (lf 69825364418591) (lf 999877188910710798) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711704186634747966) (lf 1062958370958999622) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10478164982626875818004) (lf 1116994971498381370) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564735) (lf 999907980940656710) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 9445804903823055896596) (lf 1908841) (lf 1908841)) (lf 3457297)) (node (node (lf 106113677910169) (lf 1144039662764933220) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 7305604284502109274124) (lf 57729796874309) (lf 57729796874309)) (node (lf 110621361578709332567638062) (lf 108862389141536) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3260747))) (node (node (node (lf 13423018118) (lf 864774700667502616) (lf 13423018118) (lf 13423018118)) (node (lf 105015240155279) (lf 1144052852273938544) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 8559955861018387841038) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 120958090969136) (lf 2023655) (lf 2023655))) (node (node (lf 5838675991) (lf 1135014319085289502) (lf 5838675991) (lf 5838675991)) (node (lf 2023591) (lf 806241101328810020) (lf 2023591) (lf 2023591)) (node (lf 70925010329681) (lf 6493947549655459119124) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023841393) (lf 15838576720) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10537312397) (lf 1116999922857476160) (lf 10537312397) (lf 10537312397)) (node (lf 17114325167) (lf 16577790056) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 8781442897289941483546) (lf 66528037642313) (lf 66528037642313)) (lf 3326241)) (node (node (lf 15235063971) (lf 9150395792063801491480) (lf 15235063971) (lf 15235063971)) (node (lf 1695883) (lf 7305649320498383061004) (lf 1695883) (lf 1695883)) (node (lf 62129856913457) (lf 8781713116566119088160) (lf 62129856913457) (lf 62129856913457)) (lf 3293533))) (node (node (node (lf 113811198828687) (lf 878294296783290396) (lf 113811198828687) (lf 113811198828687)) (node (lf 62126769446959) (lf 9396215820) (lf 62126769446959) (lf 62126769446959)) (node (lf 16846135515) (lf 9445453619753585475598) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 13288128580) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261038683667218452) (lf 878300895061114926) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416622745) (lf 1112497971423395888) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 8781388850795878055956) (lf 1876069) (lf 1876069)) (node (lf 70926621089857) (lf 122060555403356) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606352326799) (lf 1026937272601968724) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953460897) (lf 1153057310131617900) (lf 12953460897) (lf 12953460897)) (node (lf 1117020816129425576) (lf 1153006175592775706) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391797)) (node (node (lf 11745435815) (lf 1026913081534218280) (lf 11745435815) (lf 11745435815)) (node (lf 7315496973) (lf 8707655913298387664908) (lf 7315496973) (lf 7315496973)) (node (lf 111225344864161882050265136) (lf 1071946878650187812) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 9372062987713613070400) (lf 12416524453) (lf 12416524453)) (node (lf 14966972559) (lf 990868890010124300) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 8560289139485441769508) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 1134992877333479452) (lf 1812111379) (lf 1812111379)) (node (lf 64324987297813) (lf 98416223354900) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218709) (lf 78070694838286) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 1071977664975962180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8043618172539877081226) (lf 107214464221236) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2072763) (lf 120958292295748) (lf 2072763) (lf 2072763)) (node (lf 61029808365639) (lf 1044916484390387732) (lf 61029808365639) (lf 61029808365639)) (lf 3326211)) (node (node (lf 6509830175) (lf 1135030260728823904) (lf 6509830175) (lf 6509830175)) (node (lf 98531217821735768226848834) (lf 6051198665889813790732) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408012) (lf 8707655924293503942688) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3178821))) (node (node (node (lf 4764852231) (lf 86870747275294) (lf 4764852231) (lf 4764852231)) (node (lf 1351821) (lf 1035951067114553440) (lf 1351821) (lf 1351821)) (node (lf 8043744303020015894674) (lf 8560289126291302236172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 108863462883376) (lf 16980549845) (lf 16980549845))) (node (node (lf 86321931657363) (lf 954870333990141982) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515699) (lf 1044933530176258074) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 120955809267726) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358985919) (lf 122059079008326) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 121506840682651) (lf 1144021520219095098) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523358271) (lf 2023504) (lf 8523358271) (lf 8523358271)) (node (lf 57731273498665) (lf 6493992588950267789338) (lf 57731273498665) (lf 57731273498665)) (lf 3277077)) (node (node (lf 123705863938201) (lf 1144040762276560998) (lf 123705863938201) (lf 123705863938201)) (node (lf 745551) (lf 8781343810401557757964) (lf 745551) (lf 745551)) (node (lf 1144045712696983758) (lf 990879885126402080) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3211601))) (node (node (node (lf 1155211) (lf 1026904287253135384) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 806232303625043980) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951430) (lf 84671925010446) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950943288) (lf 130853695766576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 878300894658461736) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 98417297195044) (lf 4362543157) (lf 4362543157)) (node (lf 141302345490653) (lf 8117261028144852451348) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808609) (lf 1044956066809086032) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 11806208975238511067168) (lf 999920075568562268) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 108807456308923179341512744) (lf 990876586591420442) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326245)) (node (node (lf 55528894308389) (lf 7822284264148849655836) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794187) (lf 8191093036038052151308) (lf 1794187) (lf 1794187)) (node (lf 70926084186217) (lf 792723699739787300) (lf 70926084186217) (lf 70926084186217)) (lf 3318163))) (node (node (node (lf 927837191354310794) (lf 837755301926486044) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7583703081) (lf 1112511163147206668) (lf 7583703081) (lf 7583703081)) (node (lf 16846119067) (lf 90169483231246) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 1062958370958917700) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805780631) (lf 1008901983371526190) (lf 10805780631) (lf 10805780631)) (node (lf 16711688377) (lf 16577331248) (lf 16711688377) (lf 16711688377)) (node (lf 57731139018789) (lf 96766955749396) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002337) (lf 129757271130206) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122606218076303) (lf 1117009268907638868) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197630113) (lf 5682236762817187397644) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925227) (lf 8560289133987883630618) (lf 1925227) (lf 1925227)) (lf 3522869)) (node (node (lf 15503581351) (lf 1116985074618597416) (lf 15503581351) (lf 15503581351)) (node (lf 129757137707148) (lf 76971183210508) (lf 129757137707148) (lf 129757137707148)) (node (lf 958515) (lf 11006509092) (lf 958515) (lf 958515)) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 963880278936961096) (lf 15637881001) (lf 15637881001)) (node (lf 6510223433) (lf 1071933684510752780) (lf 6510223433) (lf 6510223433)) (node (lf 8121131061) (lf 8781713118765142343716) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 756691608145297438) (lf 10403111059) (lf 10403111059)) (node (lf 12416622741) (lf 12013699092) (lf 12416622741) (lf 12416622741)) (node (lf 8265136760400524181660) (lf 1062927584633323534) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249050845) (lf 1071984262045827140) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129505521691) (lf 864793392365174842) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980123829) (lf 135805256138820) (lf 16980123829) (lf 16980123829)) (node (lf 128108608413863) (lf 120956211920916) (lf 128108608413863) (lf 128108608413863)) (lf 3178765)) (node (node (lf 6509830173) (lf 125353654616164) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 666609716033650700) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598604) (lf 10737975328) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3293509))) (node (node (node (lf 1237127) (lf 878287699444989976) (lf 1237127) (lf 1237127)) (node (lf 129754184581260) (lf 9298276029010826690656) (lf 129754184581260) (lf 129754184581260)) (node (lf 64327135043605) (lf 9445777877827245113356) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 8781541988576371720240) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136316053) (lf 1026907585788018718) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023609) (lf 98417028661280) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 130851414065166) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 140750776959046) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506572230797) (lf 1008911878976176192) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341871) (lf 129754385449040) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755017) (lf 792718201376342042) (lf 66527500755017) (lf 66527500755017)) (lf 3490073)) (node (node (lf 1008894837821505688) (lf 138551552344176) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1695949) (lf 720652911562194956) (lf 1695949) (lf 1695949)) (node (lf 1144045712428351662) (lf 1153009474127659040) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3277139))) (node (node (node (lf 1946263557) (lf 1116976279800709144) (lf 1946263557) (lf 1946263557)) (node (lf 1071961176731410574) (lf 1112485874379390988) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 9076798001593970114710) (lf 6051252710184853962766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 8707854091473201627184) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10671546503) (lf 1008913530189774888) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 1112511164757819428) (lf 4362543145) (lf 4362543145)) (node (lf 140752589668572) (lf 720657309608706068) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023611969) (lf 1044957166320730192) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 86440483642843358226989070) (lf 1035937878545055816) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 96718788228421268019740704) (lf 1062970470351863900) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915977) (lf 891797393983979546) (lf 136904835915977) (lf 136904835915977)) (lf 3457321)) (node (node (lf 11342749859) (lf 1026906484464451612) (lf 11342749859) (lf 11342749859)) (node (lf 6241787981) (lf 9445471633052583362572) (lf 6241787981) (lf 6241787981)) (node (lf 70926084186161) (lf 8560081973902582349860) (lf 70926084186161) (lf 70926084186161)) (lf 3457381))) (node (node (node (lf 5435940877) (lf 954848892238331932) (lf 5435940877) (lf 5435940877)) (node (lf 12953460911) (lf 98415820701710) (lf 12953460911) (lf 12953460911)) (node (lf 51133398294557) (lf 9445471634152094990350) (lf 51133398294557) (lf 51133398294557)) (node (lf 9372081034554964132026) (lf 127550328799300) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828750302635278484) (lf 1035935128356700206) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 1112511165563125808) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280644) (lf 8781442893991406600212) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304224751841) (lf 130857722298476) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8191075032088930599054) (lf 1026938372113596502) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 581699) (lf 639588117464072204) (lf 581699) (lf 581699)) (node (lf 876643) (lf 738678304382681120) (lf 876643) (lf 876643)) (lf 3473719)) (node (node (lf 57727649128485) (lf 954865383100809274) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449747535) (lf 1044912086343778316) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 1062939679261327396) (lf 2007267) (lf 2007267)) (lf 3309935))))) (node (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 10920940896786848227366) (lf 9150593972437638709312) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449862223) (lf 108861046964236) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 127554355527716) (lf 2023603) (lf 2023603))) (node (node (lf 5436088333) (lf 1026906486276390940) (lf 5436088333) (lf 5436088333)) (node (lf 483379) (lf 135799216144398) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 8117360104038119899150) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619420) (lf 14898937924) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10404368998033204142098) (lf 878304193998700596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16845856923) (lf 1112519961656279088) (lf 16845856923) (lf 16845856923)) (node (lf 1099008067021611234) (lf 1062930883168206868) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157564759124213952) (lf 8707908159957497610334) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1318945) (lf 1026943873429831776) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 8190993956846249820172) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941613) (lf 792721499911225376) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 163834346553378) (lf 1117002666804641864) (lf 163834346553378) (lf 163834346553378)) (node (lf 6107603027) (lf 129751768203276) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 990888681219326000) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 878300893987373086) (lf 46731190542357) (lf 46731190542357)) (node (lf 516153) (lf 806234503587856410) (lf 516153) (lf 516153)) (node (lf 1826911) (lf 8781541969884674048014) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 990900775847329862) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129505521685) (lf 1026927929907249210) (lf 51129505521685) (lf 51129505521685)) (node (lf 16980025501) (lf 108863664291910) (lf 16980025501) (lf 16980025501)) (node (lf 9076843046387410583718) (lf 8707854076080038838292) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326221)) (node (node (lf 88521357631641) (lf 1135032459752079460) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535120453701) (lf 5903651734897633214476) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 1071944679626932256) (lf 69826438291503) (lf 69826438291503)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 13355835527) (lf 13355835527)) (node (lf 7449468943) (lf 1117019159479058534) (lf 7449468943) (lf 7449468943)) (node (lf 134154714497172) (lf 666610815545278478) (lf 134154714497172) (lf 134154714497172)) (node (lf 974935) (lf 1062946276331094064) (lf 974935) (lf 974935))) (node (node (lf 954862087519273109) (lf 1116979578335592478) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564823) (lf 16577200160) (lf 1564823) (lf 1564823)) (node (lf 53332690051153) (lf 8707908115977032499214) (lf 53332690051153) (lf 53332690051153)) (node (lf 9408965512754617893054) (lf 14764703824) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805813389) (lf 105562445316160) (lf 10805813389) (lf 10805813389)) (node (lf 12819325087) (lf 16577691740) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738633) (lf 8191147086930162090010) (lf 66527500738633) (lf 66527500738633)) (lf 3490077)) (node (node (lf 1335331) (lf 1144050657881211000) (lf 1335331) (lf 1335331)) (node (lf 1695939) (lf 9445453618654073847820) (lf 1695939) (lf 1695939)) (node (lf 62129856946225) (lf 130852622024736) (lf 62129856946225) (lf 62129856946225)) (lf 3490139))) (node (node (node (lf 3154370575) (lf 711654512359882780) (lf 3154370575) (lf 3154370575)) (node (lf 3288719401) (lf 135799081926668) (lf 3288719401) (lf 3288719401)) (node (lf 104576584825608357357961242) (lf 87970459942926) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 8781695110963702595632) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330428900450345598996) (lf 1116999921246863400) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 98418102403120) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 738671708118220820) (lf 15504023779) (lf 15504023779)) (node (lf 70926889525313) (lf 1071986461069115472) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88521357582479) (lf 963886881576763476) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197744801) (lf 1112518865902731368) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474212521) (lf 1044919782925271066) (lf 128108474212521) (lf 128108474212521)) (lf 3326251)) (node (node (lf 3154452519) (lf 954855487496159272) (lf 3154452519) (lf 3154452519)) (node (lf 5167947789) (lf 8117360102938608271372) (lf 5167947789) (lf 5167947789)) (node (lf 70926083956785) (lf 11006410788) (lf 70926083956785) (lf 70926083956785)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1135012667536048192) (lf 15637749927) (lf 15637749927)) (node (lf 16040714439) (lf 8781541968785162420236) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 8560280132286187012132) (lf 1859763) (lf 1859763))) (node (node (lf 1225023082331373582) (lf 107212853608476) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 1466515) (lf 1112479277846396948) (lf 1466515) (lf 1466515)) (node (lf 105181121531399715726917660) (lf 8781442890692871716878) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 139105067180253) (lf 17180917828) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043492070650799079562) (lf 1026919680415924276) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1532085) (lf 16576544836) (lf 1532085) (lf 1532085)) (node (lf 1099008067021611172) (lf 9932767252) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3227907)) (node (node (lf 35736342749209) (lf 123158389456992) (lf 35736342749209) (lf 35736342749209)) (node (lf 97926681115943859833552900) (lf 9445372553860781031436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824881924623630630988) (lf 8117360113933724549152) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 1450125) (lf 8486529217773582450784) (lf 1450125) (lf 1450125)) (node (lf 14295916691) (lf 8560280119092047478796) (lf 14295916691) (lf 14295916691)) (node (lf 16712114389) (lf 1071953475719954480) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980732527781374738436) (lf 878307491057238046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516119) (lf 98416626106394) (lf 516119) (lf 516119)) (node (lf 105785658228184424664186958) (lf 1062927584633421838) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 115457138711704186634616894) (lf 1071965570347958342) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521223397525) (lf 1116999922454822970) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592315) (lf 1112511167039520838) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243941) (lf 87971265249306) (lf 62129454243941) (lf 62129454243941)) (lf 3178773)) (node (node (lf 123705863954585) (lf 126456924340326) (lf 123705863954585) (lf 123705863954585)) (node (lf 15638012103) (lf 693631313797922828) (lf 15638012103) (lf 15638012103)) (node (lf 110621361578709332299202606) (lf 8560181050895361425440) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3293515))) (node (node (node (lf 13423149190) (lf 878307490654584856) (lf 13423149190) (lf 13423149190)) (node (lf 131404458762415) (lf 9372081032898448162936) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232641470535) (lf 5903651735997144842254) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023639) (lf 122057602613296) (lf 2023639) (lf 2023639))) (node (node (lf 5838725143) (lf 1144001176099864606) (lf 5838725143) (lf 5838725143)) (node (lf 2023575) (lf 1112485875990003748) (lf 2023575) (lf 2023575)) (node (lf 53332689952801) (lf 693635711039127572) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841377) (lf 15972810832) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 121506572181645) (lf 1135012668542779456) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 15839158380) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 891797393312874522) (lf 66528037642281) (lf 66528037642281)) (lf 3178789)) (node (node (lf 1017911383462019235) (lf 1026904285441196056) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1794243) (lf 738667310071709708) (lf 1794243) (lf 1794243)) (node (lf 70926084202577) (lf 9445804910420125663264) (lf 70926084202577) (lf 70926084202577)) (lf 3342685))) (node (node (node (lf 783713206178758790) (lf 783712106397941788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583703087) (lf 16577036300) (lf 7583703087) (lf 7583703087)) (node (lf 14832853147) (lf 6493992582353198022670) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 990900775847247940) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261038684137005078) (lf 878304193596047406) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711622837) (lf 98418102501424) (lf 16711622837) (lf 16711622837)) (node (lf 59930430972003) (lf 792714902841458708) (lf 59930430972003) (lf 59930430972003)) (node (lf 70926620958785) (lf 129757136912476) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365609119) (lf 1026937276360065108) (lf 122608365609119) (lf 122608365609119)) (node (lf 17248559281) (lf 1153052358504087662) (lf 17248559281) (lf 17248559281)) (node (lf 1049465172316979368) (lf 120956614574106) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424565)) (node (node (lf 15503532199) (lf 9150611973642008690728) (lf 15503532199) (lf 15503532199)) (node (lf 15906611405) (lf 8781442889593360089100) (lf 15906611405) (lf 15906611405)) (node (lf 111225898279995991730552880) (lf 891802891542118436) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 9372081002112122585152) (lf 15637749925) (lf 15637749925)) (node (lf 16040714383) (lf 999876089399083020) (lf 16040714383) (lf 16040714383)) (node (lf 8389599349) (lf 8707863092075386617892) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530148) (lf 135799618699284) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709890928797) (lf 9530015758) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050869) (lf 1044957166320730180) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286173) (lf 1116999922052169780) (lf 1286173) (lf 1286173)) (node (lf 16980074653) (lf 122057803939908) (lf 16980074653) (lf 16980074653)) (node (lf 108203214782563847118798886) (lf 1062930883168305172) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795)) (node (node (lf 2214830105) (lf 1135030264486920288) (lf 2214830105) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 6493920523659648335884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788191944845590604) (lf 8781442900588476366880) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195205))) (node (node (node (lf 4764917767) (lf 123154631229507) (lf 4764917767) (lf 4764917767)) (node (lf 1941669) (lf 1117015860944175200) (lf 1941669) (lf 1941669)) (node (lf 1744981) (lf 8781650055176219508748) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 8117459201921619902512) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 963877533244899358) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564857) (lf 1112516661644951578) (lf 1564857) (lf 1564857)) (node (lf 123710025097375) (lf 122055320911886) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358887647) (lf 127556637229126) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 86322065875085) (lf 900827140743299136) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 120958292295760) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642343) (lf 738675005847797786) (lf 66528037642343) (lf 66528037642343)) (lf 3375385)) (node (node (lf 123708011454621) (lf 136348770959472) (lf 123708011454621) (lf 123708011454621)) (node (lf 876623) (lf 9445426597056309575692) (lf 876623) (lf 876623)) (node (lf 1144045712696983726) (lf 999887084515360800) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3244369))) (node (node (node (lf 1171595) (lf 1026927927625547800) (lf 1171595) (lf 1171595)) (node (lf 855780697969049742) (lf 1112477078286237708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1108007568553951382) (lf 8117261024846317568014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515448) (lf 140749300564016) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429659287) (lf 878304193193394216) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 135800692539428) (lf 3825639465) (lf 3825639465)) (node (lf 123710025212065) (lf 8781343814799604269076) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808577) (lf 1062970465587003472) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022454287) (lf 1008916280780783688) (lf 18144022454287) (lf 18144022454287)) (node (lf 11806492703664705568816) (lf 1112511168515915868) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 136904835916005) (lf 999883785980379162) (lf 136904835916005) (lf 136904835916005)) (lf 3375401)) (node (node (lf 10773132748219717271556) (lf 864776897878818844) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1925259) (lf 8560027917512914272268) (lf 1925259) (lf 1925259)) (node (lf 62129722695761) (lf 96768029491236) (lf 62129722695761) (lf 62129722695761)) (lf 3514795))) (node (node (node (lf 7600842271574514024582) (lf 878304192388087836) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583834161) (lf 806232303759261710) (lf 7583834161) (lf 7583834161)) (node (lf 1810525) (lf 8117306060842591354894) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 655428) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780629) (lf 1008913530592428078) (lf 10805780629) (lf 10805780629)) (node (lf 12416524441) (lf 990890336124108848) (lf 12416524441) (lf 12416524441)) (node (lf 64328745918533) (lf 8117360107336654782484) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358969569) (lf 130856782774366) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 122606218043535) (lf 1135023663659057236) (lf 122606218043535) (lf 122606218043535)) (node (lf 9445602264933327044768) (lf 5903597691702104670220) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 8707908122574102265882) (lf 7449976939) (lf 7449976939)) (lf 3359031)) (node (node (lf 8486285992611741450374) (lf 954858786031042606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 9395798028) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 990882084149657636) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3244399)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 8412724213885960978504) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7583965257) (lf 1152998479011381260) (lf 7583965257) (lf 7583965257)) (node (lf 8389566565) (lf 9445804912619148918820) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 878294296917508126) (lf 14161240211) (lf 14161240211)) (node (lf 12148056213) (lf 1112511163684077588) (lf 12148056213) (lf 12148056213)) (node (lf 9298167940976811344028) (lf 1071934784022282254) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527069) (lf 1153049056546455620) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15944730714125) (lf 878307492936286266) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581213) (lf 129754385449028) (lf 1581213) (lf 1581213)) (node (lf 131407143526599) (lf 122055723565076) (lf 131407143526599) (lf 131407143526599)) (lf 3195149)) (node (node (lf 4362346521) (lf 125351842578499) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 81373255860236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 990879885126303776) (lf 1957999) (lf 1957999)) (lf 3342661))) (node (node (node (lf 1368199) (lf 711652313336627224) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 9372063005305799114848) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 9445804899425009385484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298276040562678857908) (lf 11811815472) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 810733705035423890) (lf 1026927928028200990) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564851) (lf 135800424005664) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194702) (lf 140747018862606) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106334) (lf 8560289158177139441734) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832345243) (lf 1008913531800387648) (lf 14832345243) (lf 14832345243)) (node (lf 12953575599) (lf 130853897093200) (lf 12953575599) (lf 12953575599)) (node (lf 66527500754985) (lf 7305703371390492999706) (lf 66527500754985) (lf 66527500754985)) (lf 3162395)) (node (node (lf 8265006124671624773784) (lf 139651063988336) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1679555) (lf 87970325725196) (lf 1679555) (lf 1679555)) (node (lf 9372022478413690945710) (lf 120957017227296) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3490133))) (node (node (node (lf 1207006483456303108) (lf 1116999920173121560) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 8781505959783715618958) (lf 98415686483980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 6493974567954688507918) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 8781641067768174051376) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429708439) (lf 1026913083346157608) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 1112518861339328548) (lf 4362543129) (lf 4362543129)) (node (lf 123709958095008) (lf 8117288049742616723476) (lf 123709958095008) (lf 123709958095008)) (node (lf 70926889590897) (lf 1071978764487606352) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88521357615255) (lf 109964249923656) (lf 88521357615255) (lf 88521357615255)) (node (lf 11806492703664302850080) (lf 1112518865097424988) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 136904835915945) (lf 108861986488346) (lf 136904835915945) (lf 136904835915945)) (lf 3162411)) (node (node (lf 12148088997) (lf 900806794409476126) (lf 12148088997) (lf 12148088997)) (node (lf 7315529805) (lf 792710504794947596) (lf 7315529805) (lf 7315529805)) (node (lf 62129722499121) (lf 8707655926492527198244) (lf 62129722499121) (lf 62129722499121)) (lf 3539301))) (node (node (node (lf 3288604687) (lf 954870333855924252) (lf 3288604687) (lf 3288604687)) (node (lf 106114751783081) (lf 135799216046094) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725718605853) (lf 792711604306575374) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 129749620490308) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 107214061568046) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341787) (lf 1044933531652653104) (lf 4228341787) (lf 4228341787)) (node (lf 107598678076773038304280612) (lf 81369229721620) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304224751809) (lf 140753327095916) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8191210140627843104918) (lf 117660831318102) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 680003) (lf 7305550241306580729868) (lf 680003) (lf 680003)) (node (lf 1007723) (lf 738678305187987488) (lf 1007723) (lf 1007723)) (lf 3506487)) (node (node (lf 57728185999397) (lf 8412616123096857378880) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465167) (lf 1062926485121695756) (lf 5436465167) (lf 5436465167)) (node (lf 2007251) (lf 1071946878650286116) (lf 2007251) (lf 2007251)) (lf 3342703))))) (node (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 10920940896786848227364) (lf 9298167925027583557696) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 6375989263) (lf 8117459182130410602508) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 129753378816036) (lf 2056419) (lf 2056419))) (node (node (lf 5436219405) (lf 1026927927893983260) (lf 5436219405) (lf 5436219405)) (node (lf 1482931) (lf 12013649934) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 8191147080333092323342) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020088513050675347548) (lf 15570108484) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10404369013426366930962) (lf 878307492533633076) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004372998078618) (lf 108863664209988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1062977070778040484) (lf 891794095449096212) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 1157564758855778496) (lf 9445804944504986124382) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 18144022470681) (lf 1035951072684589152) (lf 18144022470681) (lf 18144022470681)) (node (lf 97926681115943860034904130) (lf 8559928838321111941132) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68727060930667) (lf 7305703374689027883040) (lf 68727060930667) (lf 68727060930667)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 1450149) (lf 1144024264971518024) (lf 1450149) (lf 1450149)) (node (lf 102157552558725185994768402) (lf 130851279847436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852433461) (lf 999895880608284720) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 837756401438113822) (lf 46732801155093) (lf 46732801155093)) (node (lf 466983) (lf 1112479278249050138) (lf 466983) (lf 466983)) (node (lf 69825498701915) (lf 9530114062) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089087) (lf 999907975236288582) (lf 2089087) (lf 2089087))) (node (node (lf 51129505521677) (lf 1035935129162006586) (lf 51129505521677) (lf 51129505521677)) (node (lf 2072733) (lf 135802974240838) (lf 2072733) (lf 2072733)) (node (lf 9076870068535266164902) (lf 8781641052375011262484) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162383)) (node (node (lf 106113677910173) (lf 1135032463510175844) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259987013) (lf 6493947545257412608012) (lf 57729259987013) (lf 57729259987013)) (node (lf 110621361578709332567834702) (lf 1153009474127560736) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3195211))) (node (node (node (lf 13490266265) (lf 837753102903230488) (lf 13490266265) (lf 13490266265)) (node (lf 97318524477583) (lf 1135043453861691504) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364884) (lf 81373390077966) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2040055) (lf 1071953475720052784) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 1116999920575774750) (lf 1237015) (lf 1237015)) (node (lf 2023615) (lf 990879885126164512) (lf 2023615) (lf 2023615)) (node (lf 70925010329693) (lf 8781713106670514438158) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 14898937936) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682637) (lf 107215269527616) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325179) (lf 16577708126) (lf 17114325179) (lf 17114325179)) (node (lf 66527500738601) (lf 8560081968405024210970) (lf 66527500738601) (lf 66527500738601)) (lf 3359007)) (node (node (lf 303139) (lf 1144052853146370172) (lf 303139) (lf 303139)) (node (lf 1794255) (lf 6493992581253686394892) (lf 1794255) (lf 1794255)) (node (lf 70926084202601) (lf 8707854082677108604960) (lf 70926084202601) (lf 70926084202601)) (lf 3178845))) (node (node (node (lf 5301985295) (lf 878288799225069596) (lf 5301985295) (lf 5301985295)) (node (lf 62125695688745) (lf 9395658764) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967087323) (lf 8117288046444081840142) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315186360) (lf 8781713125362212110384) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1261025489527685140) (lf 1135014319756378152) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953526453) (lf 135801497747504) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 8117306064141126238228) (lf 15369789603) (lf 15369789603)) (node (lf 70926889394241) (lf 1153051255569743952) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606352326807) (lf 1008922874092453972) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526449) (lf 1071984266676387944) (lf 12953526449) (lf 12953526449)) (node (lf 136904835670185) (lf 1062934181703188506) (lf 136904835670185) (lf 136904835670185)) (lf 3178801)) (node (node (lf 6912548903) (lf 1008898683024703528) (lf 6912548903) (lf 6912548903)) (node (lf 7315628109) (lf 8191147079233580695564) (lf 7315628109) (lf 7315628109)) (node (lf 111225898279995991999184976) (lf 990882084149559332) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 1144019866925006912) (lf 11879653541) (lf 11879653541)) (node (lf 13893165199) (lf 9445624755439914237964) (lf 13893165199) (lf 13893165199)) (node (lf 1728691) (lf 8707854084876131860516) (lf 1728691) (lf 1728691))) (node (node (lf 1225023082331373580) (lf 1116978478823964700) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 1482805) (lf 806241100255068180) (lf 1482805) (lf 1482805)) (node (lf 105181121517887267174711324) (lf 9445525677347623534606) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980599021) (lf 1044956066809086020) (lf 16980599021) (lf 16980599021))) (node (node (lf 8043618172539944263818) (lf 1026927929504596020) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16980074677) (lf 1466436) (lf 16980074677) (lf 16980074677)) (node (lf 1892455) (lf 990873288056635412) (lf 1892455) (lf 1892455)) (lf 3293443)) (node (node (lf 53328528793625) (lf 1117015862219309152) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 5682263784414951669772) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 8191147090228696973344) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522881))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 1941681) (lf 1026943867859796064) (lf 1941681) (lf 1941681)) (node (lf 14698602707) (lf 8781641047976964751372) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 1153018270220582960) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840614172431630340) (lf 900806796221415454) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 319511) (lf 84670381948954) (lf 319511) (lf 319511)) (node (lf 105784551419033653416149022) (lf 1071934784022380558) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985967) (lf 1153030364848586822) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521223397517) (lf 1135009370007896122) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592303) (lf 1112518863621029958) (lf 4362592303) (lf 4362592303)) (node (lf 66527500755045) (lf 8117288053041151606810) (lf 66527500755045) (lf 66527500755045)) (lf 3195157)) (node (node (lf 123708011454623) (lf 1117019164512288870) (lf 123708011454623) (lf 123708011454623)) (node (lf 15570903238) (lf 84671790792716) (lf 15570903238) (lf 15570903238)) (node (lf 131407411994799) (lf 8781541979780278698016) (lf 131407411994799) (lf 131407411994799)) (lf 3342667))) (node (node (node (lf 109962438312070) (lf 954870333587488792) (lf 109962438312070) (lf 109962438312070)) (node (lf 131403519221903) (lf 806222408020246540) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248672278) (lf 6493947546356924235790) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2039929) (lf 127555160834096) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 1144021518340046878) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361316282518) (lf 98417297096740) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313297) (lf 693635711844433940) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 17180917840) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14832345229) (lf 1135014321366990912) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 16577822828) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 84667764604954) (lf 62129453998121) (lf 62129453998121)) (lf 3227941)) (node (node (lf 1351717) (lf 7084306414808068325404) (lf 1351717) (lf 1351717)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315)) (node (lf 70926084202545) (lf 792723698934480932) (lf 70926084202545) (lf 70926084202545)) (lf 3162463))) (node (node (node (lf 927828394254614662) (lf 878297595318222876) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477609) (lf 990890333708189708) (lf 4362477609) (lf 4362477609)) (node (lf 14967070875) (lf 738668408778031118) (lf 14967070875) (lf 14967070875)) (node (lf 8523833435) (lf 999907975236206660) (lf 8523833435) (lf 8523833435))) (node (node (lf 1261038684137005076) (lf 878307492130979886) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12953526441) (lf 135801497845808) (lf 12953526441) (lf 12953526441)) (node (lf 59930430971973) (lf 7305703368091958116372) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926084087873) (lf 130856648556636) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 87421577519247) (lf 1035944475614822484) (lf 87421577519247) (lf 87421577519247)) (node (lf 17248559265) (lf 1153057310265835630) (lf 17248559265) (lf 17248559265)) (node (lf 1117020816129196200) (lf 122056126218266) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3473717)) (node (node (lf 11745419427) (lf 1035920280788975656) (lf 11745419427) (lf 11745419427)) (node (lf 14832738445) (lf 9445525676248111906828) (lf 14832738445) (lf 14832738445)) (node (lf 111225898279994892218925104) (lf 8117459195324550135844) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 8412670170690432434248) (lf 12416589993) (lf 12416589993)) (node (lf 7583965263) (lf 1044912086343876620) (lf 7583965263) (lf 7583965263)) (node (lf 8121131109) (lf 8781695104366632828964) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 1144000076588236828) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 98416223453204) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103322218653) (lf 990869989521653774) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 1062971565098647620) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143888236565) (lf 1135014320561684532) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581237) (lf 135804584968260) (lf 1581237) (lf 1581237)) (node (lf 131407277777095) (lf 1071938082557263892) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 35736342732825) (lf 1144037463741677664) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 666609715228344332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314358860) (lf 891800691847757856) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3227973))) (node (node (node (lf 4765048839) (lf 125353654517827) (lf 4765048839) (lf 4765048839)) (node (lf 15906152589) (lf 1135030259722092640) (lf 15906152589) (lf 15906152589)) (node (lf 46734814781461) (lf 8707908114877520871436) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 8191246178216592326704) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339658901) (lf 1008893187278503966) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515687) (lf 1062947928685772826) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 127552879132686) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887615) (lf 129755660517446) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10537361557) (lf 954870336271843392) (lf 10537361557) (lf 10537361557)) (node (lf 4228341791) (lf 122057803939920) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243913) (lf 738675006653104154) (lf 62129454243913) (lf 62129454243913)) (lf 3408153)) (node (node (lf 123708011454617) (lf 136352529055856) (lf 123708011454617) (lf 123708011454617)) (node (lf 876635) (lf 6493974566855176880140) (lf 876635) (lf 876635)) (node (lf 1076488969238724782) (lf 1044923081460154400) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3293521))) (node (node (node (lf 1269899) (lf 1035935126880305176) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410598) (lf 806234502648332300) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108003719927611542) (lf 8559982882616152113166) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164280) (lf 8191345257408394657840) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671546515) (lf 878307491728326696) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 12013830180) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490593) (lf 6493974571253223391252) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023743073) (lf 1071977664975962192) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 52229017165851) (lf 1026930675532202056) (lf 52229017165851) (lf 52229017165851)) (node (lf 11806492703664705568800) (lf 1044956071842349148) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 128108608659657) (lf 1044919782925172762) (lf 128108608659657) (lf 128108608659657)) (lf 3408169)) (node (node (lf 10773348921001831055364) (lf 954848890426392604) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478226382986) (lf 8707601870102859120652) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129722695729) (lf 8117360116132747804708) (lf 62129722695729) (lf 62129722695729)) (lf 3375461))) (node (node (node (lf 2214715405) (lf 864776899690758172) (lf 2214715405) (lf 2214715405)) (node (lf 11216124835161333678120) (lf 806241099852414990) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332555817045) (lf 8560027918612425900046) (lf 53332555817045) (lf 53332555817045)) (node (lf 17114816731) (lf 120952453726276) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416393365) (lf 1026916381881040942) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 1112510066051481648) (lf 16711622825) (lf 16711622825)) (node (lf 59930162274341) (lf 8560081965106489327636) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358969537) (lf 140752387571806) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122608365592719) (lf 1135023667417153620) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 6051171644292049518604) (lf 1597507) (lf 1597507)) (node (lf 893035) (lf 9445804907121590779930) (lf 893035) (lf 893035)) (lf 3408183)) (node (node (lf 1384489) (lf 1008905280094470196) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 990868890010025996) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 999889283538616356) (lf 2023669) (lf 2023669)) (lf 3260783)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 163831125229602) (lf 1026930673720262728) (lf 163831125229602) (lf 163831125229602)) (node (lf 7584096337) (lf 120955675049996) (lf 7584096337) (lf 7584096337)) (node (lf 8389566549) (lf 891809487940780080) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 783713205909569566) (lf 1220629) (lf 1220629)) (node (lf 16443154597) (lf 1044933529773604884) (lf 16443154597) (lf 16443154597)) (node (lf 9298167940976811278492) (lf 891790796914212878) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980549869) (lf 1071986461069115460) (lf 16980549869) (lf 16980549869))) (node (node (lf 51129237069845) (lf 1008908580441292858) (lf 51129237069845) (lf 51129237069845)) (node (lf 2072769) (lf 135805524607044) (lf 2072769) (lf 2072769)) (node (lf 131407143297191) (lf 129752305074196) (lf 131407143297191) (lf 131407143297191)) (lf 3244301)) (node (node (lf 6509830169) (lf 125357412712548) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 8117234002149041668108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574823) (lf 999887084515262496) (lf 69826572574823) (lf 69826572574823)) (lf 3162439))) (node (node (node (lf 1630343) (lf 878288798956634136) (lf 1630343) (lf 1630343)) (node (lf 3288719375) (lf 1035953266137808996) (lf 3288719375) (lf 3288719375)) (node (lf 134705007206549) (lf 5682263785514463297550) (lf 134705007206549) (lf 134705007206549)) (node (lf 991351) (lf 990888681219424304) (lf 991351) (lf 991351))) (node (node (lf 954848893111279762) (lf 1035935127282958366) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1466535) (lf 891811143248035872) (lf 1466535) (lf 1466535)) (node (lf 8265145767599913156766) (lf 8560280120191559106574) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445881521099734106302) (lf 8781650087062056714310) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521223348365) (lf 1026926277485690944) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575583) (lf 135805658841168) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642341) (lf 792718202181648410) (lf 66528037642341) (lf 66528037642341)) (lf 3277083)) (node (node (lf 1008911880453079196) (lf 1135043454868357240) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1794253) (lf 8117288045344570212364) (lf 1794253) (lf 1794253)) (node (lf 62129856946281) (lf 122056528871456) (lf 62129856946281) (lf 62129856946281)) (lf 3539285))) (node (node (node (lf 112160656171146) (lf 1134990678310223896) (lf 112160656171146) (lf 112160656171146)) (node (lf 1071961176664227982) (lf 135799081828364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 720654010268516366) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284712) (lf 8560289146082511536176) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 1026927928699289640) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 1071955128611618852) (lf 8120705081) (lf 8120705081)) (node (lf 140752589668512) (lf 8707583860102396117012) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889590881) (lf 1062977062656868432) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521357615247) (lf 1117002671837872200) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575601) (lf 1044957171353976926) (lf 12953575601) (lf 12953575601)) (node (lf 128108608430249) (lf 10335420442) (lf 128108608430249) (lf 128108608430249)) (lf 3195179)) (node (node (lf 15369314469) (lf 8412616109902717845544) (lf 15369314469) (lf 15369314469)) (node (lf 5436448781) (lf 7305703363693911605260) (lf 5436448781) (lf 5436448781)) (node (lf 70926084153425) (lf 8781442902787499622436) (lf 70926084153425) (lf 70926084153425)) (lf 3359079))) (node (node (node (lf 5436088335) (lf 963877533110681628) (lf 5436088335) (lf 5436088335)) (node (lf 12953460905) (lf 78070694699022) (lf 12953460905) (lf 12953460905)) (node (lf 68725987057749) (lf 7305703364793423233038) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889607277) (lf 130849266335812) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 50031738724379) (lf 1116999921649516590) (lf 50031738724379) (lf 50031738724379)) (node (lf 8254873627) (lf 1112516663121346608) (lf 8254873627) (lf 8254873627)) (node (lf 130307766132963) (lf 9932668948) (lf 130307766132963) (lf 130307766132963)) (node (lf 141303956119745) (lf 8560289170271767347292) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8191210140627843104910) (lf 1117010368419266646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 639588118269378572) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 90170691190816) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 89464347826477860678582308) (lf 8412670166292385923136) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6375989319) (lf 1071933684510654476) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 1153011673150914596) (lf 2007219) (lf 2007219)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p27798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198c15c82b505da060c17c88a2918b22ac46486e111893f76801811d1fb9402626a849e8f5f1ebc1dc50078f2a1eca802c7250f0a1ee2800c6470cc53ee6800800d00aa3ee40db804919063ff40da81af200a06dc02b8053002a401c5d38317017a3f7408f8be509aa2f9c0ac88a3914620f2803c1b7036a015c00a807b1a7e04747ee831701793ff602a8fc28893191c2244fb99ffa401c5f7900107a60f0c7dc8647201e127c80680f51fba198c316901520264022806c647001a403280ac05317c22f945ee84cf0872259a809c05700f634fc71f8e21023a404621c887aa01f3ee43239007200200340d8900d809611240244fb9a00e2fbc7dc900717de26fc4c786e31369402e03d8e3ea0130154641489f84b2227a333c6470ccd401e1b79000a00b2194032886ca007015c0298055189e2e9c03d8d3ea0033fac02a8c5d00a62edc7ffc07b1b113ff600682f105de01227e4cfc9104d3fee40f87e89e7f191c79f4ff99f420a5a7fbc2f91e7d3fd602b8055067e03740bc4f638032005c00683cb01aa3d8a453c59b04750c0614280fd0601204e14283008f23015c02a82b9056a05e23c7cff10d8e014c3b986f5114e2304462866d0c7e0b7c30a83550f161e3c40a87911026209432986830a9a14fc2c2889b11763fce0ef823a9fe30cb419988a70ee623327f7c829104d3fae02980551fd63fb65bc808519013fae03b807f17c13fa60bf89489c93118c0ac8104991f024c0824795903e1e525f7c055191e014c7248bee9fcf0414793871a8893159c2244fe58e4a1e143ce4e4980f639227f1c78f0f2220923b6c8150ed93f8605382968eff20a43bf424384861dd27efc34904a93f7602a80531fb7310c678807b17293f6603d8d989faf04846664e399c8638e41d28e289fab07b42924fd38f120d4a7e1c33d1f853f4666c8b97023233327e7c4ff0c213f367d88296900b201414b4fc383d609f412a4f998c8e158c3304f8f8c8e3e624c4c1eb04a924ee1a585b68f831f044c489b50dda25123e0cf8f0f821ba449d47c18dd61bb44c4444f8c7e186422786571f921f023b9c3471f851c5e38b8772852f0a0c14b4fcb8c9219cc35e4fab813e015c0298fab00ae014c7e54819903203aa7e5c123022e04945d848a38146228a7e4c829101d26e64dc86e10dba25124dcc9b90dd625327dac2e30c7e3ed27e3cfb304091d6e401875a9f8b015c02a84b702f53f0e02b8fc1851219e41834fbf8152120407e8cd29f7b1e2c7ddc81510253ee67dc89890dbe26e27dcc6dd0dd2264a7dbc0ed10331c5440c4fb5840a195c7d9c75b1006205a7d8c76b102105fe0bf89930dc224ea0bfc6df0dda25320bdc17b058a05fa7d5cfab02522e9608f8ba49f5f181c3524f89869a3e227d6c7170f1d3eae02b8053177e337408e8d2e8e73205439c4f8980ae015406e8f889f53191c3158fa3056e19827d3c6470c5e0bb433048058e6e03a238cc719100a17d27bccf790e693e961e983c30292126a39bc76b0e6d3e8e27285249f431e243b5c8230ed53e7e33c86c08eeb1c643ba82b09f3b1e2c3acc8150eb11f7e41487de9f371ce440a878a9f3318a4330480190062002664c12719913e5e33986109f2b18e47c24f938f0e0d4a7c8c249059d3e3e4a486ef131d3e367c686e50d9625427c6c94d0db2271a7c5c0e1059d1cee090811919b91c5638a873a9f1312ec0c14f878512192433c86109f0b0a1c1514f83802e0c8c0f04f819c561a0471249c3937e270c36789489eff1b9c4df4f7d862e07827bdc7df10521d527bcc8290f81096e33986be84b30964161825a9eef050c0e147338ff21cca7bac46d02193dce32680d5085211527b8c6470c563d927b7c6471edd3cc6197835b05623cc43c34f5d8c8e3d72286c64b03e213a429145078a0e17ec2864f6f85ee18b43324f6d941228e43758a3c948f282c52386cf14911f9609f871180a6017a2a9c79b0aa61c443f24f6b8fd61e5e4068796829b0fbc0a6805e9ed30bcc333439d86fe0e722fec64708930bdc3334443888617f42244f678bf21824220452783da149a7b2c2f70cc93d8e06880cf097e0f4c0104f61817611127afc2f90ccd3d7617c86649eb701540384f598c56197a78cc05500de01c4026804b01ba0d2417a8f189eaf175c7a84f55903a1d727a9c3790e361e4c1c4843500ba04542504f5187c613bc2c84f4f8e423d363fc87c89e970de41f184f7005a0e2a3b1c7110ec53d262bf83d69e8f03d405e4f45805a0de41c581d91e871e6c3a8c7d30ea11d7e40f875e8e531ca43af4f418af209041104f3f8c52198a79ec02d03f613cc0eb401180223cee10c804c9e730bd410e48079046201a3cfc81d0f3d3cde2e285909e6b15dc2c84f3385621da4798c8290ee93cbe107804c9e5b1d7440e871a9e5708540264f1f869a19cc78f4727903a1c9a794c0f3059d3c9e40e873c8e53207c3944f258fda1f4c391474f901a1d3a791c4f10b213c8623f861f0d09113e211844e9e3f192425b86f30d813c7605980209e3710442dd4f198c9607b41674f178c9216c4522c1f30a5127c678b8a450a8627c278bc52d0a6627ca78ac1ed0a453c4e29684e109f928b67898a2d0a6a28ba789c53f0a5e28ca788c0d508a93c3e16983549e1b138428a4f0b83b60082328c63f0ca1272e16982dd1395) (q (ReplayFast.packedGroup 6 0x3d6a414c463101907460e8870a904714640fa45178a2e0e72410c20b042e0b3a40fc40f008a01ba40ec3e51ea5154e1bc8552902b00e478c480d80463f9a405c6c720011aee20886ba9013190c495473b823a1cea401c63b1ec11fe63218f0c8a2b190c28a438986f20e221c6c37907190e1e1bc838687170de41c546558c7e195232cc63f0cb1194e31f86528caf18fc32b44518c8a1142356c6410d591aae32086aa87270dec1c9439786f60e5a14ac28305290a661418298872b0dec1ca47f1865a3c3a3edc12d1efd1f6680a87d587ee3afa3d4c4111f3d1e1640a87a88eef20543bb400b8f0a002a3b2c7850ec91d4e3c287528e871e143a147a5903e1e92232c7d508c91f0e3ea87c28f7b1f543de47458faa1d123e7c8030fb51cae401872a8f8b208c41047bb90461f623c0c8230f011d1e4148746884f1fe4213470d901a1c323d1c80d0f451dee40e877a8e17207438547ad903a1fc23d5c81d0f9d17d640585f48f5320242fa44658f8a1192213c7bb084d0ee63d583b88f4f1ea41dc47a58f4e0ee23bec7ad07711dee3d283b885631df415847798ef60ac23bbc77905611c4e3bb82b080171c4c005470f8e1e002a386c70d00151c2e385800a9fef015c02a817a9fe30f8c8204fd5825e1c441df810c9f53191c7fb48278676209a7d1c64b1fa9228e21888a284b7192412d4f9985ee3e622aac5551f513dd63258fa29ed3015c7ba4f598c8e3d627b2c6471ed13c563238f648a4f192c293410f80ae043a085c0570215044602b81108227015c08943a186fe0e82036c05500d901d602a80748d7b192435e49cb85be272a183c289060d1b1632486c48d7f192435f410d80ae0432219c3810865199632386648cc3191c330465f8c8e197a361c6490d8514963258524948b192c52245298c9614a2290c64b0a413c463258f14873f0dfc1cf439b86fe0e6a0e6c28b039901be02a806e8c0b193478844538c9a114a22dc64d08b51156326845488b3193422c4043882a010a291c6050a453dc61988ff08fef158c7b847d18b5612c43fb87f90fa13f9e08e80931fce0172828c40d07ad40ee235903aa09703d48188217041624bc82581b89eff01547bf504f87760f1c24d47fb848e0b3a3e9c7d30ff5413635485aaa09724bc02a836304fa0b3c020806ca08703d482150478076411a824c363049a0a02823c03d059d410e82180bea08b15d42d55043801e01227bdcf7b03fd41061c5903f9ed6164202fc05307de017a403c21900a101c615885f5100e1dda021c05500860944038503d82de0b3a81dc4690c21405680a83ff08023b7281cc21b059d1d063b1874089cb15c42b784e50a511c7640f871ca06f0e041eb5035927a254c369894a8f931f243fc8798a03b10e46234f7f82be3dfa33bc6770d811d7680e875ca0670ad412b5031807201227afc6471ebd115e32684568fc720543f1502f842640b607b8048a05703441a481788e931f543a4414d80a60532814c4eb0b21409e5bf90258106318a811c0d112991fa63f4881f0f651cbe40f872ea04307ac12b501f8c9a037422b4731901a1cc239ec73d203b20743c9501b80723d6a804c4672011406601c804c8e971e143a5407380aa01ca80bc371059e197438450159d7e3ab42028ea69d7f0fec1fc8ebea01f300c03c8c9ea01700741eb46bb8d761302801c0f9042601427ffc3830c213fae7aa87e69fd303d402547258f0a1c927eecf4d09193e7e23386b509a6130270dc0531c353dfe04b8f749e4b015470dc03900dd051e1f7805500bf051c02f4dbf8c9a192425e460d89de13cc70d4523857e183429145538aa60e2a4e3c1490385270e14781e08e7f1fe439f468b8d161a54308437186ca0dc416749bf877a0f0c4dcc28d051600824dacf250b251fb63e987ed0b25263e77584d11b7d254610d80f7009d2536026804b05ea03ea497c16502d20b3a495c1e71e19246e1f5802300ba3c942c848cd8fa61fb2460cec7196a01ec61048a381b2115244fc649068e3e7a360c6490d81209e33586410d96168c3554663802a045445186630f1f0a6c07b80bc8cc73ee47f58055131e198c363892b115623247f883590f0e20a4413891b0f1e230446686410cd61aac2ce85a3113d246e7dc898f1fd6400c08a83d30786014c48d492b8cc6263c80181151f723fac1e983c300a6231448dc49f037e3ffa462cfeb00a601544628c5d1ffe05642698d8e918b015426b84d9118a048464281591cad2316029805516f205645f34663931e400c7dc8bef0cc6231407e894d0ee6246c49786e1125525364e189b5129a1b244a846639146045400a86470cc60a8431680c2936b1b5437089c6929326e44a489bf0dca26d24c7c0531fba2f8c8018121201505fe7f4817f1efe263a805c055201632127ffcbb7024236327eec1151fd60f4c1e1805300aa127c7ee84d5176e3ffc62e4fdd87860f4c08a88a3093e0f5402b8053001a005402a817b035a02f414e900f03060b0c7ee500f87aa0f0c029800d05923f76024804b043a159445348a3a00604547dc8feb07a60f0c02b8053001a01547ee8bb714b2296c5bc8b95023e2f9424f84a109aa13645f38bef02b2228c46281ad0092403c1518345060e404e30485f908890a8e19481dd0c760a8a807c05700aa403615c82b50305228e02b80550c5a) (ReplayFast.packedGroup 6 0x31e2662d17709e613dc6625177993613c464c50ef88ae43bc22a517597020204608517387c60f6460c517187ca0f7c585516188aa0e8275bceb71d120e9476540bb817645822cbc36f037d163e2c783b10b2d29468b88a51010229928b8c079010e2a128b7c1490d3612728b4d16722d145b627b84f117f545ae1f184ef07560e2a8b4caed14ee01ec52c5167a2ce01e40438a80a2cf298c0408a4ea2cb2fcc0408b7aa2c71d4481dc72300b913fe27f903a8a3b14741d051618c763e125f5d16117d62e240408c18a2c34584722807b1915458604380791959457e06b8020a2bb2f5427b8c36a2b71a4c31b849ca2b33b2465b80811c9d455e019840300d1434603c8c9293bf00ac89d45458a8a277a7bac61b21a128967dd87fe93e7192c32485b293c70ea41d38e7493c3155c7ba454f87560ea473545458a8a27842a7854113d927862a289f30a92290a2a2c54b0aa215144f549df93be278450f8547144927862a1854d1441277e4f089e30a7e277a8aac57507f61dea082c12108c204128a9c7b30f2a4242251c45f07f21e921cbc033072d127624e83bf0945036e06d80d100953ce6025804d03d63ce24dac3eb136a01728a8c16d02ce20828a7c1331ed145360198394a29711bc0b184bea0f3118483c43f187e245260a287108f9b0dbc0e147438e861f328a3c71b00b945161c487c90915450e2109141a1ba1eca84cc15d0f1e411c84c513f80da091c794513d87e21c4289dc3d9071144e61d78050a26f15dc11245898b120e32833d067203544ae16d912aa26b105480d51338072093a35ec6c30d7a0ad42fc9000a263159c78a512f8c2e1942896c46f021d07be01089b903de0b3a895c2051f3b3e741ad418f8192063c076512986761aaa129c52f0ff101ce129816900e5449e1208222a24b117c1ed877ca2470eb401f82fea2431c1c38286291e29447e33986f30d49447630d8656a23719c440951198c3e121c342509f808a427a88bc66b0d55445630f82dd1fc1444e6ce86811b45444605380e8a21f1b8416f86551f7a0d5a886c6730d81442e233841107ad442626284209e371ad478d5107899e17342104479884211e42c651058ef61f9c2c950c98eb61dba75fd0c91d7d440e0ff84fd0f761d5a880c4d3097b104425e43b987723d3424450ff8c8e15aa87ec41302d601ba87dc69709b2127c1e8859a9387270c05750f98ef61ec2834c09308c241a287bc3dd0baa15dc278859121ea1d4e3a987eea1eb071c0eb50f389a6127a878c51b059d3d0e01684f31e7a3d0c1c550ef88160e72876c23d0b6d435e2ba90651e6d1ebe2bb87af0e861d9486b50eb9e86075a853c401214d43a63fd90e782ea01ba86bd0d7020943962bb90650b21438e01684f7071943862bb877aa1bf0e8c02850dd8aee1e9286dce1b0692406a0bbc41302ee386a86cc57704412056207803f1029435e0028220a1ab04ec38850d387c210e484887c9210d434616c86529fe313bc7f850cf8eba0e2a866c3e30711432e33c83470d7d43261a28110a12300ac84850c7882605cc70d50c58f8a1a0a811d02300953cde27b8f36a18300e43fd88212181430e16790c181ee40c279bc5751e6d40e610690389eaf15dc7ab50bf88c642f6202877a902b0e6c40a839c8ff701bc3fd8f5aa15342a402e50bb80723c3285cc17502ee0b3a3fdc3490ff542de01c8f2e886310c422b50878992421a85ac23d1eb542ce04b8110a0a315e4110503d882a01ba787c4011e1d05c60b8903c9ef7079c7bd88088e1f1dd43aa82048d3b0dfc8284517812602b221fc3ed0d3a10fc25040998132184217fc40d0a2d0bf63b1870e80e30bf417f8070a0a315fc82841d183a202c2219c62f086542c605e863b017d42be0b584131e4942b620a8043125e3c92855c4d9093d093e20a824ea1533f941c54e498126047472450418af2071c8204581a07618442c083d6a14f15e43d250838802420a219c2ed2001026604c84328fc31f843dd84fca06f1a74346903b206e1842852c15f20ad428e2bc877a991f0474647509187c24242850c4151c35427e2078f5aa13b000c1cb509b807206940b4816521332084024509787da425634b859aa12713cc1c5509188720e22247c48f0b35423e38487070ce61b12846c3470cf21b127e7c5011f9d422e0378041059d123e33e848ea11310a422a508788be122a794c0f91e51420e27983a7210542163cf8792a1070e2c28887930f3e0e5a839d07320f1420610a8048a0ff13dc0e385951fd60882830c02b20c1002e005879c897b1ad425e507d8b2a41ee466870ea0f3024c08f81048e7f13dc04983e306f215dc0e383b90f5e1e9c39f87530f2e04140ec80a9071941de167907581ae036c010472980d21ca411045898b12123a839c73d1f3d41c6007804aa0df071c110506d8f2611843bd506b807e0082834c577038e002c3d7506787761c42832c77b0fcd417e82f8220a0c7411c02450618b223dac7cf505f8eca1eba82ec3d10b65416e1b981b8a0b30dcc0e05057825a3afa82ac3a30099414e10c8280a0830914110501586e60a027f3c129004601727cfc43907193dfe00281d69ec31ad43824f5381e6208278ccfad06b1001e7938461020a001c3bd410788c2024c0834f0f8a220e5a786c20f00913afe04b810c925703d4024424f849e))) (q (q (ReplayFast.packedGroup 6 0x1540ad8c5918a20abc2ea820480b7016c41b805700c601ec3568d671a6e03d40e38ccf21b21d843a7870d0142076242dc2db04ea014c1a9878d0e561e1c7f7805701162ebc356c0fd02b2248c3b9831313521ab44d2484b81fa2eba423c66d102520f61a586c28d5b1b3c33586ac90730d0c183480b9072073c48682d310160d4c7d082949073014c11d480b8c26186c4d082f720011e160e783d30786005c02a831d062e0c7c1858885121a07844d289230c420b647e1866d052a23dc3b483350efe204c07e823f117606bc4c1849f0dbe121466141d584da09d413981d48cc71b941ae44c180a608ec00b81e11f060c843318884853710cc2fe81e083ab23dc49f8ffd11b9063e1588715031d05fe02a8cbb00a6309c03d8ecc81cf1e1c7f786aa815700a48344015864202ac00a8839062e21dc0ce801500a6075402a8b81015620e41918893062e21dc1868873065a0b74419888f05da18bc80086c706ae1e1c7f780e717c608fc43682590b3a445c445889704e20d2c4c4886881cf02ac00a883900a607541918893062e21dc1868873065a20cc447862f05da2ef41138f85013e039a00ac32302fe014c02b81d5175e02ac0068015053630a418b84c1030a136460f811f173a42c4073885f10960c34423832d1066012c024913110b5039e029805503aa0a6c608818501560034073894522ea2f8c024822f043230942ea8c2281cf014c02a81d505ba45d41ae8f9b01cd1306029805703aa2ebc02a8b8101562ef408d8155183e1e147fb88ab032e20f214dc6c708660c5c4a4417f80a6015c0ea8baf07a60f0c24f8c1f023e046c2608b9d177a18ec14d81d500a602ac0bf87cd185105fe405831702fd20d68a8804890671854887478587a60f0c34d90f28eef1a6c24f472f8592097a332c6710d5900c63178664805f00bc01887768e5b0b6c7ce81fe8ccb0bb433244af82a211d434241d580aa1cb40ea8023004a311c14e8c7283ab015439680ab001a1cbc02481f7095e0a3c02e87230ea2329c0438c831e1a31cc0e381d48e5f0f9464a472d80f601e471e80ab001a01240fb807b095e0a3c7868df300f6071c01281d50ea21c8c21d822f1d95138e0068048895f015c27184af0242469a2bec57d1a5a04846de457d8232049c6b644af895e46bc08c857c895f12bc31d81150156015c02a8317038606e424984d509b240348008949235515f602b84e380aa138a257c0ab022a005405f805700aa12bc08e84e398a601ec6af44af80aa311c03d8d0c815702ac8d984ae898321ec4c9848712cd12be07a91ae863715e4122907e815f133c61440ab81c60a3c02b805300aa02bc6238b8118a6329c0118093023a0f7c05587330e420172057d1b3235e0c6c071828f00ae014c02a80af00f634346af802301260474055872d0e663c9c3908e49118201741f48ec509aa0524440443b87d60172057c0af00a6015c5d78b9d236646bc18d83d307862fd421d81a51102047c60f8323093d10ee0298c1107b200ac41a805522ea2f8c1fe8057175e024c53691b3235e038c147828707a60f2c45b815900ca230447984c10ee60d2c48f8f2901fa040412480ab184e428c39640af80a6015c5d78b9d236646bc0d980af09aa469c08f8bf508864042057d1b3235e06dc0d981ad00a630441fe805522ea015c5d78b9d063623040ac8865023e307c26c91ab17ea014c4558f711066015c5d7846317c6024c5338a6b01c60a3c1ec88af0746011c44d82db06a61e2c05784210dca0c8c46440af80561ecc3d8872f0f2a1e943d580af0716138c2be84af0876108c3c248af80a6003402688af043246d61d58c22a367014c8d9807f00ee30428d9c05300aa2e047b1c085194d0c6e175805300aa130c18d80fb1ec623048d784cd182246c603b8ca6a35f014c02a8c65177a46b603d8db086370c8418d51a998221f0665380791c790c6e1e983c305d603d48d4849b093e18ec18d869b20021f048d5c05300aa3b3c614807b197946a68d38443064621ea8d3c05300aa3b1460f807b196525d608f8bae90f721ec240848512e921ee43d847f112546963cb87a6a3470dfc1c080d48de31bc479f4fd582be04bc7ea8711001e0eec03751a18692012c02680db204603dc0f582cea33f013406d9038a33b18b47ae519b8592095a8ccc2f5059d465e2248f5f009146560af90a0a327071c7a051918d4218428c7cf5d038516f61e785bca24f15e4893518d8112368a2d6c1cd004108862bc81c70b521d9411045a7808a1edc2d687d3076e169a8c5c03f0099128e1ed84a2a31300e483381a500d943e61248f28a0af43e42104471812e415c2388f690ffb42c422080be8ecb1d943fe5187807e0e728c2c0e3098607028c1c039042e082c497806ca20f0dac4e350d587de43520aec09b02ba043217fc04505fd1f460378f5b02a608f43e845ad881e1edc3d887d30f5612c42568153089601d41d0823d0a1e16b2805c1a9103d11ce1fd83d92122401c883430580ae11cc182900a8fd31fa42c8518187ca009c1c4517f867a095a888c0dd08a90e1e0b5881e85531e5c1c340ef85ae4442073c0ef0552039a8bec173022545ee76f83a51d81115e864829881ab035422b51798f762042805d00b02214536201914ca2ef124c31986a4998b12dc1a686c298f333146378c7709de) (ReplayFast.packedGroup 6 0x2026299880890cb0f8c81f838a90bf1bec7d440bb85d602ea42dc64d1145214e3158f98844b15e41124837a00e0e2a413c3ad0a5210cc2b5480b81a206023fcc1ad229d1e4619e825c8f0b1a8c3a34773927616ca0b0c16106c606fa3a3c46d027a128239cd00708410c0e09290d2821704c4181816102151cd639a804b1ea6013239ac03d00763ca441080508e57058c237813102191bf60a587108de30d2412b42f985f24002332c1692071154e28885528b7700e438890670776468470d45b5874a3d2a2c1c3c700dd145e3a7876089c70e047ff44af86f6117c1ff877a879716dc1e5834d0b0612dc3604483a1d60e2a20cc45f21790f561bc8ff087a70ea478743cb8b760f242da43c380b63ec47ba42a38cda1a120eac61d0cda07062c586828377189414b418983d216843fc417f85c6194a0bcc59d0d5503b606e818281d3032c07440a18efe1da2047c62d2261023630a854d0ca5022e3108296802f0b7c30a866d06ae3f8c3414015802e00541ea83c301162684046899b0b36075418f8bef0dd624fa046c3d507860232045c01507aa0f0c045808d8d32166a045c01507aa0f0c2cd800d1e7e3ea417b804880b7186c14a402f8dfa0bcc79f4017845e00560178015002e24fc0468191033a22ec429805b0115023601791ae8117266c47b83d5079606440d088bb13063f144d485b90b4605fa031cb89178601fc60c401784fe0c7c7dc81d51335005601788dd002e24fc13782db002a22ec7b8819100c60c8c4d2830d06420d4c49188850f0e19b407e877f1025018e0178017127e005445d81911ee2237416d826f121a138c1a9878b0f0e1e243b6877f0f8a018c04589a9011a0a5c30d86211342269417c86f0811b243449f8191011a023c4d286e51335023e36383271f5222144d080a91f561bb44b584931305023604f892300ae0234193888501fa3eac34d8d30811b248c486805700a6269419486210cda12ba045c0631246015c0298671223603f44428327134a188436782970d0a027c23a815080c71dcc18983111352269444286210cd61b3c14b868508ea3eaa00ac02f00ae015400a8923068a05e406884e2802b00bc00b893f002a24347fb84a50f22237416d826f00ae015419684e301a2016c0bc80fb11ee0d3404f81e51352018c3f886c70daa1b3c4d08fa91349018e3c587870eda1d647f78297040a199430d852b0d8e199c4d0401791ba005c7be805700a6015411d827b062e0c2c1af831d11ee2434491888503ca0cd403188bb00ca062407e8c4c80c70b54141805700aa3fd40bc897b018e0344322877510a61cd40ca80a301c9016e02b8055205500be02d898300a603b449f802f0476018c0e781dd0426085448682d301162684376861b0caa3ec414a408b9306199c78a8f6f0d2a25ac7d289a508fe469a017c22704c203b449f805b1306061441b8053011a06ec1908327062224344d2892305060b4c3738621065a19b43f8878b0f0e1e343c4876d0efe1cac3e28295052e204c047808b0d06024c014841f08320284535802e8377023402980ed127e016c4c183d30786015c44281c301f203d41518b9b175a047c609849f0d363cfc60e86ed134102862bb81c720f61642046c05b130606ec13080ed127e016c4c181c1004a023405083270292269476a84830a2e1ce2050c0571ace22140e1811d01ea3452046c02504c224fc4c18185106e015c1f5873901ea145c44287470cfa0c4c1918923121a0cb416983530f161e343b6872b011a028414b8ccf0c3604844d08d0f0d363ea2050c28507d6009402b811d01422abc2bb81c7005e41f23a3c88513060f4c1e18057134a127c2428d61023a343a28bc0e3030a045419083270622069402e890d134a248c7b8871f05a61b9c310866d06a61cc43c587870f121db43bf87c5052e204c79085168e73009400681c3009204540fb84c180ba1c8c3a890f48383260c02b8d371bf60fac26081c30382441c0a081531bea3394386c4611019130602b8d3701c603d4672811d0126008c442843b064e052438f89a51bea1cc423f80ac8547260c0ddc41f133503b602d8053001a06ec45d81ab01d906ee0a9836b00a6005c02a823b22d20c5c18f8361063a07847dc81bb04122944794405b80a6003402d81b701db0124025827f04760dbc18f84491f721e144d0406391ba09bc260405b927e061402b8053133609d402d80ed035a06cc45d8f71110a018c47b827904760774023880b12ae231420e8d3e80c724fc13a805700aa0194031892301fa3144023841d12ad018e49f87730626018c7c68f19106103b649f885305ba016c4cd8275030a014c02a80ed11ee09e40f5823b04b23f7c12a81dd0b3a3dc40dc834b10160d4c19389a90d8e1e1c4d28fef222d03b649f885305ba09d40c2832f06a61e2c3c387890e723fbc3e2806312461ab44d4870d134a1b9433682a3035222ec06480ec8547269449f885305ba061444281b9065244647c4828705d225ac4bd82a30196027c072470d864e3c7c0dc46ad8b461b64338912880c71dcc18989a9104e269202dc93f133609d400688dd09820a04024823d127e06b40d988bb1ee22214113893f05b609d40c283530f161e1c3c487591fde1d1c3e2885b00b6018c07e812112461dcc189830d135226947c6890d0cd61884342406380ae)) (q (ReplayFast.packedGroup 6 0x1c440678f1c816b00e402a80b504ae15dc7d041a3856e40ca05bcffd1f3208540e7852b01c60f6401c805520ce406c0368115078a054c2bb9007013e053405b8f1d131e137475e81c903961ecc3dc85291ff61d2c2c881a309ea279c4fb8a3305b6079c22b8204a00f03ec15a8f0b9e1605f27ccc4152142010c86d80d102fa3164785d0d51c9a33cc1818e4a9ba3022420990c71c36406c0a9823301b6053411e857707b20de476a8dd11a66375c1fb846102361eba06dc3ef01b5376e27b8f5281b73504725873d19e5033e0e290d881670ebc7cc80b30a0e376c50f40b3a0320bd401c805501b60eec1e287111e1602cc06780fa81b74064104803921b6386c06d817d18b2408a7ccc0390826406c1198f38939b022401c804b075e42044e685c3200e3e6480d5007882a394a4e6c039009601242b2908100aa401c8068ffd07b237547a584f70f2e27343da819f0841404686d83bb082a1c4409c89a4a01b104c0bb80412071401e4dc8acb09ee267a7d9cfb30ca53ffe12b806c9dab00b427b8864816b03dc05b80b51cc31c441de81ee934b0f641bc8ed51e9600b427b879710ca1ed42ba89a51cc13b566ec8ddf1a6626942ba8ed49ffb0fdc1fc8e369bb713dc2778dda9fef406c7fa81eb0572087275ec421134a395e2688e5687eb17741fa83f707f2406c79b8ebc9feb436c0be8e1a9fcf3f9c6e14c59807231647f8c135137e1c427f3c0891ca13f168488eec87df0fbc0a787109f7300b48494fb181e2025405f4fab842608241674fa5847a3e0a7d0c1c9205207827cfcf9f17c504de09b81109f3f02245de4f3b9b5a316479d4f9d984e30845d7857512d53e6e06882ce944714445114f7d81e202540704f37847a3c624c1c039027601541bf840f1306406c4dc8815075a3df4728840f203600e41bf8055137220541d68f371efb3df47ccc23d1baa3e367a58f898f361d8c7c1c57720dd3df6044823d0bba0f647be8f1989de3c627bec23d084e360278cc5771e3200044324f719e9600b47b7c4f71ed32afc3cd4f538aea21924c1c23313053cf62ea85c31cc93cee451817c9e6f02246e14f218f36233479a4f199eae3fac86c498f899a263a4a8c3ad12a243c41ce498393062f8a4d2c3f9099a10824c1c9a513053c061a182569b5b00e40ba8f0098b300e48178170934b0dfc6648dad0f3626941d68814934b31648b580011eae1f9c7aa89a521b136b66d68f0f875a3c361bf8cc910293c0681782ce9b5b23347ab8c5981122f02560c40f18b104ee09d8b330c9a192c1d18039073e0e94560808915d52afe46685771e6a1d8c3a890f504ce41ba09dc13b16620e946d68ae901122afa6d6c03900aa16ee1bf89b885ff09042d541d78aea1714882409b81a2026c7b4413b85fe04ec1d1805500723c0480c85bb1b5a012c0fb8215078a10547658ecd1c7a37cc0eb81c500423c74067894c9e030bfc6084173882600e40b944278aee109a769c37921ad36ae44987b0884f3b4c69742ff874a0bfc71980891b55075e01684f7084e1d4c0eb4ed592d61ec26d7c2411b5d3b4e7f5906e9d4f049421c90869c9311b408742ff85fe04ea6d7c9931fd6109a697c4f70b210bfe20783a3008a0e7428d82ff0de3207c378909e934b08f484f498381122f0a09dc3a31a5e0fd42078413082a26946de85bb06f2260c1d38e311d563a9c2eb83e309de4394231845f1ab604ec752498386f238e476f8edb1dc215dc1f189830fce109c1198df893073b8420c898302763b4a4d2c3ab134a022471c4d2f9a5e0e8c6d78dad1b7b305c1d38c029b5f0e8c1d583a5181636b601c8e1b2342406a697c3a31029332602a803913711cee39d8cc9024604a46974cc98e76332466940418082439a698cdf5060637da661cdf513263b5a3fdc045103e05943fd4c598c96193402283a0989b057c08742258af21d7c3d280ff0449092e125816900d9143628680508e7b424439e90788c0b0fec1fc8f00870f427c1258247070e103c022850d075a0e741cd80510c9618143078f2895372d0c21c8a9a97df03d48184aafa1223f944344a6b87f60fdc6d74a6789e6071c23849a98a1a427c1258247103e103c1bf803900aa228c81889b901ee430446288af8c960e82286c2170432427c1258247103e103c1bf9133007201544dc88c50742192c28688ae934b0eac1d28dac934300e44cdc3af0099264e0e390508b030fb42c0498987f6172421049839dc235942bc90be92f70fe44b5c4630ef5259e22f85792179255e230845f1ac52526209803921d1251601c8f3a927f0a3414481109277035c06880bc82e705cc03749238266057c7b4800f00dd247e1098048921b0f9401391631e7923de01c8fe891e7136c0df48dd8bf2181c28448c9925e422a462c64d01ba0b3a460c64b21fd22ee1f686a30292402245bc405209922be01c805522be2082455c7632075228e07890308907034407d4471805a120a096c12d08e1226e0159072912f0f9c830431b87c60c6a00bc6e1002d224e1ee9154911f0fb487d488b87f24492442c02d21050f0e16c83c2811b1b74046442787c63cda1bec37d084d22060158f9e831314b40c4405b85b2016a1cbc403072d1476206851c90f70f948b9487789b245ba439c3e321c521b616c911c80e71054039486987d23f9a083c11f020d) (ReplayFast.packedGroup 6 0x2b045378f2900920bbc8a184c3038604fc68e4a9da15e00e402180731fd2012c54e8f2894e32d545a98a7114373ca481c8048885b010c039841507b20de401c805f226a42848ca823d02a6059450d8b5d16c60fe422f8b2f0bca178c2168b650396012481c89f315ba15cc5134b659e5206b40d586470c921c1c5b5442d8072017c8ca90a102a6286c0b290af008601cc7848b651aea0dc479482cf0e7a01240258d2905d20ebc09f80c5017a3d9c844842d060e14743458328965f2d741ec8b63098a0fe403984210f661e547e28d731b56448c5978d0b20722fba6d5c3d916c60fe45ae84c508421ecc3ca8fc51ae600e4857804300e636ac5608a6f1e52247c02481f71c0e27dc77c4dab8072342c1d78fe89ae700e40218073071e2d3c68f82cf17de3fa4619c21b075d2d8e01c90af008601cc5b18f29059e072c0248e1503ee086c5338f0496bb00e4021807316ba3ca416781cb0092383c0fb821b13ee3c0a5eac1f715ee2bd472c8fab14e6375a5e9c47f22752d666c08b5896b736042138e0c956f36046b94aa39b022d7a539c02d21ed29c66c08efe94af09042bc8a27838e417a50dcab716b626fc39e87e5154527de1ec8a6683df02cc0f783a307560e945368a691846301401c89e7881e0e7440f851b02d205944eed0391e5201424e6c7a50fe507be0f78be28f7346947a544ab87f24422104c15f229d07be0598039215e30942ee81ef0412295c25589dd17de3fa453689cd043642b43dc49cd8bba2f541d789cd213d08260f78c250bba02cc8578039123e072c07a8a6d0412085402683ad13ce29a485649e78faa27761ec8b9d1842307c619909083df02cc0f780f5039608ea0f7cc250bba00e41ec81ef13ba10547ad823d084e2f3a4eec5dd0f73309c3dc8bce895717741da83f91daa2f4a0f7ca69041202cc01c8215009a0eb40a490af039629b4079891f184a17741ec8055215a1f542558f2500da0f141e389dd1e5207bc0e481f313ce130c26c84210f663fec61385751f4210cc2b584eb1e69279e827829f0c6e10b422249dd87b20de41b08343037e313426184211f3a1ec2255c0b3215e072c5368039123e082410a804d029230942ee8055035624bc0d681c918420a7c2b089dd09561a6c38449dd93ce09bc50144ab899630a214fc1e1053e0c8c24e8445070210b4010420994da29a405981cb01e600e448f8c250bba42bc5378459075e27dc0268a1b04123eac497806d13ba0d2c2558a2694df01541bf840f213e207c0b4892f03de07cc42d83a0839700e448f81cb00920dfc2078ac1103e082466481691191247e07c891e94af0f6452b8a7114e629ba619c4c50e712f561ec8bd5185a30cc539cf4b098a0fe439c49f7a15e29cc5d08a71186600ac85689f71869084e01c8bef01ea082410981cb125e207a698c3e307163dac2ca4c598aea10043bd4b0586821b0a566c5c31bb517d6262845f2285119623285f4927715dc25747e18aee164a3a5cef312f635c22d6c79b0ec641ba27ac5750b2504ee09a90b281ef13843f08514816702cc59980b3027603dc27a8b030b5a2c142e1857504663b5456645ad960644d411e82331f1a2b3227ac089158903de0598a550112296a059c0b31c7a02cc09d874b18b203dc11984d30b8a15d476a8df289a70f8c7b88dfc82ef15d42e28ed482eb0dfc1d740f781ee05d40bb893b1b6105de20a90db0086428401c8055029a05dc37e83bd137e13d42699039205913d606b84f50b5905de01c817701e2420249dc0f707de3b1c68683031d8905d689a823d02ea36046db4175a26a08f46d580f70086428420a8175127634c409a80970f1e05c2698cff51fee228a49dd135047a36ac20a90db008642840bb8f3b03ba052c49d417587c63744015823307de34c47b78f4a81ef44d420a90db008642841f18dc501ee08cc0ba8f7115a505d68508175082a436c0218039059e403481640f782ea08f401c8dab1b5a0b3c07b804903ee38ee1f18e3b0bae37e472ec1c7034538ee1f184271e3237e26e8cd811a25371686390a102a60fbc6868d5f0e7a3b126d5cb391b03175c78c4c5981663042519c32103c127de27785c51ea527362eb8f36930713bc1f1802b07161e6c4668f568e973b2c059c13b13063e7c7f380b30e96362a4c7c46111251d2e05985dd04661d2c4c749a59b5610824c7cd7f1b8a1ee62ba8ed48e9708cc2ee80b307b244d411e84271afd13d630585fb0882052c7d844d382fa3fc41674457858a466a128c79b119a163a0e5c04b21020eba0d1c4f708e1036e27b84ef1b0102de39c8f4a816702244e680b30b8602dc06d80f701e22bc472984152142010c0b88ff481b702244e680b30b8602dc06d4177882a42840218c591fe9036e72984152142436c0688f0a816f02cc2e189cd01120f641bc8413218e05dc020901b047a08cc05b814d01ee2bc416782510aee377c71d8d4b1cba071c1fb80cf88c2417a05bc4131c36054c86380da816b1ad426987068167273404483d906f202cc6e88ffd016a404405b80cf1d7a1ecc3d887951e9637646eb8ddf08be224a067d0d5134902de01c8055226a4284068817d200e04d404b80f71cc102d601c8f99016a0b1416480d11ffd02d67fe8f99042a0f6401c8055016e08f40d180fb029a3af43d98ffb0ebe02d486d83bb078a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f948294af1965613dc013912315e22ca2595c22718e516567aa904088fb1e6c3c9879d119a1dec392859508fa0172594cf4b16071e6c3a8876315ff15dc83790f5047a07dc80a4afd8aea170c2c94afb8aea170c2c84af9994e2bc61d28ca095630eec25f4a99875a462a539c0f51eed162627b8f4b0f361d443b181c99f4a0a040fb90f4828f009c0948439112e21a400dc3b70e423d3438f879707c61622000c1471ca2051c00083e51c7a006c6ea84f7007207241d183ab074a393c719840f22460e74729850f0b860fec2ba85910fce1eb485a85a8839313dc01c802712ce3d2c729879b082a1d8c54c401b828e38f400d83a3075629cc727401b828e00040e48cf3155e392c5588af315e238f41f2802706f242bc5518e4d1ca615d44b381ef053e13ac7278d41042a08242368133189a006c18681e095632ac471e41c98392051c71e8001156302146c549c3903e059453749678b863d4a48fc57703dd072607a81ca828f051c0e48eca84273df4229842902823ec20e4cab1215e051c00083e5004e3b1c0e482131a1a247c4b384151e4a054c0af88291abd259e6f98daf1d99247e5988b3303962a8c0798ecd14de15d42e28ea310ca0e9c1d18a731d91084e5988b330072084c7f483a312cd07260a38ab1215e3b1c5988b33000200e41f2802706f213ac27784f71d9237cc7958aa304260e8c7668d0d0aea2abc76281c91e4a0eec1e389c3086a0a7c6af8133189a0c4c250429f823a42fc8a341c98072247c840821500aa06940d6892f03920a7a57bcd131aca20a476d4a6f8072247c857837f158233245374add9bf2448c6f64ab789ee35f24e1c215004e46043cd879921021d8c39980e31e8200140e289c29563051c0008aa9810636c2551c039123e42b254ecef909e6381a54ccfa51eb525ae0998e4882d705ac6fb815f07fe25ac69b4a8f826611b4626489b91363b82539c0391e551ee66fe87b91a6d263e27b84ef1bf125ee7c18ce491370e9c75648158c62142a3f0cfc90d55134e1fd87e087ab2be45548829151d07be2ea83d4828f021c00040b382a62032000c1ef1c7a07bc05984d31faa357c0008ecb215e08cc0a340018166134c0218073082a00041d181ef0072428402580f9034a1c444df8b3311911f26230889a8f8f0114207839d213e07cc3784389886a21ca000c1ef016600041c484d31faa359c69f8d690aea171476a82331a6d0e2600081ef01660e247ea8d671a7e0f8c1198f711a6d0e2600081ef01662eb40ebc41502ef057c79241478f8e118c76340018166134c0f781470f92000440f8815214205dc2308967071100063e480b309a6051c0f7815302d620544bd81d7000205da3e3c3e31be63b1c3e38ecc92f707bc71e815303de02cc26981470f9220540b4897b0e7a059420a901b047a00e402183e3028a1c444df898f17de07dc72e8ad5143638ea4c7ca99143637424bdc3e31ee237d24b3c3e31ee237ca40ac23309a51f260f78eca8f7315d485f46bb89aa119c35d44d383de30421c4c3e306f2374c7238e311e9631643c941779bea3b5c0bb8e3e83af0f8c1bc8e411ba6391c20287b8800311841f1837909a615d42e28ed51bee101420c824103ae1e4c3d7905f090e00041c447c7880a3b4a2d8c03900d90e562d8856a83df02cc0f78395074a42bc3e483a31faa051c4b3805500723fa43e3837f137220523e3c3d906f23acc7588eb91aba3424262898f0f8e0ed24b3c3a31d6e2d3440a4743876a1d0c83c47e18aea16a23e4c3a5074600e4850804b01f2069438889bf215a205459447b988c615d43dc4605898a17d684887c9076911c60a9881e87eb15dc43243b588c210e408f848a872b02cc0f783b508e242bc02f8fd5072a392c72683f50b86394a1fac3d906f212ac3d88d41131e394a1cacfd5072a42bc2ee85f51dea35bc1fd824108c20fd21cacfd500be1f841bc83d90bba2d14857860500723bbc5a18d6d0aea118c6d7824112f6437482f8e010f621e843f980030396247c210904501e629bc25483951d611f8602f90af1dd511c61da8e5100be42bc7768ef3098a0fe41ec84710842174477d447187b20de43d889671df50ed61ec83b50fc211c23f2c23d1f191f860398043007242840b287e100be29cc2fa85d508be0fe489a823d082a0f641bc857711161dec3b187931f06424454e8cf30fca2fbc1e089bf13e640e254ecafd15fe33dc1098e0494e72bdc57a8f2914362f5402447e1a15e00e457d8af91e52286c0e580491cbe37640fb8a7288e3010c0398b03160200e48508f2902ca072c0248a1b1bba07dc5338e62885b13cc23843b5876a10b21fac5770bba0f641bc90dd0ef6417c3d987e70f2600042108bd30fc10ed62ee804300e600e402f90a102ca0ed42fa83f5168a2d0c50d45f587f20f641bc85f494e3450425543f5a26a08f402f83f51b022d5a1fac05f226a08f45ac804300e63ca40e585dd07b22d6a1dad0a102ca44d411e8039215e010c0398a7107ee0ed48918b2d1656286a1dac5dd076a3b54857803907ea2a8c5608a6f123e36047094a7180e6010c01c90af00be44d411e90a102ca29c40a9919507b20de454e8b47143626fc558871108c204543d74a9d80e6010c01c90af00be44d411e90a102ca29c40a991950bba0f641bc8aa3156e1cf42308a9d075e) (ReplayFast.packedGroup 6 0x2fbc3ec8aaf1a421a0401383e506f215d42e084f5136a1f9c3f5877b0f2e11ec866440d89ee34c210bc21708130e8c4a2800c87733b341d28eb8871b3b1c1d28eb2842f089c10b42238072092c4608f29048e414c0d5806c842f0034899800d215e0e1c3ec82171c123bd411185d91d99088e7a587970f6a0f940a38ecc842f003485787d9004e0f9423e85c109ee380c10b81471be5085e354802708fa13dc2e08575001a00e41f283790f661edc3d8871d1ff61e543d287d3217e017427a90cd08ba16ac08a867d086a08f480d806d0776057c2508d3882bb16246fe4147899610820a1c4f709de3862085c3e510d23f9444040698ed63f4a033c4f709de385a00dc7630ea213dc0e44011880a0ee2006c143003601a400683a300ce3cbc80180110076088a00dc14300360e344c78df31d9e042c2e98ec88217009c1f2840903ee13040068409042e01a4596840d074600fc1ce851f0c960e6c7f48115166234340a3811d1d8a357c236815d1042042c0b084d510b510260068b2d0746462a085cb311a1a0b3c08e810b1abd0e360a18069001a0e8c403801101e603e4111c21920922ccc59882cf208e2cac41141d982920ca20a1c00d07562a6c006806900f6448c57c40678746019c5964069844e050c766837907ca009c00d814303b201a42ba801b07ca329c11185910b823b3a111c5950fcd01a62ba8c711bfe10242e082450b221f9c3f787271eaa1eb43bd872521b2088c45b805d00060bec07f8df7022a01a469b8153225907660a184f71be5050e20c800d0756009c1f281d906d60e3457d87e70fd63d543a7807b02850e362c2807b18f1076600683a3004e0f9457f84f715f61fac3f7874f0f2e1c941c6805d00f6071c25a81d90152311a57fc07b18e52b762df85c11dc52a6e03d8cb6883301ec65d43f384222a621cfc03f073d0ee6340857507ca0de4263845f08320ee43f3838507e50036113800c923708f48ab458da0da42421f9c5750b821632006c01b001a0fcc03d836b104e246c01383e507161e6c3b18751039237fa48dc02707ca209c1c5879b119a246c01383e507161e6c3b1875106d625ee0e48e0492d70e2c3cd88cd08fa3b8448dc5d31e69209e27b84ef1c090fce00685850036009c1f28c7907161e6c46687510ec60dac1f9449198a2047462243f39e6a050c2e981c918f5050e0e48c7680b333ac5578e10801b089c248801b00b2003403d8dff0b5e3ba43cd8763208101660068491044e006c10c836b00b203d40a081b903860124821800f007a00ec3c780bd21620a1c0a184db088205b430182ce80b30f94013807b0b5e1e6c4668059160617042ba847d0b2613dc3408df480b3009c1f2879d0e4a01743cd876306d601ec829823d12f604747c187930e4e1e6c3b18dfd1a6e15dc11190d908120bec001806902a625aa006c491044e006c2c28059104e050c1f9800c904f0864824807b0a560dac140823d049216bc3cd87930ec61c9c4bd882722ae054c48d8aaf1f0637d248dc149037203cc07c8b3316620b3a413cf8315b916be7a58df2896b03d4403425189ee09447a544918036009c1138cbd194e31cc2ec842b89ee0fd20a1c0f5043201240078143017a02fc01d836b220e0c3414081b909aa124409b834903050f5e3c79046801b050410c80f5009200f4009800d001e201c05f80bd21621104219860b08560dac2858281038606e42b5882709b612d42d783d68a8b0174802842089eb170427a449d8c12111223ec5c11ea5082e842839680cf00fc797401b80ce2a6c57f847d075613bc1b983a3168a2cb46f98b31166600fc7f48d0d0036082c07980f9093a448441086b7069a3b340df85750b7e246a24ec4ef1be6006c6868b331662161428383730502151411e8b2b1eba3b345a186290aea16fc48d849c8037343401383e506f2135c26c8ec71d8a2cbc2038869025210e400d420b80a2085c105803f06e6009c1f281c320b2448408a8b4700ba3b3439185750b7e23347a84b53965a0e9475a447d80f63b2200dc01b08f92d3627b8e04968f0d3420686b50736037422a860f11892d161d1820f009a00fc03d8b2d9d920e9c751491b822a246a57fca9b00ce32dc1d58ca6950b191c324870680cf2a6c1138a85004e0f941bc807b131e0e2c57f84d709b23b143cd87630aee11f403384071f0637da57fc02707ca263c1c5879d0e4a017408a8373038603d457f8ec516532abc6864aff804e0f944c7838b0f3a1c9402e811516512a1601383e50b0a089c54d8c7907161e74392837300ba045457f8a81150a2cb426c8ca9155e04846228c5101ea025c085909920b52cb608a81c301ea31145578b2919512bfe01383e50b0a2a6c63c838b0f361d8c3a8891f15fe31da594c69b09392bc659481c2893b2bc424e4b2ba0923e42594c0d1037d2bc68ce870895370dcc113821920a608f45788b291be62a6c59583a300a203d45a18f8916592d0e27b802707ca0de4766857508122cbc3cd847d0ec6330a597c8731d8a10e46864b2b8fca37ca581ced7155e345a54dcdf309ee0dcc10c9053004e41241248b031e9621cc1d1843500a221dc07980f501f22a6c59982ce9653329c578c07b04320f9459584f715e22ca41d18051197603d42ba85c3188e16440a387eb19661e5c596c38910ed2ca659587e586e6)) (q (ReplayFast.packedGroup 6 0x30941ce85c31f06143c3b284d28aa7104c80d823d1f1a3092291cba317661cf4617451789e6154a21fc02d219e264a20ccdbd074a0eac605439b979a0e945e54225965a0eac5a940a187b20f84609409b8e8241ba035c3fb07f230d2001c06b01362fbc4d4856f0005026e04d822f0832028421f409b80d605241b5822f0072092c8578003083202841f2913301360ebc560840f103e427c4918165047a091c53785230a2e3ca477d83fb0449026e1178419014244cc1cd809b1df50e6e11784190735026e2c8806b06d608bc01c824b083202840af80590412026c036828d048e2d3c50d459180d642bc1178419014235c468f83e5004e0de408e805d0e3615e43a5422581420f940138379038616442618d71044a1ecc21085cd1df9089638e805d023a33a40e382248b5b177c0a3405982be0162291c60f0a4645822cac03900da06ac140459186e613640e145899146430a2b7c219075d01ae20c822f014201ac0508dc28a8b0db4140406b810a3b2a001c9450006406413c913303ee00e47f490af216e10641f2802706f201b40af806b0ade15148c1456f82be0f94013837914ce2a345708aa7096a2b6a035c03900da057c857913300d6460c5b08ab516d212d4550454594ce2a2c56f8ad9096a2a92035cab3153e2d9c25a8b5e8007000c13c8003047a251485b8419014244cc035822f0a8913062608fb88a2f3b946fd84c10add000e117909f128a42dc20c80a107ca44cc6e185890a2e01ac0fb80851dca37ec7558edf000637ec2168ede8007000c442458987ca009c091805d0e3e1e5c042856f9bf63ee476f45459b8615140428d148a8b0f94013812300ba1c8c3b18efb1326381a28bcd15010a337a25ac579053d106620c83a3216e0f940139133096a14ac1d58517047a2cb46f98db11d9a26a44c98d0d024622aa28bc4b5075614ac84f8b2c896b10641d190b707ca009c89984b516a6427c4d4823d0a2e02146e045179a2636dc6fc8ee10246017479689928a1b1a448c844f582260c44086409b827a026a25ac3a31289106600683a3083214ac1d584b4883308bc20c83871d6d10661d1841922f511ee19080c0887f347c5578eec881300cc44243f5a1221e647a6873308721cf404983b502a6461405643d19eaa41ba1dcc07b00ee336a1cdc0a11d9500be7d4802f038502661f6843f09421a3404c4223845e07ba10bc59b07a212820f7c1ef014201ec76541ef814232e20e5c3ad0735072634c87028123024408241198c061102033c24900cd0286113802707ca07240f7838b0f3a1c9402e8123023202840e541ef89ee072e6f980850393089c0e59133001a0f940138217156e0e2c3cd87510ec635f46dc847d03de072210bc1cb2266003401382171e9613dc3cd89670ea21d8c2bb81c910ca0db42ec8dcc842f00346bf41ef86da36ea0e5c1cb00ee3d8c0e5c1cb001a46b20e5c00d18c902861c5879b0ec61d447c68577038e43d46988f45226e188416a82970cda0cd4050881282bb17fc80041438c96191c2b7406b93522682033c24d059d004679f90010c5a1282006c00d00ce00441d1841907722cb2033c4090021006e27b8f830a2e43d2008c00d0072006c033909f0022083c4cd4011801a006c899802700220dcc2ca815d0aee16240f78e168023003401c806700da057c0a9801b226642bc008802707ca050c035859107162db47838d770f26460c2318f2717de323c6954067803600340e5800d047a006c899801104460dcc033815d8036003489980270b2a0572033c00d2266006c11e802707ca1654033838b0f361d8c48f82168447009c1f2814307161e6c3b187a50e9e13d20b5c37320a5006e00d836b20a501ae5a08ae3159a2dba00dc227001a0044123823d070e00e41259133215e009c1f283790b5a0dcc2bb8589003616bc6f68df715a62b543c98f2902d61ee402cc1310371006e013800d0022091c857913304322fbc11e85ad06e6162401c824b00b2191c32e806b15be006c79483f480d7004400690af226608645f7823d048e16b401c824b06e6009c2c480590cba191c2bb83870fb20f941bc85c312ce13ac23d806b0a1a2b5c111450d86e641640dc84c3022a151223dd0af1e4a232423d815f154a0a7c54540598a1a423c26c80588b5b1eb42bb87ef0b5a3d2a3f7ce1d0b8637fa3d6c0270aee219427b8e0a8f4b3e0c70e401b804e0f9408a81490282017402c801b0e451d7684791211e2a17e436244f589ea38623a7c57509de16fc43245958aea004401383e50b220dcc413838b10ca1e6c2df87510ec625ea2c8c5750286259c56e88648a1b009c1f285c307f6259c275856b0a1e134c3f987d31ff61edc57e84210cfa130c38444f59e9613063ae899287eb24bc0dc42179f06385a008c011001a085c1fa83a3096b2cb420cc039049644cc2078ac1213e14341ce82470a463ca21fac2170022003489981cb004e0f944c7896a842f1764008800d0b0a0ee410b913307ea0ebc85b850700ce287a1fac00d226617640088027103e0594537806707e90ee61d183ab16a62d2c5a4840f0a1a03e43fd42178022003410b81cba16e072c1d780f314dd085e0088575004e11f40f78b4c8023106410b800d096a0044006838722660ee225ac387215e0e3223dcad915b6232220cc217001a42bc89983870432) (ReplayFast.packedGroup 6 0x181e303850a89d315747d1445989d20e662ce8a4481bf216c010839901be1162417c5a309d31aac2f68801105d07c60f884e9039915262a481d31c091d4e87a87531e692a2e47b8bef186642b2055c03301552a262da85772349068e1f181a2950f1f8c3ff4a7b944a17b20eac6e506aa3f8c0ea426583ca0994102435d8a7e44ba1acc28705d20b3a152c35d054a0d6253bc61b1f9a3dd2523c3551f7a3dd249fc945148e24fc507474387c21d0a4a2c6a7128921ee1f6887a876b0f841da4a7587ba2bea2fac3e10be929662ee8f3c89570f6c2554017865a005a529c37b214d1f261f087c8949f025c75f42998c4e0a62036c3d900d912d61ef84b48d7705b435d443180763df2046c2e30119036606c8430949b13fc5614a4b848e2cea3e8c4050fa1074601481d080e30a14038473f80561cfa2d3c4050b4d160e01c815f0b06429225ec50f08961ad425e841120b9254601f8950947b0dec62c4a11842a2a62506c1fb07c2299a504c3c90b350fd601583f493c70a1c174892e837303d40a081b8937f26fc74c8ea10bc238aa4dfc9bf1c52174c71749bf8bb6175c74e49b5886602f24d4c2d50f5926863188faf0a15264e007804c931f01e467a497b8e6a095a4b5c8271539259e49f8a47129324fc4a4494592ce291c49f894492cf1b4436c86cb142125263728a4c927f1bac36a893e928b1b443648a0c927f1b8452548ab9c46392c21c8cf291472fc40198b7a9137457427784f317ad221603c8c9891030f84753487b8d2e42aa432c163229d204e26b8f608ff707c427485248feb000c11147ef8a9a3dd23f4c2f30c561bfc80047b98dc20f0a3d6c2952192080a14cc2d7014e0a6208cc5f702311e963d287ad140a1b6451e47ad8dae1bbc50947a58dd61ba43688a0881a70344069806e8e971d2c77884c51d9d1e8e71e8be30e9f01ec641474b898e132c76247419dee3b1c2678eea8e6b3d6c1a4806e8e3b18b4800469d89fe2c2a123c71d00f62a1c001824700720afc15e8cc904ae0f561e28f5a848f000c38e808709fe00e412390af0d3a0f6420a8f2502a60a1c14683d501ea1cce0a080bc8e3b29a427f871d01020fc41168b008e3b13fc1f8869d0c0a2a2234ec4ff163a1a74572808707e2297234ec23100062974348c07b14f51a360fd8a668c1f15fc1f6910a8c0b000c0004603825e1c42123c289051a091a27fc60309fe02240438a528c0713fc130808901022aec53a8239000116fe2cc850a89ff180c2df807f09fe01ec1168a528c07000c27f45bf89fe29d4042822d149d16ee029828a8b5f0e940f745a987da1a72145c37f05160a348354595827a165227fcab909fe021452c44ff95ca08e400084fe8b2b11b449f44ff94ee01fc55c44b587d20f9473b44a38e121c1432e86b9059d11f631c8610882704945fb43eba1920a521c3c3e307d5092e28084fe81430f94050421387b6128c3d984aa826f025c09b40ab87ce02aa09ac2e303fd000e09a8002808315d420085a90fe61fd43af87a3213a4362001c73300062c3c02090bb0072092c23e8f28829b14ac1d74041808204d60018b10819f15dc27885d50fd2108204dc4631052323c1d8809a8083010489980031d150106001803900aa010406785bb160d033e001805500722b3c1bd8401042626e44df83c5203608f42bc81c7070e29740a682310e222c4c58e813507ce033c5554387847a2b3c01289930ec61c8c143828d161645c402e8085022a3d1c55d421380062b3c5498213045a2972109c003161600e48b88213162a43f40428aba84270dec144828d000600e41098aab010a2aec123c15f00de0f1c0894213805212d2020c22d008101b61ee83db1d2101060368603008226a401c824b17de412c410909b04250106209804112920ad4860406d80721ccc125806d0b2a16bc024406d80da000c67f406d8e8216fc399824700da0f7c302406d8b7e181401c8733215e000c1c3909f00da054c0af8e6f105235321c3c733070e183c40f83af0e69183e11e90af0006054c0af80290e3a1a42123c003048e427c73442478072092c1238f2904f201222dfc5bf0e810fae1f583dd17e516fe1c3838f075e1a344f1860f0b0a16fc2788507143d1cd601c824b0e691a361c380030e962fec00183871cf60f7c39990af0d1a340c74a8e711aae207c0a988288e970e3c01c873304960e1c1d787348e83000c6f24733845a180a302c00317e916be794824723110e1e116800317ea183c1f586030aea000c2d7868d19fe42bc1c3803900063a14302823d00da054c38ec8291aa11a466aa8993023a22aa302cd51023a0a7c02e837b0e461d8c302468d86d600e4125815f227e0162301c00317ea180c00180851b35183e001822f1d1118164c98de08c07000c73a45af8b5e2e5c0148bc88b5f00940118ce28b2b09e48c1447d841e42ec1238594800708b423e8003044e2f3a2c8c3d90c09154e44d83a507563b0a269c413008111f6116847d2266000c613447d845e21ec269847d0b22000c016856f0e9e305a23ec553000616443f284f7005a15bc23e8c1c8b2308bc0018c24803700b400d456f805a2b322a9c22f0006134c2a9856f09a7000c608822f000600e41d28c05081e427c11e84d28adf000c608822f000644cc0358bbd1842309426685c3016d134e1d183a5180a))) (q (q (ReplayFast.packedGroup 6 0x1ff61c0801d01ea1ff2254c4a911312f4e74681ef1851206606582e5103219520e5c03f03952b666098bbf15b202240018be497632eb45cd811f18252e962ec85cd1ccd2e4602b846d0b512e2e26a8a72828f0fe40a345ad87f216b25b8c5df1ca929de53b8fd71a012dbe7168b45847e3272417c2c30a4a1dca115c5090456141217ac2f51689049e53b812717c90cee19d826d105d2db616c8a8c8317029c5ac4069852e062c0344b6b85be2a347de8b5c9067240437088fe855b18544198655055a3eda5b4cfb3040d1e9e728800319710aa615487a696cf3fe415242e181920cc43ba420385c2080c864829884fb0cf413e8374900b0b5c051862110092d96179900088530a542148f1296c7162c2f74b618dca09c41aa40ef819603ba4d2c19905490fee1fd89a496bf09a4197835a96bb0cbc1aa4b5b8eae1dac02d4a8785be0d6c7de8a8c908f16840c48a870bd91d167e3808c8257211c09587450f0527de669811d176125d64ba811d13ed195e7db865696b30b5c0454b57890e334a5aac0a9014a211208bcfd1023a2ee408b8ba896a7028c0454b4f8c9607cc1674b4d8b6607cc2dc47fb8ff614941c18020969715fc2d9474b81a21d2a4f7ce9113de379a48fc02d123d2d2601690f4968f08fc7144b4583d62cc25a1ca35146e1b84501477789b21dda447c88f10f52d06316918e823b2d0408e8d5e9683047459d807b0006314a59dc11d010e3502447c24b111d19960b2866494ef04a408e8d61010e350c001807b18a91fce3f988b68a2f07ec28b49f79a360484668429781520a5a449c2b5057206a4084817c88f711ec05f4761802601323a6c2d914ed1a7e31984408d1f1a3c34f84e28cdf13cc87a44b989724442289c307065111e62ba847889f30f6c262845f20ad129e237810c88ef00fc1d6804e88cb1bdc35f43018cda0c021e8cfed18b9037e02980de87630ec41e8874c887f07ec1d589f6808314441208040884b0e941ec83fb0ba200b41bc8241232615e41108a57087e1d843b1875f0a2613e43cb87b70fe644ec21085ab084a11dc253866f08c911e61fd85c308f2224a4ead1a100dd27460008886939f273c139826f13a9273e4e88275139d2cde14183311e662cba1a2c34501a212dc0d6908d0086060239bc7371fc12cce179866086930d2483b4b3186923e6a597c62105292c4e31682f893bb18bc1768f8488531f3c3b740eb8196108c05384511ef203aa01ec42921dd00ee589803d00762772589c04b009a08347944b0387fa0fec5c5481386e6204a57ac24716152bb62498440953f0f9453346918d222b2a534c3a5153d1a4650a8aed14d21a44006824716611a4650a80030d222c2a576c22d14292b2e27f8b30851b0a3422f8b36942b2854565823316052ba62c2823a942b2c0c5728aed005a16ec57484ff048e0e9402f857709ee2bd46988681028a19f45898e5492cf25144b38a14965b06bc03743d380660f4a3d6c1e70f592cae288895a962b0c9c0e14b03a2d22bb4123858516052c4e144828706de0ca2583c08314c529768b38a5d010e181458540ab86f6100c0554b0380022b92146c289051a1174230917d155929763028a5c897712ec1a680dd0d82182422d4103820644da580c5b70d7d2b0e6c78ac31b192bfe03f8b7895fb0e041de849f088d0ee657e8b910772310257ecafd16e201fc5cd4afd87720214622413788de04da57dccb1171a02146354ae380ca3192570c1e704091cee1a086c088270d0437b83748247048c5dc8413172d046e39d811b17622e7c08b8bbe95bf2ea45fb811f172d046e08d8ba51721046e092811b171d049e08f8ba68247049c68081231b39049e093812919b12b760438e7c958b3644721808517d1295652a8ac5010602145774aaf84462aba56dc0790921299620c8bfa94ab295452d808914c92b665df8c1300fe2e0a56bc0870f4525d65ce8975183d221e042808700f63172180c337060100564438015004116f61e285bc95ab168c8944ad38a9a05fa566cc65190602246534ac3899213146c44abb9b1a36cc0408c66954b2a946094ab984aa40f412b474b83560cfc0be47418e961d0255bc7e30a292ad644d8bfa9567191c324870093e306ac24149eb89d627c44f54aaf955e317c0428c92955f01dc7ec4a4397722fcc03f8b7a9483306403f8b8893e3151c29f88e293d723944db8543134527a64f489f1148627ac5204aa7890e12144b44aa597ca02045c1498f931e3122411c8231543459404390d090472f74710807b18f9147e28f8e2d0b86388228fc5dd0b8a39fa0fac1f51046147c4cd49a587ba269254ec45f098a2a72096c0f502592a7e22f84c507c210e484887930f321e5c2578f4d0f6a12242c384aa953b04a41ef8023074a10e48a2465f8cbe3d64314859a9537105401c80430096013439a80d323312a3630b853f0ca509760f5825c8cef015420a8f4887eb047c1fa40d7913e0d340bd81810cee035c0884a3f8c363dd4862881093df13dc2788e8e8c172a346d044e789ce073206dc0db151a3722206c3e31e9610343cc83b71fb91036016840c8c0f17e430345fb8c1617ec22049ed81a212dc0be49eb8a7227b24f4c9e9147e27ac29789ee947f151c29e8a3e94f729ec32949e98a9a14d429f89e8951b2a346c184f31b452a3627784f11af5) (ReplayFast.packedGroup 6 0x388a157c9350ac231ea135cc7b0ac225720ddc22f0376388a12dc3471f8107ce16189c10dda26520ddc26f01ff1ca407f86471e7e0acc34740ff84b61ca413581f30b8e161457d838307020dfc15780ff1e2e0d2c2b58569221a0c8c25281bb05be1bb4375898d1e3e12cc461897d019a113c3b3897083770e044d189b7135e245437784e105a618944c884fb0fba1c5c0dd809f0a2a25cc3198493088d1456053804710b903fe57d825b01fe330a157c25b01fe2bec661872903e616141c086490ce62bd47e7427d872239aa12dc0ff11ae1ca457d894704b609f4647425b81fe1ca446b8323120e16644a08625128e09ac2e3858515f60e0c1bf8f170696250c12d910d09c2167427d87d70fbe145415382af159e09f44a54acf894a0e04374893d096624e422789370ecf18cc576472981fe07cc57d87670e5231ea53ec9c50d9e27023b3c0ff16362bea135c0ff15f61d9c46b826b11ce1b94471426b95f608bc07f876711ae29f432388d10c52238c36c826b11d22b946984a7d91ae239437588e290df323c4a348338daa26f23b3c0ff03e62bec3b388ef10de1ca4419486f95f621bc4818649079e0f1434782bd04b623f42db86eb0aba23fa437c6d911f91d9e07f822f15f60f3c1e2876710de340c323868f0b722b941208b2090df16143248b448ecf03fc0f9822f15f6004c1e28d290e52100403a876710de270437686d5132a33144e4486f95f60b0c37086cf198a27123b3cafb129e252c36486df12a6331449e4729879e0ef42b1859a88032dbc122824118f90f56712823f192d09f617b8f3e84ef23bc13a88fc81ff07cc58c831f069e08bc57d83cd06ee00741bf823504720c74185811114fa0f545678dcf1bc234d45e4827d1a5237ac2e782410af2100413b88ed10de1d9c07f8de307be1dea1eaca7d003a07cc58c831f06160f3418e8111045e0dfc64c8ae51c3e34ec0e3827d1a5238b439483d518f91ca620085790066091439488ed01fa21ba13ec2ef067a07ac13e8255215a4082694c3cf077a0f142db85590b35326653e81f316320c7c18582ef045e2bec1e783cd077a0e0464c8375057a0d0433d8fcf0b3532661e783bd00260f141b08c990b36158c2ac8ce30b6e06bc0f58ab899330d841e783bd20420f54694859b0ac6345a53ec239045e0f1432582c7059619245738b4b04ae297c1ea807914f92d1657a868e96330c7c57d88e7079e0ef4471859b0dba1b8c47287e911b507ce57d81f316322d141a782f305de2d1e4428b4711cd2d1657d8c7b1aa22c6e47188d70dca239a58cc5c716322c6c347488591c60bbc4a345bd8dbe24f2161c6e10dce26420f9c5c716322c6c34781f30b8e08bc7148afb079e0ef4330859b19c631ec44282c3160216f2442c5c7045e38a400983c506ea06bc11c806f11090f5600983d4910b22145fd45bd91c2004c1e2833d06820cfc46888e90b7a01d42d28b44968f1b7447241f387060dfc7d1852503e623442e3822f00260f145a38f5b1931350e1c1837f12863e8c46b4bd387060dfc4cc8fa311bd20be25984528bbf26bc29f89988b8f08bc57d85df0b8d197e1e78383078a0dfc41745c795f614ac2e3865f045e0e0c009837f135a3e8c29282bf056e0b0c33089eb1a86251c1ba868f19c623760db80488cbf197c6aa8d4d15f608bc46e85df8bc2177c7104b0183be087246ecafb0a56171c32f8d550a7a143c117899f136e251c17788dd161e1a3a46ecafb079e0f144dd81df0d92237410e89bd058607ac58045c7879e0f144f985c68a7b2f4c29e89b69aab14ac3308d5105e6251c29c88d68cbf14ac1e783bd0cbe3552299c52d0a66238a6aacd431a9b14bc29689b69a870d3c57d8d431a99354617b86609a9b31ec2cc89a29a870d3c57d864f0dd631ec2cc899e9a731924698c67309c52cbe1698b2e9a572f745738e21104602148568d849a5309045b74833906623ba690c62b0a11171e1bf83830a422c2458d8b230a22171c4d64d1f936e26b429ec53d11c5347674d82451931345e47e88ff0dba2402330c3cf077a3e3c330862b0b35342e15985ff0cc134261d7895c9a07323c4de89b70daa251a63dcc7b137626dc370894699d7004c1e2827b1eb5338e6698991132a1b744c64cdf912a223436e889099a7334c4dd86e91381334e37186df136d33464aa89610dc62572661cc8f137a1b544db4c8f991e1b6437589c4993b327436c86e5139132764de86cf1375323e4a986d1129531ee63d894f0dba252a63dc6eb0dca270263bc6eb1321319e63386dd0dca22440da894a98cf22544e081b50dd6253a62ac2ef04f91d1e1de8383070214343a34c1d864e0f3c1de801f0abe155c51988a697a714d429c88e4978b07b42944afb98aa2f4c60e8c6715f6000c72a8089010e2f12633c07b00fe2f1260ecc5517a630746dd808300ee39540018afa98ab08b462a823917a636ec6338e55000201f465840b9892a02e42214c6b933e237c2a689a298cf3a0462acc55045a395262acbd304c202246d3823918a931661de831d0e2131560008c41810231925e9cc411caa08bc5eb8bd296d30b8c5b44c338c7611125e9cc55188239547678c3317a5315662080031ca92f6e7c68bda989b09e42db4c4198822f5c6144c41810e3b3a619c37f1d1a0e9475d4bd7877a45225eac013232d)) (q (ReplayFast.packedGroup 6 0x152413e45fd937a1b6c4c645498c8e12341c183810a1a0acc79f44ed87060e04286427d8bfa13ac14d807515f613b448b868704fa15241bf88e703a613ac1c18c9d137615b41388f170502373a13ec62505360b4c2468475088e2bec4df849512ee327456f8981084610f43df871704fa0be47f08860937f2bec412c9950dde26ea343c6870892239a343c29b05a603fc57d81d31bd21a1c702855b137626c413885c11ef51a1e57d85d3137513b62fe829b091a111c07f8afb09da1a1a40ac1f70ec113b630e86e70dca3274489898d15be0a0c0e9849512fa37a45688b2f12e2108c33f81490ed21dbc38c8d7b0eb613b41a882008d0f17f430e829b15f61b9c372848d08ea111c1bf8c9d122626344718adf092a25f44b88423087a1efc38b911510b23d7c5768e6a8bfb0a6c246844700ea03fc57d868718f614542fe46878706125c3438815130a1bb44d146878a2a2614377899e8bfb269c372899e855f004c82a429b80ea03fc57d838305360abc28585150c6231ea157c07512820a6c223807501fe2bec1bf8947064e253c63d858b1ce637a457e807515f62c642fe429b888e0c9c03a82af1282253c07f8afb06fe251c63d86e30d96162c49e89531ce62b7c49c829b08662a8214dc01f05350abe0e7848d08ea111c03a832706420c4411381df129e241c48e88d70c4219b416a82950e2e2094343807501fe2bec1bf8947137e176c15784fb1c3d12362238075091a27bc193894e93df01d407f8afb15ca2b74283894113de1a047444add95f603fc5728af515c601d456e851512822c6457ec8d703a62bf258cc55d0ace251c4a189350dc61b2c1c8893d12a62b7c49c4afd8642241a572cafb0cfa01d463d8afb01fe2b8c33e8075128e1b8c365893d12a62b7c49c843300ea251c07f8aa1044e26fa550cafb003e2a8415789350ace0782550c01f09f60e440f0855d1285123622380ff15f6004c1e2848d0dca1b9c1908add15ca08cc1138f8106a2444c4c681a900de2a82572cafb01fe2bd457186e70dca19f41c1837f0a2a32744c6899f12262b7c4be81d311c61124576895d1f462b9257acde90d02379a576c4490aba2574572c39113592b8e1bf8e730d0239b256fc38106fe20ba56ecafb0cfa290a246c447064e123453b4a938c72142a53bcafb148701d463d47ed81a212dc0c0448d888e12341908211122e1fb417b900104fb0074316897704fa218423d8a4284fb0bdc1c0837f0cce0354224855d1302258413e89b08fdb245c07f8515134e239c0e98de48f971f7c2e088088d9f18b4220451587061b3a108c0ff0706004c10888530c5614542824211803e00744d38433122e078417b871d12ee084443080c11485084622489610c4a0b4c0e78afb07020dfc7af82110aba03544dd89b1130210a41c885db1c3d1b3e315850a891b0c9c223c07501fe2bec43c8a771526224422386e70db6225444c86290ce61a92223ca931122111c2198870888f220c549889114ee01d443c80ff15f60f3c1de8381078a00741478add107602f436788950c52111c352911f10fa0c1444c80a70db234146808ccd07ce118424687cb0aee1fb2367c28f1526224453b807510f203fc57d8383070219f4367889906523a247c386810c5a3404053887c95bb2a4c448807510f22bec42f88950dca2232549c07510f22a4c57d4acf83222b8a53bc07510f22bec53b889115271bac4464a7780ea21e457d8a7711061bbc4464a7780ea21e44f5885f1076124c43e801d017e10cc4388a43814e33fa4f5cafb079a0ef41c0801d112a12843708891162610cc31687dd817a1112347c9b7137a1b244dd407580ea2bec1e6801d06d61f7418b831d06160c7c08887d718b21a3a46ec3cd0c5a2bf2347c68f079a0ef424f82a7112a1b8c4414805952614323eec07506d60f3400e8317063a0c2c18f81110fae316444683cd077a0a9c347849e8faf2bec00e80bd018606dc5898ce280eb01d413f8ceb045a1f5a19fc3bd0e2101d657d83cd003a0c7418b830b063e044403a837505e60bc466f80bd18b2045a03ac3cf00260f1419e8341067e16e403a840111fa240c3658900830f03f40c38d2c8faf004c02683a3155e290a394cc5910451b7e25b889e8d1f0aec41145c795ba2ff22a4c8e712c2269c2a489168a0327ac63542cb87060dfc15b82ef0a4a347a153ca7715bd03fe07f82a685870b0c16589970d922652165c6d30dbe2722161c9c1138a1b344c842bb80260f14596404f85e2013a0ddc33d157103fe0dd83cf077a171c2cd850116ca0f3c1de85c70b3614040dd82c301fe08bc57d838119c60aec394868f05963f3a394c1bb01fe07dc1178013057a23741ba42cb879e0f1416382cb13e62c8c12b82411a2d1a3e1e7830b063a0c5c57d8ce3079a19ec1a08375030a06dc0d782731376244c42c888d1186138e064880485770f3c1de81bb15f60f1400e82bb05660bc417384e3063a08e41b48305017a045c66f45c7863e06ea1cac633088d06ee16181bb01fe07dc57d82a70b8e21bc324894718f6099c2e7868f0b3223bc1ca8b208b8f191c2c28b45054e03fc0fb83cf077a004c2cd85010a2b158417c804e854f03fc0fb820780260dfc4cd4201840e0a9c10044fb929e2bec1c0837f18f6251c2aa86e30d96250c49e8953072220bc49c42c3845e) (ReplayFast.packedGroup 6 0x14e456f82f9050a0cb44c0886101961c3a12dc18d00222bec4d3848d1376065c4bb8623070a25845ea84490a56156c473843313620b6c13881e7122e13840e981ff22061f2c3aa419787020074589862d0e3a111c17687dc831b2bec246818d032e096c131826b15f61b94008838306fe32744b8899f03e62b7c78b861f12ba25f44d684490c8a108c29984e111c610cc489828303a62cbc3b4876f0e321f3c33f84fc84d72bec372834f07060e041bf88530c56155417c8c9d12e2238c42c89ad15be3e1c30f82db0c86079c4be89290846032c142832d0eea0ac43b487c31fc21144489839104d63e9a0c6c19704b62bec0c682e104c6327457d86e500220f3c1e2837f198a0f2c24b85550b6d0f2e1e28bd50ab60f2a24bc1f312b911064b189ab070a25e2170c48d15f5063657d848d032e0632131c3810c5a111c4f58440831b096c57d86e507060e044468c9d11fa230c2238adf065e25c44be8645019a125c4cf88530c56238c17c8f8705b6079413188591252063414282e11f25125e57d86e500220e144ae844911c610cc16d81e51226074c59b444787021254367419795f60d3c0cb8c7b022a00742238b130866030a223c115003a26d214bc34d035a27b20cbc19704b72bec1a78c7a84230e144c241f3933e0e144b84197832e0454249844315f61b940f9848712e107ce08a84931a35065e0cb8433022a2bec1de81f30dc21b7c108871112e9084608a83cd077a0e045194197822a2bec1a78197092631ea0cbcafb0dca110c03a4123921602a44b440ff96aa2424051884e80eb25c4054891280232bec0918011193a084408a825b0022065c249829700ea03fc57d894f120e3a243408d01014602a44268b13126d0a6e13e89530dae251a008c29b04b6191c1088115079a0ef41c1838100220acc286429b84b618a40cb8211022a03fc1e783bd078a1a941828446832f0a5c12d8211022a00740cb4123852e096c1088115003a048c0cbc0c3162602f2091c075032e048c483894f04b6084408a83830702124c1948f870c5a24dc243829a832f096c108811501fe0f341de86290ce634e435282b30021048e12d8211022a03fc1e683bd003a0a5c0cb8b130942030c0918211022a0a5c00e825b032e2c4c06183bd079a128448b89770152340424089950dbe1a820cbc1970422045412d8297003a02f424980ff0247048c7444493879a0ef41c084a10c5a1112091cafb0d02084407f88050246367411683511f01065e1088115052e007405e8075077a218448b819701463364194889f0e564024350448d904a1b94373898c852f10cc12dc07515f631ec14b821104b6125c4968493003a04541e6811115f61bbc78f88c701fa2aac69c85bd0c6a123224bc297092629dc276849b050e18d469c429780ea2bec63d80751296124c24b80ff15f627bc69c86310c6a250414b85470a5e350a276c4930422045400e8323018618cc5878d38892700741088115079a096c088807515f61a1c4a589530d92253c2a4869f092617f4153449380ea1a1c34f890712962bec4a986c9129e10c41088115003a124c06184ec8d3f2bec03a86871296254c3648323129d15262a482108d0f2bec03a8c8f10662bec03a8c8f136d12361c0869f091916f6108811507060e0400e83230926143448a80c312e602a454a425b8422045403a80ff15f6007412d8c8f086216f43708675061e45dc061849b136d16f657d807504b621ba218c6872069096e03a8afb04b60c4c0f9894b0b7a253a12dc211022a1b7c12d420d8026007481c820d01c210c47948116892f2bec24b8a428dbf0f3400e81110dbe0432370ca7d0dc21b544e44a339866128224bc52b092e0c8c14b4549822a0cfa14bc211022a01d457d801d052e030c31985fd0926152449e86d3161e2c4469889528bfb084408a801d01860e56319838108810a5e10880750702126c48382d90c3613b443688110ed60a5c1ca893689db2bec07f8075042227bc27689530da624f42498937015217f24f7cb1d128e1ef62ed869089db1924276449b95f60e0436a86eb093618cc222449b89361ef2402c211022a0f3400e86a102221cac44f47bd842204541de8447042204541e6801d06260442350c115077a111a24dc211079a0ef408a849b07060e0400e86a10bfa1eb43248f1f1f0e14340868aab118603f449447ad92f202a448c45fd87060e042fe44978422045403a8afb07060e0400e894b0dde125c24989730646245406180a90bfb2a54402449787021a7c07f8afb042201d44a586ef136e323c88f86350626123608a801d018604541e683bd003a0444223c711054d0a6e0548d00842301d457d8447091a0a6c1088c7b092e17f4377c717132117f657d8075088e123414d821118f6125c2a4c6ed0dd6263221ecc7b15f509f62fe86ef0db2265a108c29b15f61524108843d1939084614d8afb088e152413e843304221b940e780ff0706007c1bf8a330c56155428282f90a56216448988e3135a0b7431087ac887b214c14d8afb088e152413e843304221b9c37281cf091a11d4489898d133e1894597849515be1dc44b8897d0f7a108c21e427d84fa0c84223427d80ea2bec13e8c7b04fa0a6c246844715f6125c4dfc7170f7f31dc4c647178dde1bb44db46878d0e265c36a89908d0f1bb436d89c484fb))))) (q (q (q (ReplayFast.packedGroup 6 0x38e03180a301ca038c009827f009103be03180a306ce0392051cafb0dba039410180c101d20d0403a837505a20bc417388591226028c4368811063a1dac5a98cde814714ac165406381ca2bec10180c101d20d0403a80a31a2e018c1ba82b705de03bc1c1837f0a5614f429289ae80c708bc0728c59009e0e8c008801301460f147ad81ef018226dc57d8075079e018c2e0858b0bb2268c60d85b70aae03de11385068147039413d80a280c7088c03140a38182039457d820301d20d0403a837505ce24541bf83831e2e26bc0c682ef168e079c178885d0a7a0b444db831d1122028c5ac876f0eb609cc102404f8182039403a820315f6004c074834101ee0dd4177804e81df03040728afb040603a41a0807506ea0b9c48a82f110ba06341778b4705a226dc13381e5040a1d5c18e876b01de224207bc0c101ee039440a827f11c903de009804d01ca2bec36e895d04fe2bec36e80e504060304074834100ea06341ba82f105ce221442c89130aa221b4408831d0ed6337c077c0a316b103a64e286dd1379030607282f300ea080c1e783c501822f54224855b0ac210cc80086130bf203541a0841308ca09ec2db40d5937a23a44d989ab1232162c16a81d308510306060819701ca080c00880d50fd2110206ac07501ca0bcc20987610026012c10c8f5e8183039406080d5063a237206ac0e501822c4c18b801d063a02f2060cafb0182334403a80e505e6080c0748413045e0354113851481ab004457d81f30dc608444b440c180ea03941798afb040603a420982610d220d0432383cf079a0e041e2837f01823d9406a90010ab617e439d86bf097e16dc068806681830394179871d15f6030418b890b0dc6244a060c28f00ea03941798afb040603a4209822f079a0ef400e8499018203bc4b48851131a029c07b8aa7063a220a07bcd250b16174c4c285611a4503be147801d01821b8c4b880ef10b103ae0f281e711f503960c68afb01fe10f40c680e5120e188457d894701d624d45ea84490ac214ac2ad88d71282250c16a81d303ce162c27091030b9e03da075c18d0406254c56f8939032e24dc00883851282214c31584fb11ae0be416a80eb10990396219843c80eb063457d807501ca03fe49e86e3128d03be23f80a71a350396101818d00ea254c0728adf127203fc0cb89370366213430f81850866241c16b873701dd03fe03a818d01ca065c49b8011079a0ef400983c5003a21e4250848701fe10cc17c81ad120e030c315806f0e2202a44a08c49173e0e1403c822319e903fe43c8937003a213405f80a51a3501d607283cd077a00741798075032e06d40db82bb094202fc1b5812302ba03fa091c3bd0e22065c1e684a1040610cc4bc88991232121c054815a81ff0dac1b081b5003a065c0db83cd035e043415d82f30c8e004c56f80e1059e078c7e08123086603fa091c185086622a4424890509c621d207fc01d017e0f3408680ff114a2114438890901fa02945ab40ff850a007405f83bd0e2204ac07f815b090e213c459896505ae03245ac83370245056e4c78b9e82570a1443e8867107621fc19b82d70192062c091c6451e6501d61b080e505e605741b580e515f60f341de830b063a0c5c24f87d711ba01d4091812b003a0f34088898d122624a40ad888c8247191c00981ab233e159c024407585e6004457d8b330cc218ac09186e3111a01d44cf8aa71a4613bc6924123931a220c0918985154e162c692415b92e23efc461412b8dc6220c0918aa71a1e179467a40e9937a1b8c4cb40e581ca0dac21e40e595f631ec57d80e519c62bec0da8cde81cb0c2c57d80e50dba24a400e8115079a044414280e50c7e06141018afb002603a416181af036e233c431833701fa0c0417280c90f061e04389874903c6056c03281bb120503a657d80e5062e338c1de81150e2206141c0801d06fe06bc0db82bb017a04ac0d88271114a20fc16c80a316b21dc438a80e9105e22d2138c0fd00ca2dcc08e8c3e8257004c09541b1822a007405e88a1108623ac07e80a3171e30fc03c8cca82573f0c02440e5831a252c18b818d1296245413880e5025621745ac80a3063a2242095c991031a252c10189c5030a0f341de801d035606c4463810d1122127c3888485052a24b419b80fd13ee027c095429586823f02072c18d1296080c4e28341079a00743b4877f01ca21740d581b1118e043444883011f8224b2072c203138a0dfc07280c90196231c25d897e81cb1dc438a891505ae0614072809f014e028c4b988910292110a101cafb0d4e080c12d868e84e306140d781b7036a231c42e84e3112109ae1c0880284c71d6c132425b8da21b2c4e0420380222bec00f825b04c6065c135843304e2245c3138f650fd214ac4d3838504062582138cafb04c6065c135861f0d96096c008801f1eca1fa429581f312ba080e224855b03c2080a135c9770d9625c2101c6a7078a0f3c2d98afb0406269c4dd891711ce26c40e9859f1c11080e32086cb0cd6244c4cf88e3135a0a0c16a81d309c2079c10191a312fa108c38c87690529080e489820310b1098e13186cb0d9a2632131c9bb0dae265212dc18d15f6253c3658946831b2bec0c686a7193906361a78afb18f606344e48afb07060e041bf825b10a618ac2aa88e71f0e26c424689bb05b609c40f389310c86) (q (ReplayFast.packedGroup 6 0x23e4116826284530dfc1c180311f46162c4d889010b423a6c1318229104d097e61b800306fe3b0474c85af1dbd08ae018822b0d8e0634027827f129d08ae018825f0fee26dc10c8261070609fc13c822b128e23f431c8913065e09ae16f8a4684bf097c018838306fe1fdc13d822b0c260ebc1bf83831f4609ac112841d1cf509ae4af826b12b509ee10c803084d7098413f8279126a23c416f85a10ca628942f4425f806208642c2820f0a0d06b62ce9116811b067c32b408b8706184c30e86150a16268a018c031009e0db4018804f040e0a04045852b0d8e09841c1837f035a1c0c78b808d128e26dc4d682db0c2a097c0bf408d835a081c018804f06fe0e0c14087031e2e15ac384808b0a5609841e683bd0702007404682db03de1e2c0e083111f0e19e431b88390cc6128427a8185096e13720e0c2db03de1e2c0e0826b0e8a24b20e0c2db038109ae16d82ab16c102364a5894305c6023412fc1e71f8d07be7dd8759011a08140f389ae83830cb45b041ad802601341308031009e1b1c103808b050206b437a86470d220e0c1c0865b0c220f3c1e6867b03de0d0c29583bd078a15842ad80030b3616cc12f81e30382250c4a989410b3e162c77d41c1809e1bd432382610d220e0c1c086110cd21b1c16d82050eae1f141358333135618740e0426b84c20b6c1028759049f1e2c5b041ef8a56251c4de83330ec2156c4d681e722560664188888c835b00c402782070cb60a04045852b0d8e09841c1838106fe1c1478b8f87035a26b44a3898d1252079c0d081d5865a44aa0d6c3830062013c103865b07021c147c3808b04c206b420e841f12aa24f4490856105b60cb40ea8984835b0e0c018804f040e196c1c087051f0e0dfc1408f170c8e09843488611011606b4117822d044e181c4a0856d0b160e8c73e8c19000607ba0d6c64704c21a441c18381009e196c308852b035a24840d0804f0d8e0984152822f044e1e34303880116c624920d6c2db0c8e098434883830702013c32d86110a561b1c19681d506aa08bc113878b0c0e1d6457089988117022c127828f045a0a5a045c031009e081c13d828111ae093c0098049000614ac3638261079a00744358199054a1e2c3c4876d1f761f1404588d90c3e121c88c82a30cd219ac46a883911d20d0c27a81ad0fd9022e02786c704d6234c169808b1eea027c472849308850a5e0098049009a0e8c00181b3155e0a565de807f17010a3e018824f00260124026822d0006013c1e6801d051e03d426c81b3035a21ac0868974851f0e8c5578c1084f700c41b6804e849f004c103804d0062013c47188db083e0db4127427191c6013c1e783c50dee15842ad88e911be23842d9859f04cf162c772424f91c6013c1e783bd0e1215842cd88df0b163b2a031c3831a4100c6473824f134e089c13380311c0a150c4dd403184ce093c4d380631382239c0e98031122d099e295824f134e018c4e0864711ce09841e783cd07060e041bf826703a6245c143862f08661844190836d061a1b1c44a894f050219ec49881991e2e0cb44d881e72255099e295824f134e018c4e088e704c21d842ad89b103ce099c48b843306420db418686c7112a253c4988199065a1cb2133c26104ca1d543ab87590fbe1eec3c5862504c20e0c1c0855b137626c40c48f13101224042e0859f04f62bec4e4894f0cb63e1c3f8893084cb14ac100426380260f141bf823d0b423d6c74d855303de30e2127c06313820e0c315822b049e018c4e080130ac23caa127c063138218ac1c180130a12088e2b0804c80c7018c2a2806311ce0b8c327826107060dfc4dd854d04f61c0c78b89b103ce3f1c47389bb0a9a1b1c17180130ca63dd430c891712ee09ac0244063831a253c13d89010406272403190cb12620cd4142818d129e0d0436188e703ca2bec171863f0c9e338c4dd8cc5096615344658981019a098c3bc421189860a6a0fac5950e8d06ee2f28ba4836305243bb418b8756247a0c3ca5d0d21057636c894882b70bc44f8414385e6104a095c42f0971013e33e804e82470d2c12e40ff950a128a07bc3e10b1903be011829e81d3009c40e40cf87ba033a072c3e31da5038e0a184e481af0f8c69740a387c6109a031c04f11ce004c0c6894f137616741e783bd003e0f141bf80630b0a166c13d89010b6e15544e082e30a9a028c20e896103ea2782051c2610bd61ffc3ac826480c7018c02780a3120206344a782031392004406b80e30026093c15781ef16fe019446581af096e137a071c04f031a31644a740d7809e028c4808013049e018c0c6894f002226ec57d85d9083a07bc62c8b89148201945e180c1835e232a051c04f031a09ec4a74063809e06344a7827b15f6013c4ca8cd3079e0f142db8075077a0dfc2aa859b00c626ea03ac38306fe13a2031c04f083e0dfc2aa89a70026239c2a180630ab60132031c011003e3e9c76f81e1104d013e57d80c119c60304072807504062bec00980e900c61b74051804f12260c2418c892919be1b7c19f80e310b2061c4618cc5096e093c06b40e3879a0ef413582970942230c2be884a809f2bec03186dd0182038c42c804f002201d407280a301de08bc07b82d907460f341e2801d10da20443b5808b013e03ec24180d311861fd462c84f517022ef40aa8bae81ef14ac02380f70a01) (ReplayFast.packedGroup 6 0x3d6c018827701fa055c47788fd120223fc13188a111da0644543801711f2159452c415786fe1f540bd801d079a044c1bb840107b206d40328c87191a31fc6278579074a055c23190570b42170c4d88943135e005c49341b582f6063436388ad118622fc463841d0a6a16844588b6b1cca159445e40fd84ee0f140098f5b1a7e391c6408e4102b2097c45040dd8c92032c15e838307020d040c686b30c221adc0bd80310e120b2413b82bb01fa391a065c64900620f3c1c183c506fe032c02786c701ba1be437b81b50b3a16dc35781ed0a4a14ac2af85591a520aec16182cb04da23fc47c858b06ba28942f342cb809e1b1c1c18381142a17b472286110ffe162c3098fbb0ca2268a161c1ed07060dfc292855f057615641e280131eb623f44cf82c303da0e0c1bf85250abe0aec11f8e3c8587324c65684f7042a31c215dc2bb131a106c4ae42bb883a107c4aa426391fa107447841b58196013c06e86f9036a098c47e841f11e906d602783c500263d6c01882bb036a320215dc04f078a004c7ad8c5906de409c142c07d00f22eea0dac031036909e65f080771b11098e0bd804f078a004c7ad80310486069c1318279010201fc03d8c5906de2eda13cc98d006226b4131841b12ba0f140098f5b079e0ef41bf824118fe31f42888c890aca166c4cf8c8b09ee08546364263878a004c7ad825f848a090464041a7877a097c7238caf00fa01e40328db91836069c461425f84be3234044836f18c9097e1de808100fe019403d8d951186069c5f64243878a004c7ad8031077a09b40ca89870b42391c646807b00fe01945f68d951172069e0d38710832b09b420f8e47048a32020bdc38306fe2f1206ec0cb078a004c7ad803104ee098c13c82cb1b1600c450a804f06fe0374168825f126a04263248013003a0dfc1d782c92072011c25b84b301c10376641804f0d8e019445680dd030205ec49c80c701a219140cf884d0dea065415d894b10f218541618109101e2474142833504850b2e13c827704c60f140098f5b00622b3c1e280131eb60dfc17082dd0596097e12f807f1c790b76170819d142a19241e280131eb60f3c1738c8105ba16dc1228e4685cf28541e280131eb60f3c03f82dd0b6e3234173804712ba16844ad42e790b2168442b42dd8706004c1bf82dc85c3285432483c500263d6c1e7838306fe31946c38d851b120e941228d950b6e0b760f685250abe467c45842d78abe1492168cd87059731fc03f8e3084f323bc13b8263006209e46c581910342228425b88f485930dfc3848567075d09e61e280131eb6362c0ce81911086202c450427784ee09a4136894684c70f140098f5b00622f5c3d141bb84f226b207ec37f1c62388432d8e43044a0ebc59540cb878a004c7ad80311376240413680fd031a253c19780cb037624044dd826d1c7906ee0c286c706fe107420f8961132a1bd41d789c10a56159413140cb929e0cbc0c686c7137609b4018837f159e232c0dd8d89083a107c4b0899515be1bd425b8047130227040c0886101962a1c16482cb134e27844d841bb833a068443087ed132903f648089bb04da0f140098f5b006203f437c8995083e32040dac36f1b12316403b8be081fb0bbc48089bb04da0f140098f5b00620f3c1de8afb06ea03f44e0807510a616dc4d8859b0376168472340fd95f624044dd826d0c9e338c0da81af18ce1b7c465830b00ca24c407e8c4e85970674172864303d209a45af8f310f1617cc7dd82c2814f029c40c40dd87020dfc06e845a85870b9432a42bb85ca0b744a542b18c42185448a42ad8a5e1ee214dc9d51eb50a5e0d58a5505e90a3e2d29128833f0a3c0ce819f12790a3e42681a110a109fe4bd825884f7388427b8e4484c70b7c1ad878b1f76194c30a8617134d097e63e83a5190108a61c0837f203d083e4d3894113461ee4487418d831a013c4a74203809e080c4e4408f89e2378a018c03103ee0e0c1bf82290a563e8c147808f041e098c12f804704f626c44d788570dba0a5a13dc52b04c20e0c29a852d138221744d1804f0a121b1c30986370c7209fc4b989150536252a047c031041e0f3c1de8031045214ac031859b051e09ec295837f07063e8c0fb826304be011c047826104fe007423d89dd055a0a7c4d342ad8a5a13bc279885712de24440538ce8853f013c363885512da2504487861f0537067416e829a851f09ec1bf8383006208a42958fa3079e0ef41e289ad051e26dc031859b133e13bc279820f1be21444626860c80c7077c031428f9376013c363837f070600c4114852b1f460a3c4d6427b86fe0e0c01882290a563e8c00886c704f626ec4d6829f136e0a3e29d895d008e2164172827f051e251a14fc37f070600c4114852b1f4609ec4d689bb041e00443638261003a018c4cf85310c3a2574023808f10b225c413f847b128e27740ce82dd12260a6e0538b66852f0b9413f8943051f0674156427b806208a41bf83830a563e8c10781f704c605d412f4279883e261a131c52b0a6e152c2a089af00c62f4a12fc52b12b614d4296895f00c62562114c031043208a2115cfad06a908a61e783bd0456166c114822d04bd08a6018822b0452267c13c88fd06fe0e0c7d183c5079e16dc0098f5b1a3a083c4134229878a0f3c1bf838300623e8c13c85b704560ef42cd82291332))) (q (q (ReplayFast.packedGroup 6 0x7ac01882ef043a023402783cf077a004c2cd85590aca012c19e81eb079a004c1e2801d06160c7455c902102222d2c35a874a82af077c0ab417b83562faa0abc08d009e069c0da8189079e0ef42cd81cf002e07ac01883c502ae07740bd807505ee1dcc0cd825482f7013c1c1837f0e063c5c06580c702f506d632386490e05055e1c1837f148a073c0f581dd04b200040cd8e9f1cfa055c17b80ca82af17440ab41a7879e0ef42cd801703d600c417781a70f2206ae0008b1f0335069e17783cf077a166c00b81eb00620f144f98fc30337292c00983c500de00044978e2b231a39f20c4c3cf077a166c00b803100260f140c48c59033601bc5f5419b98b2292c14b419583d60f3c00983c5157240844f982f4831308541e28013079e0ef42cd8a4b002e062432382f500de07ac01882550cbe09620c4c3cf077a166c525808d009e005c0f5803100261c0c324834b05ea2ae20bdc20f0c3a013c363817b1286252c4838f1322f22db20bdc61d139605ec4d78429122905ee30e804f0d8e194c3dc881712221f3c7894175839e0774065858b041d050e4a08275053d029e4db897d10b2244c053897081fb031c4db80dd818e26b4297899e819726b44a389b7133e0ab448940c78bbe14b429a89a2818316cc12b408d93760dfc1c1801702ea3c5c4d880310182032c13a894f01fa050c4e08535079e0ef40468c59030e16142cd82470aca2ce2046c9c1008e218417289bb06fe0e0c78b89b10a6a0cf417783c5079e27cc0f58381059e037406386af0df218444ca86130119050e17783c5079e27cc37b85670286354457d8d0b215a31640c440fd802e26ec0658275129e0cf41e283cf018227cc0f5803112c2107407e817a8313176c5f540fd80260f140258c59031245a4531806f010603f20c4c01300960dfc54d8f29050a2be20bdc3c5079e27cc0bd4175802e26ec0658275129e0cf41e283cf018227cc0f58031077a0e0c1bf85b30a4a044c2ac89610b3610740ba817b96162a6c394417583d6000412a40cb818226ec00b81eb00620f3c1de838300260f141bf80cb0b661494089855912c2166c4d3841d04f63cac6e940cb806226ec0658961083a38f2065c37f0706005c78b89b1006228541e283cf018227cc2ce89bb077a05d429585650ace166c4d389c10c2e0374363817b129e1be44ca841f04f629ec6e982d9019505ee16f8a8d101e1f7c12982ab150e06740c8886105ea232a06ec34b15f6338c56f80dc82270e0c1bf82d681bb07ac009801d031a315417781b7035e3e2a060c9bb002e00c41e783bd07060dfc52289b10182167c4e4834b04ba03742cd811302af000428f8e2a822726ec01885d10b8a000473e40dd878a004c018801707060dfc52289b1137603042cf89c906960974037864903d603742e7827515f6253c0ef82ef063a1be410e8895132a15940cd919f009603f60d58a4c81bb0f140098031002e0e0c1bf8a45136226ec060859f13920d2c12e806f0c92018c4e0853501ba25842b283ae81bb2854009837f0746467c71c40c1802e0e0c1bf8a45136226ec01880c100c6270429a80dd1cca15944b0841d1c8d037606089bb002e07ac01883cd00260f1400e8275129e3c040ef82ef0f2208740378565063a25840258111083a1d2c59f8b3d217103064dd801703d600c4060827522fe253a065c1dd122d030600b838306fe29144d889bb134e14b41e783bd0b3600c47168e671cca13dc10a8dde80cb096c19c86710fc23dd200bc031079e0f1400b85b902f6080c363806500c603044dd89011362269c4e4826d0b4614b44238e65083a159c4b040c1879e0ef403280630b360f1400b85b902f600c40608277019626f44d9890301fa26aa065c017078a0f3c2dc817b00ca018c0608277077a166c10186c7006219ac06580dd135a267c0f485a5051e13847168e67105a13bc55b40dd80620f141e780170b7205ec0328063077a166c06082770196168c733858b1c8e107452c856712b1032e47e88fb11f2167c06e40c1879e0ef42cd8203078a16e40098f5b00621bfc06080cb11fa23d447d88f90b3e107c13340cb878a004c7ad8031048626b42d281a681830f141e785b9137a265c0ca890280cb005c10183c5079e16e40bd80131eb600c41de87030e02032c2cd80c100ca26f44d98903135609b407ec5a101b9019636383c500263d6c03288fd11f623e41b7859f0b16331c733807d1b9501963358065135a266413685a301bb162c733406583d21694147882d0fc601944db8253133d0196147882d0fc616941368189191a268c0328535117a0cec0d7807f1b29030610186c7078a0f3c2dc89bb120226c44d389c904da167c2968847191a01fc03280c11b29032e1e283cf002e16e40bd80131eb600c438080dd137624044d880cb1381037600b870100621b1c1e283cf0b7205ec06e88fd120623fc47d866b0a6a316418b81df11d62ba451f40dd878a0f3c2dc817b00263d6c06e89ad136e26f430a866b051e20ac3e28c590d0616147f940dd82f609b407e85a10196323403280dd118d03f613689b30b46323403288bf01bb06bc6ca8c5900ee2fb2065c26d0b4214d47328c8d0aca0194723841d00fe22c40d78d9480c7158c031401781960d040c680dd0dea130c35c86b70d8e0d1c00e83cd069a044c19583c50026) (ReplayFast.packedGroup 6 0x124295817f102e1d6c1718031142a005400983c505e208140f182cf01a603ec2ab804c81f7079c0f182e301d606ec4d68a7b0b3a1e42078c0c1000e007c07082e30a5626ec48b89610fde155c40b89b10eb62b82070c52b0d8e013c48b89610c36155c4d881e71f69037600380c10a56005c00a80dd11ce245c4e0801f12c2155c4d881e716b604d206ec0c10a56005c00a804f05621b1c06e88d316d2245206ec04f0d8e03042958017002a03741e188e481bb013c36380170562001c060852b003e2da416a852b12be155c4d781e707d607fa055c00117b9007e00a82ae8017009c854400781ba04540188015002e03042b5850f0ae20e8c00f81e1079e0ef42cd838300260f141bf831d031a1c0c3848f1709863d6c60e814f029604e40a280e1000e34f469d8d49189e082c7a5400786ee0dfc0038e251c6a33d472d8c85005a3d2c04981c70066002a003c37f015633b46778cf919ae310c1f18f4b0aee100c0aa80070f2502ae1bf85f51c56387c0558c7c81c3373c6998dd70bea338206ec031002a0ef4388801f03c20f3c1de88a681ab005447382731375031e4358273111903061bf80150026266a046c53d11c226b42a689ae80c718ac009804d009215847ae4017802e018a03ac3cf0032004c1e2801d06fe2d343fd85b280cb0194471826f128d0196139827511ad018e00a83cf077a004c1bf804d075e14ac2b080630ab6166c03a8065009e09cc13a88d70dfe09c420f88da80cb0054009804d06fe0ebc295856100c6156c032807591c6267c48989ad03a618740f389a880cb0054009804d06fe0ebc2b0806300620f3c1de859b00ca237c2c58e5080cb0054009804d06fe0ebc2b08063009e00c41e783bd0b36156c29583c500ea107c0328911121e242c30e858b0dea03542d9859f1ccd0196032862105aa013c4cc898503ce1bd437f820501aa25043ac8333049d01d60188e3c80cb074c2c58ddc80c7005447389bb122e269c13982d50c4a074c1f58264802f00541038015003e07840098222802b00c41e783c5002e07ac046804f00c604f400a81cf00ca0cf40ef80c700ea1bdc06040c7809e1b1c1c1837f01ba162c4d1890f078614ac7d180c681bb0e0c1bf8913136e0f0c29580cb9f460372053c52b0a763422032c015027a018c046801703d600c41e783c503be019403a808b0b66005c0468063027a0054032804f0dea0d2c0da858503d600c404582550002029c15d8b0b1535029e04682c9009d022e00983c504fd01960e7804f07060dfc3818f1702ea031c065401580c616140458c59030e022c00b81eb00620bbc10e833d002600542b2819500950056046804f01160dbc62c8017027a018c2c281eb00620f3c1e683bd078a00740c4831d022200540328113008e02f408b811b0002127c3c886f90b65019600b81eb0062022c177821d067a0234027836f18b2018c52a9039063a005400e83cd0b0a062408880a70a5604f41c18013078a0dfc2b4804b233e27542948f17234603c410683b90b3a0474070899f1346243c4928065135503861bf858b09ee0e6c4ae40a780c61614046804f002e07ac01883cf00260f1432380750dee159c2d98791030e2752045c13d00c61614046804f002e07ac01883cf079a0e0c1c08013078a06d404582f7043a159c32d818900960ca4053861105ea19ec357806f0245029e0538a1505820ef434e84ff01f6000454086fd00f2298a045c13d00c61614045828906522b2c053c145030d022e0318585006206241bf8381011a013c384808b09ae114c1e683bd0362005c381834b0706018c2c281b5027a07ac0188013078a007419481b3028206a4221806f01c2097416786af0c2218f410d85068117022c15c813d002e0234027870306961c24031858503d600c400981a68117005c046804f0e060d2c0318585011606d40f58031043a0b3c0c4808d009e005c381834b027a07ac018832904aa02340278709036a04f403186c7002e004c1e2806f13aa034c114856502121254053858b028504f60318585011a013c363801703d600c41e783cd07060e0400983c506fe0a1c17481dd043a062418b81b5027a18447c2867b0d621abc04f834b08a60974167806f0002278c4ea80d30a3e159c4db885912fa022c40c413d811a018c190858503ba04f400a8031077a1c440278317036a00741e68017031204440f582e9043a0a1c1c183c506fe196c31d82a10e06128478b834b0ad2042446488230f46055c56d8bb0802b007c009801d002a162c44641578bba0204043899f09ee2dda09ec38315250426046804f002e1c0c384834b02121372031c017011a013c0bd83cf077a066c2cd80630e060d2c1c18709036a055c0f580310702004c12a8ab9204212dc357813d03560ca47c383070c6e07d40af84dc83570e0c1c0828708f904f625b8239070206a409e821d1f9e28545268247160d04f60d482b902fa04f426e419b82f6055c046804f002e07ac018801303360ae415a82f705d21c0c38481a7957212dc018818904760ca409c814502f9066e00b81eb0062055c10e8a4b02f60ef4009823b0e22053c0a581450336159c025894d058a06520cdc08d009e06d400b81eb0062004c38187090696095455c90b909b906261de83110e2208ea0bdc157002e07ac01882ef031231640bd4189802e)) (q (ReplayFast.packedGroup 6 0x18e1898006809f005c00386f30df6271400a89b70b3e00c413a86c7009e0c3c496404f866619c435588311f5a0c9407140158062005c00386f30df61b1c1c1837f002a26dc4e289af04ea0ccc031852b013e19a433a804f125a10744af855f11ca0b6c04c8354813f005c00386fb002a26bc32583830702027c48a82870c6a184204fc017000e1bec00a89af0c9600c44db82750de6271436383830702027c49682890d15027e199838306fe1fc433880998f0e3fbc35686ab073223fa00ac031002e001c37986c707060dfc00a89ad137a018c199852b0132244c7ba880f1fde027c14482bf125214a43388178813f001c32580a48133001c00b86f300c614ac01889bd0666192c16f86c7003e0e0c1c0837f050e18d430886690d120264407881b1fde3eb435583550b3a291413b40998ca618647b38970802b005404c864b000e0e0c1c086910d15026613a8030802b005401882df002e001c37986c7136609d4199826b122202641ad878b1f76194c30c809f12dd02660cc83251111005600383830a5614fc2a6801517a500c600380170de6007c363894712a61bec4a58031014a0a1c1448907123a0b6430d8099105a3eec56986530a5614d46a140998ce20ce41c1837f15aa1aac04c88ee8063007c00b80070de6254c4a3864b1286167c1e283cf13e62d4200bc007002e02a457d86890d26035400f8031127a0e0c1c08947150a107c3088b0b0d2209840c3800100be2a0403e8a4c81530354018801f128e02a43de8a4a81ab005c3518006806303c400f80dd002e001c1c1838101aa0d4401840d581aa03c400f80dd002e001c1c183810a1a005c0a48a4c81ab03c4363801f000e03ac07d8a4d005e035207dc0a901e3005c003869b15f503ae0cc81a11105005e00383bd002e0c9c38840e181c2244a045c1eb0115005e00b8261003e001c1c183810d2202a457d8a850d15038648c80c787060dfc56a86ab11d616742cf8a45122102a600f80070152031c06ac9bf01d624f200bc007064e005a054c21104fa24f204cc59d0b3e29144a140178132007c00b819f038629340038a55014b0e0c1c0868a8133007c00b819f038629340038afb013224f40528d3904f90296003862901c1026657d801f002e070c0cf8007003a029404c80bf015218a438b40a98db6007c06e8a4d000e34e406a889912f21eb405440d5879e0ef41c18381078a0a1c69c8611060a046c44c40a5803e005c0e1819f000e0e544268879003a02fc49b8481014a3372054c48119b9005e00f8007003a005c31986950c5218d457d80c301c21c5c43c8937120e12040544017803e001c00b893d1106066406a8afb1f52038600f87bf1279035600f893d000e0e0c1c086c70d32061c3458d390c96191c4cb898713220ccc16f83570f163eec06a89850a0a14ac32c40d58c2e14bc3294017800e0e0c1c080d5002e007c57d80e101d7252c374894681c33ea400340d5800e035457d8fa90e2d037632386490861035600383830702005e34c81870d1634e41e683c51b7e007c52a81bf002e057c16382cd0c9a1ff430280d5162e12a443f40d58306181415340a98152346a063c6291a710306003809f87021d9a04cc395000d023614c876f0eb6080203ac38307020234280864b00c618c47cb406387060dfc03a8520809f0e0c1bf86690cea0cec49688ff06721162018c6910a19007e18f8006802f294453c8a5b00f62bba00ac6310d321412003c017000e0054018838100260124401804f1ca2005400980492346001c175837f009a0ebc00f818d036a0a1c1e783cd077a0e0c1c0859b1f9e140c0318f9506421c0c384809901ea1ac426e404f8b0a005c0188e23000200c400b8007077a1e8c1908710803f0c5c0034017800e005418b8064800f005400380d5018214ac00b809f0562019462c801f11a609cc489401f8616013c1b7831d003e031a04fc8e504e626da00fc01d079a044402786c7077a3dd43a68811013e1f1408d8475093e1a1415186f90cd624ca003c0070182005c00a801f11ce234c47282b101ba0054473804f11c613ac018852b18b20dbc0708d85176e03ac336830b11a903ae36e874d05b2194c40887c502161a12070c01511c6239c36e852b0e9a027c02782d90ca620443e280e10df223a43358685024a0c7443540e1802a004c46d81930092056c44e40dd818214ac00a8017003e239447188e70dba234c16c82b10ca6206c7d6804f006228540da87030e12235c52382a516ba1fc41988199033a234446a889d10d621041a284b711262cc200fc007018214ac00b801f01c226dc4e0891512be0b542ab80dd1296013c36381ef03821e2c18880e3854a066444840dd802e03840608007003e257c2ab89af136e00c41e783c501ba27142d9859f1ca5037600b80e101ba24540608007003e257c2ab82d51382013c4db81cf0a561be44c8841f0062013c36381ef0ffe17bc62c8ae881c303042958017000e007c07080f1056205fc40d8fad102e1d6c17180150026081415581e701c601342ab894316c226b2071c0c10a560b8c0188017000e007c07080f1056205fc40b875b040a078c07d880f1fde2bec00a83cf078a1be407185570b66022c07540e38556078c1bf8963035a038a07dc0c1002e001c00f80e101e20ac457d801500261c2438086490682) (ReplayFast.packedGroup 6 0x1dc6d84167850a09e2083ce3d01e301e460840c99e52201a058c0c101e102b601681fb082a00e47ad823d0cde0ec434640378072015406080de804710e4793802302520fa41bd8a8318a21184049880d076a041c0e880b1015a032419b80370522063a04bc2391735008602b80970041056e5ca8b97141a2e4a08ac1151cc5055e14e873282ab0e941d48e86816b0e945fa408d87da1e12033c6bb06e62a1404687a9016a059c32e8067118a146478d410387da040a0a5c38f0295053e1ec83db17ed052e1d48a64828715e417f413d89b2425c08983c9034a3c92057c0af183d04260848c248277176461e4139800631d209bc36b171504d626c89c6824b326c8578e96824700e439a803a822f05a42d841158baa1724733409981320fd4267836f1ca9044e34b8ab3111d0446856821b17dd04360008e9e8213176461440df882a0fb42bf80d113e6092c06f41038afe425207ece1b2036436c22b817c81f731bc0018dce81e340e42c440eb9936000c71540e78c8619141c940e380723ce489a40e18756424a06fc6a30b350376126835f0501001e003907481af001c1a440d5800e037a068c0070ced0336003860e8197001c66440c7800e1602060c00713710086003802080d315dc7c18feb00d1010602080c100f6000c63240c1817201060208bbc8173021c6c540a99772021c6c240a7910e2edc0408b7480d30f742ea8f22808308b40204063805a01a2020c063008102963db84aa808301046c3808118c1018e02080a5014e0fbc05280811b0a0e9401983f706f62aec0318cd721221e4c3cf83970a1e42443cd87630aee03dc69681390e2208cc1dd83c11af241047c190ed1b29018e1d283d907ee0dec119814b1af200b42da879b0f261d8c2bb8069038e1dec2578d2d226e018c17d8136814f020411c8d92814b317c11c8c6918ba17741d285771daa08cc62d40a3847e028a04cc3a50be9022e21c848a8083000c1f78041226a08f4850815309fe08e4000808b1b46365c6c28abd1b3a17742bb837b07ee2a6c1d184f91b3e05cc69684610f5e1dec82b87e7090a164a020c0990b0a00045358d971b0a147c6d280411b420fbc052404187520102052cd9d007215d41bd80a71a5a02940b98d7b1b3e3cac1d184f8814f0f742308a57046635ea04cc239013102968c987630af20dec6968173014e0e9405240a79b3a222c6cf40a5a3261d8c3db85d10482088432183d9084a108456384c51591027e0168516813318146d1408d88ce4402045c3db07ba371a03ac003192901a61f18577038e3d2c3cd87930ec61dec081870a80c7117423080631a8901967138001190d018e04b813b021a293c0c080d1061a02f202dc0811701013e226837c80930124027808700f236640008c62809f01246c489d11b09012603b8085010632043028e2080632eec5dc8bb7010218145ba401f8046047402e401d80f631fa00cc36f0e11005e09c913c802b0e94602401388be295a008c8731ed6035a003c01f0062251c0038011002e00c44db80490a56005457d801f0032004c00e837f0daa26f469c82b3057e1a443fd826100ca2c0407e40498a560e0c1bf85ff0c62032c03a4031802e0044295801515f6007c003838306fe178464786911a7201d43188fa301f9005e008852b002a005c003801310be2f540254011806200540088017003e001c0248069120e2504027819710be24dc4268385126a1124032805b11ad013e00f803100d2241c14180491282013c00a801115f6005c00383cf078a323c4a586731e3e18fc16c8063115a24dc1c2893515be24e4066844f094a21b47e586c1101e0cac1a5865f0ee61dd4477855f03ca235a034c049009e00c400a8afb002e001c37582750d22022c78f8d3900c6184c3148973122a231c169833100d20c9c448408b84ea005457d86d90022005c00f8007191e26ac48c819710be25e422088630892016c4744049809e005457d8017003e001c009863101161a4469c8c8f10be214c024408b800e18c400f838300ca077c2df404f803e251c0038017002a2bec02789b70daa26f478f88c306620644339803112260b4c031897115be25f4066844f10da129440d86c11f5a0d2c13b835280c7030400b404f8062244c00a8011002e007c003819710be25c442c804f133e07cc4ae844900ca238c02dc1d30119013e003801710be216400a819712e218a432380311226007c1c1838110a601944718691011a18440e785990c0d005600a80318646001a00ac04f002a00c400b80070de61b1c02d89bd123214d413a8f7510363eb43f88933062a269444c405b800e005c02d801f00ca09841e283cf0de6005428785b3011609da02dc0310666016c03180310666013c16f8015000e1b1c1bf80991252027c1ad878b1f76029c7ba409f83320c544464099809e00c419982df002a1b1c29a8a4680c700c402782df002a005c00386f30d8e244c482853500c603842f8865310363eb41ad8199062a21c2031c2df105a20c47dd8fad0ca60d6c30c8199033a242443880b91089016e0188333009e00542878017000e1bec363867100b6244c03180c680b70b7c1c187f1148e1e2c29580fd0eda18c428481cf00b5018e16f822b1061013e00a8031002e001c37986fb0d8e26dc4e282750b3e0ccc027891500c624b433880e70fe1)))) (q (q (q (ReplayFast.packedGroup 6 0x91c20a8f25215a054c02b91b50326308a02bc3d900062fa45d38be709e60eac7dc846107f213143e487930f2e2e543d587b517de12c425582f705de1a9c0e4805681c316a42358469060e1154063c5a908d20fb42bf851d018e40dc2cd863906d20762066c017003e0384066804081c302e42c28247003e005c07083d901c6021c07340ed874623da073c4151e4a054c85780031c6e34f45758829151633ba071c017003e02e407083d9215e1614123800314c230245ef8bab01c6037c0888c07173200542c840e39816106434640e180062fc40438e1e8173007c0b980e70172007c04b8585048e038c07080892246075c0018ac481c300b41ec84f301c21e647a68089000603b40428be481db021426883ab1582075c01c8003082a2f9c440815b0042010c03787350b1207c4273817109ba0bdc5168a3081c702e4071801e81cf02e400f8003011202145ee40e3802e03360448003010a2f7a05cc01f012e075c00180a9013701048918003019a0eac05c809a819b2f040438ac481372efc5068bb6803f0334118801f0136329c03e8e3c819b007c04d91b101363042059c167204e0f4200fc01f1b62026e00f809b016608c456640b380fe026c118801f0102362a04dc0b30136007c63240b3810a2e0404dc07f003e01ec5de401f87e2007a027c3ab1c9d011e654810b1889007e00f8ca702ea007e00f9123007e013c04d88bb045e02cc0238b8716ee2dec5c28b8d005a13cc1ec83ab106e16b2059c6a3029222ec5c8810309b20dbc8ad87050e1214247ae86b70a3a03b40de409b845e05ea027c04f045e2b5a02bc5e316e1013e117801f2246208c02791b5029e060402b8b86809f2ddc0408bc6806b204c5c6401f802e3a8c602807b1941007600e900f1c61007600e8b7d01022f7a00ec0870039005e0278237006a105400f8017071e000c065803914aa026a027c04f071e00d400b83af01c5026e1d7829a809f000c01ac38f003e08e4027822f0069013e11c801f071e0104117807f019900d60b380cc803f08d405983f10322105400b838f03ae42bc01c8f251eb6054c11e8195003e013c5e68ce51bc634dc01a8df6809f10547928153215e075c1c7804f031a026c1f28af703f6054408e811a8137353c73c809b19f9013e7108be11a7e3904678803587ca20a200fc38f002e02cc0c88195082a3c940a990af03ae0fc401a801f009e01c60438bce809f0fc45e38ce11a66065c6ec4035874a0ea40a580871c51007e00b801f010e00d41ec868d07e2308a01ac3f1010e2fd200fc38f002e02cc0ca8585048e02cc20a80391eb608f47928153215e075c1f88191008601cc00b838f03320f640b7800b07b2007c5f488291cbd007e049802d07b2071c1fb837b09e603842168f450f361e4c3cc879d03f207f414987630f3e1c2c392906f043e039c01a801f076e15ec0388be7086e013a005c3d91a8e2e9c2798b3b001505be5488cf714ce3ca40b7419997ba33b469d8e27032f0f7c414418d97e6305c5e6818d015906561d788f683270f643464191800602ca0c6c41917e5062608c80be82df07dc89c40b3845e02ca0a8cd1319ca33f45cd83a7153d046e1d3810789e6035e1f2800a81670fc4058d1a915ae06045c040578d1a2de200bc235002d011e0438c82804702145c04017845e008c00b802300ae0e3c2bf8047082a075c0b98043007227cc037873502de025c05880b3008202240428bdd17ca2e545f383a5060502ce0118057008e010c2bf841513e600e439a806f02de02c404b817303ae02cc6c48e2117c238fc6788e4110d23d3c44040b1807202c2059c023008e075c5548c10812f0fb423680d0808f041c0238095806e320a023c107194d008e11c8023020e0e3c52a80b3019a105401c806f02a6011c04a8041011202145d38bdd17ca2e541d2873c812b105401c806f02a6295404a8d3f1c422f8471f8cf101421c3204ac0971b32020c5f94047882a00e439a806f1eb6010c02a80c105361624023821b2072035c04a81cd0bf611ea04bc1890236054404b41899a5a020c5d640978142105401c806f02a61cd4021809709a606240c68a63217240e44e782f100a106360418db30e1a336a0c4c3a30312020c60841899b661cf466d40978142062456c8bbb012e305426487428313020c6da882919b503361e8817f204d02ce01180b300aa105406f803905820af403780cd02f902ce083838f07a202cc0bfc089008102ce812817e8047008c2c282470afe02cc20a8073008600e479289f302ca286a093ccf517ca049c02e40b387e21e8c083802307e200de0438b808047041c2bf80230312329a011c239020e0e3c01b802319262fcc67e8e771a9e10548578f25096a255c0594023871e041c11c80370afe0284011841513e6304420a8f2502ca054c0218073215e0634794903900a20e8c594818f9a1e35844148ed0831b2cd41468aad101a2a5a011c0a116fe29fc6388c451952007c085871b0e3e1c843988f4d004500de2bf817f006e324c1f283ed0d46166c275849115f2002a0c4c055082a00e479289f3018219945f7417f94c6037c5bf4107845e041c1c7807f00820fc40bf8106830302045f1417f80c205ee04087a2820f041c0bd823102eb041c0ba8c1082f708e40b34107845e041a0bcc0791799041e1f8810682eb) (ReplayFast.packedGroup 6 0x2afc3be40719ee602f202bce4d1d8e015c0408cb480af00047424007882a428486d90d5000e05f2022c0f502ad005e00b80a11745005e08e8c2f023e2eca002c095002e00140388e79024e04ac1f2800b1dba39041bc83ed0d4601143ec82351bee464c52b8f5508ba0e3407440459c823b74120881f0f8e059453783a3075a37dc2608eda800b005c04a8005008a3f5460a8ed100163b740af86c7011a39040bb83c7214a040c68882fb10d23cb48934045812a00147ea80170016015c0228c2b186a02742398583174102760af8fd5074a207c604408d8262057c1b588f280af3f545fc808700ad001600b809500e239e47688d6312ae3b441f0837907e23054013800b1dba0fc460a8121045e39042bc805d0e461c6c3b18f270ef63d043ec800508e20412038c01707e23084022c0870089015e0018e26808b005c0938e4c802f03dc3548405002e01c42e78045021e0fc460883e50199011602280950d8e002c10487db151e027486586a3011a1114316830b00ad043e088837900e2005c07b85cf080a1aa412080b9021e118c11a8d368223005c07b80710b9e101435480cd846a378c120810e808b0114038801701ee0fc404d8c1317e6117c1bc80b8808b03dc0388017096a01141bc85cf080a1aa412080b9021e117c11a8df48173173c202857904820442022c4b5002e39dc0668017012a03dc038845f008a39a42e785790482294c3f94045881e01142e786a9017104464e688b6817315e43e84071812a01c400bc0b9022a0f6408880f70b9a1aa404a800b002e017c0438015028e1edc3e984050285005e13085cd09961014022840f1eb608f400b842107461f1a00bc40f008a173426584050d521edc3d885a70fa61eac28788b707420edc00b411581720444043805f17e9044607b80950d8e002c08a814b0172049c08b802d0b9a132c354800b14720fb41ec86a30292053c0a881470f661e541c58111227505461d28e32829f1b1c40f87c70de206bc1d682b70cce015a0a5c1271c45045e361883d022d045611a822f1ba902e607b85cd09961aa4363800b09b6045451c834f1f961af405c40f781ee04d60058ecc811704a44348f4f011503de00580f707e2021c61341278006025207bc0950016000c7294095812a03dc093812b87e23052093c09501ee08bc7208079195503de1f88095045e03dc3548405024e173c095825f021f15e40879192825704ac11a8c70825708d40bc4127812a08bc71e40f7812a08bc00580f71c8d02561f880948237021c02d411594722c145014111886a13ac10b4095845e0254040822f00f62f8a087c7650b5502463d28091021e1bb436d8a48821f02443d28a0f0da6282a081c131021d0286693812119a9026e25a80a101362fca07bcc1b00f232ba076c3bb1411039e52c811481170f8404540e380724202070c0cb1545037e559901681b7170c1fd40d386f203da068c0db0c15001e01c806f0e6a015415c82cd01a6001c0ed9062801708d400540cd9cee131c73c40c79586133472b40b9968602e451d86eb140d02e637286e30dba2812059c64d115d02b605980a7814e221c0448afe8153010c464409b87be053a04bc6b509ae1c1a048c7a51eda28d436a8a0280af25144b3893f02ba1b74509401f9caa133c7254017889612b2005c23900ae005c041800b00e2007a02bc00b1821005e00b91230016007c0018091012e015c6be8d89177636dc1f280a880af005c00f80550516015a04bc091002e007c0058d991616015a048c00b1be6005c891800b003e01c404880a1012e026c6db80a983f6071c21683a31e19026e891841503ae3c940a98ec9215e026c0c780ed0d19026e0fd809b11ee0e8c533409b89e6042c6678121038e243204bc415182e2eec60980ad09e6075c79283a3175a054c47b87c9173502460058e7480e3000c71e40178016007c00180171c62300c592807101be024400580171bda007c0e383ed01a2117404b8d5b1d52000c71884151e4a054c73483e51e8620341d188f71a0d01c600580171bda007c0018e311806009475280710123020c6d4407187d22c9c592841503ae42bc79290ad1ab6255c0a98121101a0174683871b02823c9c048878e801708e4005405780aa025c5608039082a026a005c00b003e01c402b409b80e63c9406390ac80af000c6ea400b8472015c0428057010e026c02b801f019a02e40018d8b1582448c2c282470072000c20a805500e63c9485680c71c9e000c027802507be13cc7dc800b0f361e743a8872501520382063c5a908d604ac18380c681c3000c0938b4903ee2fba054c02507be048402e400b87be3ee43cd875109e6009400190f5001607dc5f78cca8137007c001809b215e02a204dc057010e026c00f80cd158202e42c282470072000c20a805500de1cd46c28d2b1c4a0594070409b80ae033405c801f010e1614123802507be2b0401c8003082a010c03787351b0a34ec79481530242066402e8bef0e36278c0a08f27012202f202bc01f0006015c0448be280af007c02b90af1779015e06691230172007c0018bf500ae026c5e0843f176d026e56091230b0a091c01c8003082a01540398f25215a010c0b280f9013610fc0708c2c81370f642c2824717d22f9c5f283ab1f721e5c3da85ad1caa0dc409a405788ea026c56091230b0a)) (q (ReplayFast.packedGroup 6 0x9c02780a11ca9009e02c8009000e002c0438e5500aa388c72680271156007489d87970f6a0f7c7278e4b1ca613144c4405d89b2052408940598f46013e04380099c7a1f04004804f000e3b3c02c80cb0a0604f4071405980160272027c04f1d8d015e07a88f7206215943328056809f39d400487c1000e026c0274057807201bc34c80ec809f0de401c800b1d8a3b3422f840500ae357c02c8d0d08be0de441480ef02a615cc03783bb009d016601c80f52102295c6f9405782be04b40bb8d0d07760f24027c4390252009c02e810b0e4213ac7a6848e80133b1c3e0804f001202847404009800e04d4202837907ca015c05080091ad6270c2318a571bfd015e491846d0266103c43d8008809f39d400387c1026a002c027805680ab00e402a80f511ee40c406083af1582103c84f881f0e6a07ac0b2835906e21d7480580c500e217ec78883a080af00e47628d5f1d9204842e580571be6270c4cd83af044a3a8c2938a2280af13cc083810b074623dc686404f82be04b440f8443075e08947628ec91a1a172c21c8a1880133a04757800b1dd23b8c1d385cb013e08d46ff4007800e0024728404980fe011e0008c828013001c0348007001238f46c5804380fe320a004c057000e002471e805f028a08cc38883bb0086011c725801d07f213146ea80cf1c9d010e7258e2308be0fe41bc83dd1c662a246ea401d809e388a00cc1511c45002600380090032007405580a6803b012400cc00900ae001c72a8be306de1a4400e869b09b2052443b8019036a1c14316807b14e6028457881bf088a19741a68609059e1b140218c82803b0dbc1ee801d00b20184000881f02be33b40a988291a75018603d8823190a3f6c22f84c50115016601f80f502823fa41d687a30002270c02c8e251c52373c2838d3b0baa13c409089da803b018400e80698002388a00ec07b104600746428a9d1fb501861b7869103721e8c0008bef11ee05940b48ae720720eba01bc1410385002671e8007801200dc00385c71cfa017c8c640318292136434d836f037e2bc4382834d0305001e01b800900c201a4018805f09fe022404090d50082317c207800701f900c60348061006e00240448087104600c46008a5f09b203840a488770d360dbc00c8a73037e1c143168169093a1b12034c00907de01a403080370012022404381870062300426c81490142027434d836f00e6010c57880de813b052426c869b06de0064539870513ba0272034c061006e0024034805f0112020462f4069806e208a030c00907de00dc02b80091d020184649806900922fca034c05f070e017c5f984d902920dbc53981bf19fa054c0af88291a9d018601b80d700c200dc004805f104500de0528069006e0024000808900be319201bc069014a000401b40a5810201a6034800900020fbc056408d89ee0352008c577002101a6004800100be00860668c1080130024744802100020024029c08119710086765800980ae008404680e50012014c0448d9c80a701b41fc8081192e3f546a9846300a608cc6f340538aee02941bd8e6d1e1e014c0348e8e814b071c82f8a57047a44d47494053847a427c1ea4009804208cc02b808d01ca00240298089010201047878c5e80a713142ee8507011203440614009811a020407285dd00da015c01080530012325401c8f0f018203dc5848de10aee05143889067077608f4091906f07461d8c05240f780a600e4060845f0bba0fe41bd8a7106f603dc6f2807314ae3a2a07bc3a3162200ea004c45f0bba01b41fc850701ee041484f8f0d047a0e8c25587b30ebe0022082c50718f2041207bc45f0bba0fe407b8de11ce213c4082c99d21c903de22f83f906f6055453840e581ca08cc01040e581ca00040468081196503a627b8575112d039604680570002117c1fc8081004a31ca046c08d1ce9035e03e8d98818713745174095847a0252046cec5011a0004566807d1b6102360108057018608cc000808d194d03567b48872811b02340a287110776011a046c40708be02342eb80251c090236413808c8187008411980c2811b101c22f808c8187015c22f80010186327c63883ff0049030e02b845f080e00946f9408d87c60de48724047875a072c8c381f101a9009627b802d07c60de40464021804a1774010838700ae011c0438bf717e20dec22f83f9016a29c2023c0250002046a012cc11004a0004066402580420e1c02b8bf31cee3a04734845f104601240238de3004a24ec38d8869087633f40908d4f06de057c0dc40479cd22c340708e7f147a1c6c4348cfd01ea23dc07183ae804300840438081008e00045c04047810e02240188823138608ea010c38700ae00fc06180e9000202b40108bcd16fe2a9401684f7080e117c0728c1b2246305c2eb81fb0ea5008603c8c71195213dc0238fe912560e8c0fb81a301ae0714090802118a103a60c3803f070e2fcc73b8b0d1046378c024840f103e00940bb873502a605946a78121105210ec67e87230e362fbc4a887511e4e07dc73d810509e23dfa061c387018600040668b7f154a101c0748a11182d03a622f83790bae13bc87240cd80f2329a061cbf31046270c02440bd8aee084a004d0dd00124362050c4d902920dbc00c8b4110ed0276846832880e3216c03880c28033136434d8018812b15dc513408d8aee) (ReplayFast.packedGroup 6 0xa4116802e80ab08b4002402f97ee30bc6038bd1074a15ba014c005026e017c02e802f00c22e7402f90af00522fc402a80150add00a600282191326219402f90af06f602d4014406180be308a017c05d00be2e741d1805f215e00bc5f8856f00a900be00283a309aa017c857837b06d600dc014c0290856228c5bd8bff005e2ea202ec05f179d00ae02090af000a0f74015805d045a01845e8405d826e0012015c041215e00141ee805d005608b4030cbf7185e2e0c2048c068057379c70881391bde00ac673405d8a56141c02090af00be01748b6814d0a9e287a02ecbc917b22ddc5e58b93005700ac8b5908507a5003e1b581b9028203d40b6800f1069016e1b58813012e016434a8f5c80b30dac40984d71629003e00783d680af17542ec8c3a80ab329403d8c0c805f024c0174051983e1314610404f973a10e460f404d8aea419453a404b82b21cfa022c3fd07f2019201ecc2303162f3a01dcf211e9500e626a8c0d00ce303a01ac443142d00be0e3904100520bf2013c69b1025001e2ec8006804b262c87040218cfa1a0401a401f807e461c1cf803d209d002e02889930ff1002607a8476800b002c11c801f001608e40048021001601740024021801608e4004800b000a42bc010401f80160024037800480370ff41fc8b8480230ff45be400b801639440058e23004e08cc302800b1906002c008802700be01b400483fd003e00641d5801b1baa392c340831a803f1b1c00f85d908421ecc3ca8f4b1ba9002e0048011004a009c02f802f1d22133c58f8a4b0bca01b43638081193604947ea8039215e117c6ac84db1316051438889d90776047c05c87351a0a04340548369001500be302802500a60042012c027046600440048027010200942f2805f0d8e325401c90af0e82136c0a2871107761cd40178a370d023a0a017c6c7005e0c7c8868090804b179402f806d0c0a020401d8045004a448c639856f19750096012868104a231ca022c03f074601ac7f4912318e632cc62380e9197500ee6508cb30bca133c0168c72804f009c711802717c6181400880270e9d00b61ee83f7074a1ce42da4027804e2fd4008860500b6009e0438011802238f2009c0f5008a003c84040119d9639d400485db0026017c3638605005a110c01d8233028a1c444eb83bf004e28ac34080111be9009e189831f1342280402c826904de13dc4fa89e5004e37d40f58fdf023e040c69b403b809e3b12016c6050012176c009805f027e08cc01686811952028c6fa402d81ea176c6f984f704a2163c1d187eb20e21e5c1c480be804f0f8c672802d09ee1d4a009c0f11cea18146534009801242bc0098cbd002601c472a401380c20fc40094025997e1a3463a40138012135c03090af00aa012c64a80130b7600fc20583ad15320e74059803a8027018402a805f002601b400490af15f2018426b8027004a017c03c8cb280970154030805f0012009400990af00ae012c1d180690116013463e408b992a01b403c8cc1197e260c624407998a601e4623406989ae04bc0b1859680af0154030805f0012009426b8013215e009c1d780691906110c0368c951966023c2f1901d1431015600484d700c2022c2dd803f081602cc02b808c8077015401d408d80e2388c038808b009b018402f8009004a22ac2218013215e0134073859d00361754728404d9ca245642778a290466141a025c03f081602cc2dd84d7230e012c02680f901e607b410e8fab06e21ae4890408b8026018402f8009004a01b426b80270132020404588ab011a388a039c79f00e502361fe84d701361e840398e4b011a39446a08cf30aea034a04dc79513be33ca04cc0810031023e62b8079189501a60aa8068811b33ec04c8d4a8117387c71a8d3d19de01e61b783f480e70e5c25e914c80e30204009406fa15e1e8a035c3ab196d01a664883ab1945018600490af0f46004c004805da15e046a00dce532246393a009c0090026006c72a83f109ae017c71f802519e208cc0a2836f1ba6388401b81bf04f634fc0a987c8804b135c07a813f0f99006e00983f100260024012805f1db23b9c1f38e810036346421c802b046602346ff401ba15e32c477380f5046637fc11f801b1f1a07dc86f40258012135c009805f215e08cc0a2836f150a00dc0058af1037e05b4762805f0886013c02e806100d201ac0128cfd023e353a035c5bb20722a62034cd67023e3452012c025023e357a030c9d704ea274a012cd07199e3114672840308c2009202ec04f0a0e01644b58e7d011e39ea02cca2904ea27fa02bc3ad153200ec8c380558d720d942ae8706804f04bc301846f02c6009c253404f9a1a10e473a40139c7a004c608403782c604c40df402781b22ac2009c00900f242bc653400b81ea00da004c00707e200245f1804f0012001c013800b0b0a091c0a48a6d111e30a2005c00917ea0024610809b0012001c005802700d61614123804f0026016c0308015183e309c5ce84c52122174439c401386f201ac02d80f501c6307c6138013179d013e0048be300122fd40138009000e002c0278055014230a202acc21236a30a46118c1f00aa178c25591531739013e004805b004f3044004c00700120164013804f1caa388c2c2824700ba39342c2824700c22bcc7258e33153a015c679406180720eb456089e6804f))) (q (q (ReplayFast.packedGroup 5 0x74013822d0041009e00e86050162089c013402987ba02da013c03d00390096130800502fd007600e8261004d00760078bf507de0f741168005018e001c713801d008a389426e842108be00943d8402180020082008c00500220102007c00f005200040108089009100a60078e23004f02240028d9a804300146208017800a362a008c0891c49003e116802900060044205802107e6448c1d68b03230e143c007841d184e2e045e782450441003e0108011081600fc059800322462c0c1f98bf5004e003c027802f07ba00ac00b8797015e1ed408484208043089c5fa91b5004e0044205803f0166003c027802f06f2000c1ee889b00561e6c3c987990f2e23347a687b508f2309c02d80af00ae10841d983fd00421222008c02f06d62fd413086910006009c1ee8011002a00cc10c8037009e00d4113802d01ba0a04015823d04921e5c79487b500b202bc21085d917b500d610c8037044e00d201bc141001e04648214035802a000c00883dd009e005c057802b0f2e1ed421085c3027500ae7a589df1725005e221804f04320dac0c2800304c2135c0b58037005600d401c85c3083e005c2068bd8807309445e740358d8e14ac1bc869107ba19f438280ff0d621ae40f18307006a170c20f858b0b0e148c5d989f902020aa201aca0113ca07544fd4033802a0ebc01a82271136141c019403581ea05040079071031100ce0278034805f009c60f401187ee0042016c5f70c02142c460400f84c21a44007402787de009c016802f000202b2017cbb9014e0224055402d845a009c014c0030529009e0028027007e102c05982610d22135401483ad230e146c064836302da05240df4029800a089c02f8c23004e001413086910051009e0028227004d00ae162872e804f0014130818508ea009a014c005007e102c059813709aa14ac283836b220e052401b80f301f206fc0b6882100523d7c1408b4f13d100a60a488770d36404c05d8512804f1a440208005215e009c2e185d50bb2107420b8029005608b45fb8b83180e2f446188f4b09ae00ba015c4110bb2170c857800500be135402e802b0072019c1bd8c01171a3d2c01987930f3e4534225914b00c62ed2015c05f0142015a014c005005208b46174029800a017c5ff8c3917b21f9461e402780821a440148027005601548578bf71706301c05a802d0b6a02bc261802f80e61e4a015c041000a08b45e8402788220014233805f09aa1aec6df802700ba00ac10c836b220e43e4140402b87ba2ad45fd8a650075009e26a805f000a14ac283805d09e20dac8838027075e153c7af8a1d13fa2884376818b180100a602080050056) (ReplayFast.packedGroup 4 0x2c007860500123192007c00d0009002e0058087000d002e00380850012002c6c2800318bd002e00480750009002603d8007803a00645088025003200745088015001e002c0328009003a006410a80070036000480c8e1f00220e8c1bd80bc803715dc63e8c7f190a0de41d282128033002c002801d002a006404480411e1e319200cc009002a003c0058005003a011406380650036011c1ee8c7d1c4a3c3c22f8e1f06f600647168095226900667878e1f06f6117c06d8f0f0031006e07d860518d90056005807f0027020400b400987de0022005c22d00132fd430280b117ea18145c0807f177a003c00e8bf5184200240058a11183e301453480131739002e007801d00a208645fa860500362f3c60f845f06d6002c2e18281184e08f489180151f19002e5e784f706f20f7400f9123009a309a004c00f1842089c5fa86051702007410c800f17ea181400d80090b861764016836b050208f400580151f1a2f3a005c2610d22448c00580311879002610c836b0042002453984c3003d00860a4836b179e29b41308691173a00840058baf08c6012a010cbcf002a007c6028f4b0986132c3c981bf18521c9c0a9891b02d5007e00a8029179d002e1d6880701e60864099800b003e058428d80c8803b00743028027045a008404480428043)) (q (ReplayFast.packedGroup 3 0x20c0084017801208b4002800b00fa004200ac0770021001e0038eca8027001c73a4011800e36c2007c007194d002e0038e3c80133044003c009010e0024044800904c200140038239177900260058085000e08e45f180070462000c00580090045002e00b822f000d002603f807b000e00245de823100250026003822f0009001e00380090c0a014c0058085001600243028007001e01fc645400f80160024302800700fe08b45c4400b800e002c03d87a68017002c003822d1849002e00380051b250026003800917fa021c003800917fa01ec0754009800e0024130800523190026003822d1c55001e0038085000e) (ReplayFast.packedGroup 1 0x2005c00a8013000a003411780068003003c00180090002004a004c00b04720022005c00b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27798 : (runProg 6 (evenMask 217) (s27798,get4 s27798 0) p27798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h85 h86 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27798 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1012 u4 4),(R Z5721 u120 120),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1970 37),(R Z7000 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),(R (R Z7546 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z363 8),Z4162,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6138 u104 104),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2342,(R Z7110 u104 104),Z2342,Z2342⟩,⟨Z3172,(R (R Z7747 u98 98) u104 104),Z3172,Z3172⟩⟩,⟨⟨Z634,Z4416,Z634,Z634⟩,⟨(R Z1470 u30 30),Z6482,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2578,(R Z7251 u98 98),Z2578,Z2578⟩,⟨(R Z3311 u120 120),Z7835,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z775,Z4644,Z775,Z775⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6894 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2734 101),Z7407,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3591⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3874,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5776,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2032,(R (R Z7017 u44 44) u108 108),Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R (R Z7644 u98 98) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z465,Z4200,Z465,Z465⟩,⟨(R u94 Z1352 94),Z6220,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2380,(R (R Z7138 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u94 Z3203 94),(R Z7767 u98 98),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z680,Z4488,Z680,Z680⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z6562 u98 98),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2641,(R (R Z7276 u44 44) u108 108),Z2641,Z2641⟩,Z3376⟩,⟨⟨(R u8 Z797 8),Z4682,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1817,Z6912,Z1817,Z1817⟩,⟨Z2813,(R Z7449 u98 98),Z2813,Z2813⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1152 21),Z5854,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7038,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7662 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z509 u66 66),(R Z4238 u120 120),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1385 91),Z6316,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2432,Z7160,Z2432,Z2432⟩,⟨Z3260,Z7791,Z3260,Z3260⟩⟩,⟨⟨(R u94 Z709 94),Z4532,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1586 91),(R Z6628 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2659,(R (R Z7336 u44 44) u108 108),Z2659,Z2659⟩,Z3447⟩,⟨⟨(R Z828 u72 72),Z4724,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1892 101),Z6942,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2861,(R (R Z7470 u44 44) u108 108),Z2861,Z2861⟩,Z3716⟩⟩,⟨⟨⟨Z300,Z4116,Z300,Z300⟩,⟨Z1201,Z6068,Z1201,Z1201⟩,⟨(R u37 Z2285 37),Z7073,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3100,Z7680,Z3100,Z3100⟩⟩,⟨⟨Z560,Z4296,Z560,Z560⟩,⟨(R u27 Z1402 27),Z6396,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),Z7203,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3277,(R Z7813 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z753,Z4584,Z753,Z753⟩,⟨(R u94 Z1635 94),Z6676,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2687,(R Z7371 u104 104),Z2687,Z2687⟩,Z3521⟩,⟨⟨(R Z933 u66 66),(R Z5378 u120 120),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1910 37),(R Z6974 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2877,(R Z7522 u98 98),Z2877,Z2877⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1018 68),Z5737,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1974 37),Z7004,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),(R (R Z7550 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u8 Z373 8),Z4172,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6158,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2350,Z7114,Z2350,Z2350⟩,⟨Z3187,(R (R (R Z7751 u44 44) u98 98) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z647,Z4436,Z647,Z647⟩,⟨(R u94 Z1527 94),(R Z6536 u98 98),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2591 u98 98),(R (R Z7258 u44 44) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨(R Z3316 u120 120),Z7850,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u8 Z779 8),(R Z4658 u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1734,Z6898,Z1734,Z1734⟩,⟨Z2758,(R Z7426 u104 104),Z2758,Z2758⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1133 86),(R Z5803 u120 120),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u121 Z2093 121),(R (R Z7021 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),(R Z7648 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z478,Z4208,Z478,Z478⟩,⟨(R u27 Z1365 27),Z6246,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2388,(R Z7146 u104 104),Z2388,Z2388⟩,⟨Z3219,(R Z7772 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z689,(R Z4500 u120 120),Z689,Z689⟩,⟨(R u94 Z1549 94),(R (R Z6576 u44 44) u108 108),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2646,Z7287,Z2646,Z2646⟩,Z3384⟩,⟨⟨Z807,Z4690,Z807,Z807⟩,⟨Z1824,(R Z6922 u98 98),Z1824,Z1824⟩,⟨Z2829,(R Z7453 u104 104),Z2829,Z2829⟩,Z3665⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4076,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1181,(R Z5870 u120 120),Z1181,Z1181⟩,⟨(R (R Z2169 u98 98) u108 108),Z7047,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7666 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4246,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),Z6329,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,Z7173,Z2439,Z2439⟩,⟨Z3265,(R (R (R Z7799 u44 44) u104 104) u108 108),Z3265,Z3265⟩⟩,⟨⟨(R u94 Z713 94),Z4542,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1596 91),(R (R Z6638 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2663,Z7340,Z2663,Z2663⟩,Z3465⟩,⟨⟨(R u65 Z859 65),Z4732,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1896 101),(R Z6949 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2865,Z7483,Z2865,Z2865⟩,Z3746⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4126,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u8 Z1209 8),(R (R Z6074 u44 44) u108 108),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2307 101),Z7079,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,(R (R Z7733 u98 98) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z588 u44 44),Z4312,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1422 91),Z6458,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2529 121),Z7212,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3281,(R Z7817 u104 104),Z3281,Z3281⟩⟩,⟨⟨Z758,Z4596,Z758,Z758⟩,⟨(R u94 Z1644 94),Z6696,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2694 u120 120),(R Z7375 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3563⟩,⟨⟨(R u27 Z954 27),Z5403,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1914 37),Z6978,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2881,(R Z7528 u98 98),Z2881,Z2881⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,Z5750,Z1028,Z1028⟩,⟨(R u101 Z1998 101),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2945 121),Z7555,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z406,Z4180,Z406,Z406⟩,⟨Z1321,Z6188,Z1321,Z1321⟩,⟨Z2356,(R Z7128 u98 98),Z2356,Z2356⟩,⟨(R u94 Z3194 94),(R Z7756 u98 98),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z669,Z4452,Z669,Z669⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2600,(R Z7267 u104 104),Z2600,Z2600⟩,Z3326⟩,⟨⟨(R u8 Z785 8),Z4664,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1773,Z6902,Z1773,Z1773⟩,⟨(R Z2776 u22 22),Z7430,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1137 86),Z5840,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u121 Z2106 121),Z7026,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2977 121),(R Z7652 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z484,Z4216,Z484,Z484⟩,⟨(R u27 Z1377 27),Z6274,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2406,(R Z7151 u104 104),Z2406,Z2406⟩,⟨Z3240,(R (R Z7776 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨(R u94 Z700 94),Z4508,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1559 27),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2650,Z7306,Z2650,Z2650⟩,Z3415⟩,⟨⟨Z815,Z4704,Z815,Z815⟩,⟨(R u37 Z1876 37),Z6926,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2850,(R (R (R Z7461 u44 44) u104 104) u108 108),Z2850,Z2850⟩,Z3689⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4096,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1193,Z6032,Z1193,Z1193⟩,⟨(R Z2194 u44 44),(R Z7060 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3073 u44 44),(R (R Z7670 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u91 Z544 91),Z4260,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1394,(R Z6363 u98 98),Z1394,Z1394⟩,⟨Z2450,(R (R Z7181 u44 44) u108 108),Z2450,Z2450⟩,⟨Z3269,(R Z7803 u104 104),Z3269,Z3269⟩⟩,⟨⟨Z719,Z4550,Z719,Z719⟩,⟨Z1626,(R (R Z6648 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2667,(R (R (R Z7355 u44 44) u98 98) u108 108),Z2667,Z2667⟩,Z3495⟩,⟨⟨Z892,(R Z5084 u120 120),Z892,Z892⟩,⟨(R u101 Z1901 101),Z6953,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2869,Z7503,Z2869,Z2869⟩,Z3754⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4140,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1219,Z6082,Z1219,Z1219⟩,⟨(R u101 Z2320 101),(R Z7087 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),(R Z7737 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u68 Z593 68),Z4384,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1426 91),(R (R Z6466 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2554,(R Z7230 u104 104),Z2554,Z2554⟩,⟨Z3291,(R (R Z7822 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨Z764,(R Z4608 u120 120),Z764,Z764⟩,⟨Z1651,Z6884,Z1651,Z1651⟩,⟨(R Z2699 u120 120),(R (R Z7380 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3569⟩,⟨⟨(R u91 Z977 91),Z5409,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1941 101),(R Z6992 u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2915 57),Z7536,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1034 68),(R Z5757 u120 120),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u8 Z2026 8),(R Z7013 u104 104),(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u57 Z2949 57),Z7563,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1331,(R Z6204 u104 104),Z1331,Z1331⟩,⟨Z2376,(R Z7133 u98 98),Z2376,Z2376⟩,⟨(R u94 Z3199 94),(R Z7763 u98 98),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z673,Z4468,Z673,Z673⟩,⟨(R u94 Z1538 94),(R Z6554 u98 98),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2627,(R Z7271 u104 104),Z2627,Z2627⟩,Z3341⟩,⟨⟨(R u8 Z791 8),Z4676,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1811,Z6908,Z1811,Z1811⟩,⟨(R u86 Z2797 86),(R (R Z7445 u98 98) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4050,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 (R u86 Z1141 86) 94),(R Z5849 u120 120),(R u94 (R u86 Z1141 86) 94),(R u94 (R u86 Z1141 86) 94)⟩,⟨Z2135,Z7032,Z2135,Z2135⟩,⟨(R u121 Z2981 121),Z7656,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z498,Z4228,Z498,Z498⟩,⟨(R u91 Z1381 91),Z6302,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2421,(R (R Z7155 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3247,(R (R Z7780 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u94 Z705 94),Z4524,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1566 27),(R Z6614 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2654,Z7314,Z2654,Z2654⟩,Z3434⟩,⟨⟨(R Z824 u72 72),(R Z4714 u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z6936 u98 98),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R Z2856 u120 120),(R Z7466 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3696⟩⟩,⟨⟨⟨Z247,(R Z4108 u120 120),Z247,Z247⟩,⟨(R Z1197 u85 85),Z6054,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2221 u108 108),Z7065,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3077 u44 44),Z7674,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u91 Z554 91),Z4280,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),Z6382,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2477,(R Z7192 u98 98),Z2477,Z2477⟩,⟨Z3273,(R Z7807 u104 104),Z3273,Z3273⟩⟩,⟨⟨Z739,Z4568,Z739,Z739⟩,⟨(R Z1630 u30 30),Z6660,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2677,(R Z7359 u98 98),Z2677,Z2677⟩,Z3510⟩,⟨⟨(R Z908 u22 22),(R Z5174 u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1906 37),Z6957,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2873,Z7507,Z2873,Z2873⟩,Z3776⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4148,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u86 Z1228 86),Z6124,(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨Z2332,Z7092,Z2332,Z2332⟩,⟨(R u121 Z3144 121),(R (R Z7743 u98 98) u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u68 Z608 68),Z4400,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1430 91),Z6474,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2561,Z7235,Z2561,Z2561⟩,⟨Z3300,(R (R Z7827 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z771,Z4620,Z771,Z771⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6889,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7399,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3575⟩,⟨⟨Z993,Z5673,Z993,Z993⟩,⟨(R u37 Z1960 37),(R Z6996 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2931 121),(R Z7542 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1013 u4 4),(R Z5734 u120 120),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1971 37),(R Z7001 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2937 121),(R (R Z7547 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u8 Z367 8),Z4164,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6139 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2343,(R (R Z7111 u44 44) u108 108),Z2343,Z2343⟩,⟨(R Z3180 u30 30),(R (R (R Z7748 u44 44) u98 98) u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z637,Z4420,Z637,Z637⟩,⟨(R u94 Z1476 94),Z6484,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2580,(R Z7253 u98 98),Z2580,Z2580⟩,⟨(R Z3312 u120 120),Z7837,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z776,Z4650,Z776,Z776⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6895,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2740 101),Z7408,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5779 u120 120),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2954 57),(R (R (R Z7645 u44 44) u98 98) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z471,Z4202,Z471,Z471⟩,⟨Z1357,Z6222,Z1357,Z1357⟩,⟨Z2381,Z7141,Z2381,Z2381⟩,⟨(R u94 Z3204 94),(R (R (R Z7769 u44 44) u104 104) u108 108),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z682,Z4490,Z682,Z682⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z6564 u98 98),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2642,Z7279,Z2642,Z2642⟩,Z3378⟩,⟨⟨Z800,Z4684,Z800,Z800⟩,⟨Z1818,Z6915,Z1818,Z1818⟩,⟨Z2815,(R Z7450 u98 98),Z2815,Z2815⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1160 21),(R Z5857 u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7041,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7663 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4240 u120 120),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1387 91),(R Z6318 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,Z7162,Z2435,Z2435⟩,⟨Z3262,Z7792,Z3262,Z3262⟩⟩,⟨⟨Z710,Z4536,Z710,Z710⟩,⟨(R u91 Z1590 91),(R (R Z6630 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2660,Z7337,Z2660,Z2660⟩,Z3449⟩,⟨⟨(R Z829 u72 72),Z4726,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1893 101),Z6943,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2862,(R (R Z7471 u44 44) u108 108),Z2862,Z2862⟩,Z3722⟩⟩,⟨⟨⟨(R u8 Z305 8),Z4120,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1206,(R Z6070 u104 104),Z1206,Z1206⟩,⟨(R u37 Z2291 37),(R Z7074 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3101 u108 108),Z7682,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z565,(R Z4300 u120 120),Z565,Z565⟩,⟨(R u27 Z1403 27),Z6400,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2493 57),(R Z7205 u98 98),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3278,(R Z7814 u104 104),Z3278,Z3278⟩⟩,⟨⟨Z754,Z4588,Z754,Z754⟩,⟨Z1640,Z6680,Z1640,Z1640⟩,⟨Z2688,(R Z7372 u104 104),Z2688,Z2688⟩,Z3524⟩,⟨⟨Z936,Z5379,Z936,Z936⟩,⟨(R u37 Z1911 37),(R (R Z6975 u44 44) u108 108),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2878,(R (R Z7523 u98 98) u104 104),Z2878,Z2878⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u68 Z1021 68),(R Z5747 u120 120),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1995 101),Z7005,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2942 121),(R (R Z7551 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),(R Z4174 u120 120),(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6178,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2351,Z7115,Z2351,Z2351⟩,⟨(R u94 Z3188 94),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z665,Z4444,Z665,Z665⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z6538 u98 98) u104 104),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2592 u98 98),Z7262,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3317⟩,⟨⟨Z780,(R Z4659 u120 120),Z780,Z780⟩,⟨Z1735,Z6899,Z1735,Z1735⟩,⟨Z2764,(R (R Z7427 u44 44) u108 108),Z2764,Z2764⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1134 86),(R Z5812 u120 120),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u121 Z2096 121),Z7022,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2974 121),(R Z7649 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z480,Z4210,Z480,Z480⟩,⟨(R u27 Z1371 27),(R Z6254 u98 98),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2401,(R Z7147 u104 104),Z2401,Z2401⟩,⟨Z3233,(R Z7773 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R Z694 u30 30),Z4502,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1553,Z6582,Z1553,Z1553⟩,⟨Z2647,Z7292,Z2647,Z2647⟩,Z3395⟩,⟨⟨Z809,Z4692,Z809,Z809⟩,⟨Z1830,Z6923,Z1830,Z1830⟩,⟨Z2830,(R (R Z7454 u44 44) u108 108),Z2830,Z2830⟩,Z3666⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4078,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1182,(R Z5871 u120 120),Z1182,Z1182⟩,⟨Z2170,Z7049,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7667 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4248,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1391 91),Z6354,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2443,Z7176,Z2443,Z2443⟩,⟨Z3266,(R (R (R Z7800 u44 44) u104 104) u108 108),Z3266,Z3266⟩⟩,⟨⟨(R u94 Z714 94),Z4544,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1597 91),(R (R Z6640 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2664,Z7341,Z2664,Z2664⟩,Z3475⟩,⟨⟨(R u65 Z866 65),Z4988,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1897 101),Z6950,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2866,Z7486,Z2866,Z2866⟩,Z3747⟩⟩,⟨⟨⟨Z346,Z4128,Z346,Z346⟩,⟨Z1210,(R (R Z6075 u44 44) u108 108),Z1210,Z1210⟩,⟨(R u101 Z2310 101),Z7081,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),(R (R (R Z7734 u44 44) u98 98) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4372,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1423 91),Z6460,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2541,Z7213,Z2541,Z2541⟩,⟨Z3282,(R (R Z7818 u44 44) u108 108),Z3282,Z3282⟩⟩,⟨⟨Z759,Z4598,Z759,Z759⟩,⟨(R u94 Z1646 94),Z6708,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2695 u120 120),(R Z7376 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3564⟩,⟨⟨(R u91 Z967 91),(R Z5404 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1915 37),Z6979,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2882,(R Z7529 u98 98),Z2882,Z2882⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1029 68),Z5751,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1999 101),(R Z7010 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2946,Z7557,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z411 1),Z4182,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1327,(R Z6194 u98 98),Z1327,Z1327⟩,⟨Z2367,(R (R Z7129 u98 98) u104 104),Z2367,Z2367⟩,⟨Z3196,(R Z7757 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z670,(R Z4456 u120 120),Z670,Z670⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z6546 u98 98),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2606,(R Z7268 u104 104),Z2606,Z2606⟩,Z3327⟩,⟨⟨(R u8 Z786 8),Z4666,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1786,Z6903,Z1786,Z1786⟩,⟨(R Z2777 u22 22),Z7431,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 (R u86 Z1138 86) 94),(R Z5843 u120 120),(R u94 (R u86 Z1138 86) 94),(R u94 (R u86 Z1138 86) 94)⟩,⟨Z2112,Z7027,Z2112,Z2112⟩,⟨(R u121 Z2978 121),(R (R Z7653 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z486,Z4220,Z486,Z486⟩,⟨(R u91 Z1378 91),Z6278,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,(R (R Z7152 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3241,(R (R Z7777 u44 44) u108 108),Z3241,Z3241⟩⟩,⟨⟨Z701,Z4512,Z701,Z701⟩,⟨(R u27 Z1560 27),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2651,Z7308,Z2651,Z2651⟩,Z3417⟩,⟨⟨Z816,Z4708,Z816,Z816⟩,⟨(R u37 Z1879 37),Z6930,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2853 u120 120),(R Z7462 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4098,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1194,Z6042,Z1194,Z1194⟩,⟨(R Z2217 u108 108),(R (R Z7061 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3074,(R (R Z7671 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z546 91),Z4264,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1395 27),(R Z6370 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2464,Z7182,Z2464,Z2464⟩,⟨Z3270,(R Z7804 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨(R Z1627 u30 30),Z6654,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2670,(R Z7356 u98 98),Z2670,Z2670⟩,Z3496⟩,⟨⟨Z898,Z5139,Z898,Z898⟩,⟨(R u101 Z1902 101),Z6954,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2870,(R Z7504 u104 104),Z2870,Z2870⟩,Z3756⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4142,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1220 8),Z6084,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z2322 101),(R (R Z7088 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R Z7738 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4394,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1427 91),(R (R Z6468 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2557,(R (R Z7231 u44 44) u108 108),Z2557,Z2557⟩,⟨Z3293,(R (R Z7824 u44 44) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z765,Z4612,Z765,Z765⟩,⟨Z1652,Z6885,Z1652,Z1652⟩,⟨Z2700,Z7388,Z2700,Z2700⟩,Z3570⟩,⟨⟨(R u91 Z980 91),(R Z5412 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6993 u98 98) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u57 Z2918 57),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1035 68),(R Z5764 u120 120),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u8 Z2029 8),(R Z7014 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u57 Z2950 57),Z7564,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4190,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u94 Z1345 94),(R (R Z6206 u44 44) u108 108),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2377,(R Z7134 u98 98),Z2377,Z2377⟩,⟨(R u94 Z3200 94),(R Z7764 u98 98),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z675,Z4470,Z675,Z675⟩,⟨(R u94 Z1539 94),(R Z6556 u98 98),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2630,(R (R Z7272 u44 44) u108 108),Z2630,Z2630⟩,Z3372⟩,⟨⟨(R u8 Z792 8),(R Z4678 u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1813,(R Z6909 u104 104),Z1813,Z1813⟩,⟨(R Z2800 u120 120),(R (R (R Z7446 u44 44) u98 98) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4052,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 (R Z1144 u85 85) 86),Z5850,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨Z2137,Z7033,Z2137,Z2137⟩,⟨(R u121 Z2982 121),Z7658,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z501,Z4230,Z501,Z501⟩,⟨(R u91 Z1382 91),(R Z6310 u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,(R (R Z7156 u44 44) u108 108),Z2427,Z2427⟩,⟨Z3257,(R (R Z7781 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z706,Z4526,Z706,Z706⟩,⟨(R u27 Z1571 27),(R Z6618 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2655,(R Z7333 u98 98),Z2655,Z2655⟩,Z3437⟩,⟨⟨(R Z825 u72 72),(R Z4716 u120 120),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 Z1889 101),(R Z6938 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2857 u120 120),(R Z7467 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3703⟩⟩,⟨⟨⟨(R u8 Z258 8),Z4110,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1198 u85 85),Z6056,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2222,Z7068,Z2222,Z2222⟩,⟨Z3089,Z7675,Z3089,Z3089⟩⟩,⟨⟨(R u91 Z555 91),Z4288,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),Z6384,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7194 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3274,(R Z7808 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z745,Z4572,Z745,Z745⟩,⟨Z1631,Z6662,Z1631,Z1631⟩,⟨Z2681,(R Z7362 u104 104),Z2681,Z2681⟩,Z3512⟩,⟨⟨(R u86 Z910 86),(R Z5179 u120 120),(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R u37 Z1907 37),Z6958,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2874,Z7508,Z2874,Z2874⟩,Z3780⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4154,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u86 Z1229 86),(R Z6130 u98 98),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2336,Z7094,Z2336,Z2336⟩,⟨Z3155,(R (R Z7744 u98 98) u104 104),Z3155,Z3155⟩⟩,⟨⟨(R Z614 u108 108),Z4404,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1447,Z6476,Z1447,Z1447⟩,⟨Z2562,Z7236,Z2562,Z2562⟩,⟨Z3302,(R (R Z7830 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z772,Z4626,Z772,Z772⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6891 u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7401 u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3577⟩,⟨⟨Z1002,(R Z5676 u120 120),Z1002,Z1002⟩,⟨(R u37 Z1961 37),(R Z6997 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2932 121),(R Z7543 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1014 u4 4),Z5735,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1972 37),(R (R Z7002 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),(R (R Z7548 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u8 Z368 8),Z4166,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6140 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z7112,Z2345,Z2345⟩,⟨(R Z3181 u30 30),(R (R (R Z7749 u44 44) u98 98) u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z640 u5 5),Z4424,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1483 94),Z6488,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2588 u98 98),(R Z7254 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3314 u120 120),Z7843,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z777,Z4652,Z777,Z777⟩,⟨Z1726,Z6896,Z1726,Z1726⟩,⟨Z2753,(R Z7424 u98 98),Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5783 u120 120),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u57 Z2070 57),(R (R Z7019 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2955 57),(R Z7646 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z472,Z4204,Z472,Z472⟩,⟨(R u27 Z1363 27),Z6238,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2382,Z7143,Z2382,Z2382⟩,⟨Z3205,(R Z7770 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z684,Z4492,Z684,Z684⟩,⟨(R u94 Z1545 94),(R Z6570 u104 104),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2644,Z7280,Z2644,Z2644⟩,Z3380⟩,⟨⟨Z804,Z4686,Z804,Z804⟩,⟨Z1819,Z6917,Z1819,Z1819⟩,⟨Z2824,(R Z7451 u98 98),Z2824,Z2824⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1164 21),(R Z5863 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z7045 u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7664 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z511 u66 66),Z4242,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1388 91),(R (R Z6324 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2437,Z7167,Z2437,Z2437⟩,⟨Z3263,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u94 Z711 94),(R Z4538 u120 120),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1591 91),(R (R Z6632 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2661,Z7338,Z2661,Z2661⟩,Z3456⟩,⟨⟨Z830,Z4728,Z830,Z830⟩,⟨(R u101 Z1894 101),Z6945,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2863,(R (R Z7472 u44 44) u108 108),Z2863,Z2863⟩,Z3739⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4122,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1207 8),(R Z6072 u104 104),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2299,(R (R Z7075 u44 44) u108 108),Z2299,Z2299⟩,⟨(R Z3102 u108 108),Z7683,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z586 u4 4),Z4304,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1404 27),(R Z6454 u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),(R Z7207 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3279,(R Z7815 u104 104),Z3279,Z3279⟩⟩,⟨⟨Z755,Z4592,Z755,Z755⟩,⟨Z1642,Z6692,Z1642,Z1642⟩,⟨Z2689,(R Z7373 u104 104),Z2689,Z2689⟩,Z3525⟩,⟨⟨(R u27 Z941 27),(R Z5386 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1912 37),Z6976,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2879,(R (R (R Z7524 u44 44) u98 98) u108 108),Z2879,Z2879⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1025 68),(R Z5748 u120 120),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1996 101),Z7007,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2943 121),Z7553,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),(R Z4176 u120 120),(R u8 (R Z378 u4 4) 8),(R u8 (R Z378 u4 4) 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6180,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2353,Z7116,Z2353,Z2353⟩,⟨Z3192,(R (R (R Z7753 u44 44) u98 98) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z666,Z4446,Z666,Z666⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z6540 u98 98) u104 104),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R Z2593 u98 98),(R (R (R Z7265 u44 44) u104 104) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3321⟩,⟨⟨Z783,(R Z4660 u120 120),Z783,Z783⟩,⟨Z1737,Z6900,Z1737,Z1737⟩,⟨Z2774,Z7428,Z2774,Z2774⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u86 Z1135 86) 94),Z5838,(R u94 (R u86 Z1135 86) 94),(R u94 (R u86 Z1135 86) 94)⟩,⟨(R u121 Z2100 121),Z7023,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2975 121),(R Z7650 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z481,Z4212,Z481,Z481⟩,⟨(R u27 Z1372 27),(R Z6262 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2403,(R Z7149 u104 104),Z2403,Z2403⟩,⟨Z3234,(R Z7774 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z698,Z4504,Z698,Z698⟩,⟨(R u27 Z1554 27),Z6584,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2648,(R (R Z7300 u44 44) u108 108),Z2648,Z2648⟩,Z3412⟩,⟨⟨Z810,(R Z4696 u120 120),Z810,Z810⟩,⟨(R u68 Z1854 68),(R Z6924 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2831,Z7457,Z2831,Z2831⟩,Z3668⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4080,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1183,Z5872,Z1183,Z1183⟩,⟨Z2181,Z7053,Z2181,Z2181⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7668 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4250,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1392 91),Z6356,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2444,(R Z7178 u98 98),Z2444,Z2444⟩,⟨Z3267,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3267,Z3267⟩⟩,⟨⟨Z715,Z4546,Z715,Z715⟩,⟨(R u91 Z1598 91),(R (R Z6642 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2665,(R Z7353 u98 98),Z2665,Z2665⟩,Z3488⟩,⟨⟨(R Z878 u85 85),(R Z5043 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1898 101),(R Z6951 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2867,Z7488,Z2867,Z2867⟩,Z3749⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4134,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1211 8),(R (R Z6076 u44 44) u108 108),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z2311 101),Z7083,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),(R Z7735 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4376,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1424 91),(R Z6462 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2542,(R Z7228 u98 98),Z2542,Z2542⟩,⟨Z3283,(R (R Z7820 u44 44) u108 108),Z3283,Z3283⟩⟩,⟨⟨Z760,Z4600,Z760,Z760⟩,⟨(R u94 Z1647 94),Z6710,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2696 u120 120),(R (R Z7377 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3566⟩,⟨⟨(R u91 Z971 91),Z5405,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1939 101),Z6980,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2884,(R Z7531 u104 104),Z2884,Z2884⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1031 68),Z5752,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z2000 101),(R Z7011 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2947 57),Z7558,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1329 u30 30),(R Z6196 u98 98),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2368,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2368,Z2368⟩,⟨(R u94 Z3197 94),(R Z7759 u98 98),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z671,Z4460,Z671,Z671⟩,⟨(R u94 Z1536 94),(R Z6550 u98 98),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2616,(R Z7269 u104 104),Z2616,Z2616⟩,Z3337⟩,⟨⟨(R u8 Z788 8),Z4668,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1787,Z6905,Z1787,Z1787⟩,⟨(R Z2778 u22 22),Z7432,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3947,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 (R u86 Z1139 86) 94),(R Z5847 u120 120),(R u94 (R u86 Z1139 86) 94),(R u94 (R u86 Z1139 86) 94)⟩,⟨Z2117,Z7029,Z2117,Z2117⟩,⟨(R u121 Z2979 121),Z7654,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z488,Z4224,Z488,Z488⟩,⟨(R u91 Z1379 91),Z6280,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2417,(R (R Z7153 u44 44) u108 108),Z2417,Z2417⟩,⟨Z3245,(R (R Z7778 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨Z702,Z4516,Z702,Z702⟩,⟨(R u27 Z1564 27),(R Z6606 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2652,(R Z7310 u98 98),Z2652,Z2652⟩,Z3432⟩,⟨⟨Z819,(R Z4710 u120 120),Z819,Z819⟩,⟨(R u37 Z1880 37),Z6931,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2854 u120 120),(R Z7463 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4100,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1195 u85 85),Z6044,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2219 u108 108),Z7062,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7672 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z548 91),Z4268,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),(R Z6372 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2465,Z7186,Z2465,Z2465⟩,⟨Z3271,(R Z7805 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z726,Z4564,Z726,Z726⟩,⟨(R Z1628 u30 30),Z6656,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2675,(R Z7357 u98 98),Z2675,Z2675⟩,Z3508⟩,⟨⟨(R Z904 u22 22),(R Z5144 u120 120),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1903 101),Z6955,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2871,(R (R Z7505 u44 44) u108 108),Z2871,Z2871⟩,Z3763⟩⟩,⟨⟨⟨Z352,Z4144,Z352,Z352⟩,⟨(R u8 Z1221 8),Z6110,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2329,Z7089,Z2329,Z2329⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u68 Z602 68),Z4396,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1428 91),Z6470,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2558,Z7232,Z2558,Z2558⟩,⟨Z3296,(R (R Z7825 u44 44) u108 108),Z3296,Z3296⟩⟩,⟨⟨Z768,Z4614,Z768,Z768⟩,⟨Z1657,Z6886,Z1657,Z1657⟩,⟨(R u37 Z2703 37),Z7392,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3572⟩,⟨⟨Z985,(R Z5555 u120 120),Z985,Z985⟩,⟨Z1958,(R (R (R Z6994 u44 44) u98 98) u108 108),Z1958,Z1958⟩,⟨(R u57 Z2929 57),(R Z7540 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z5768,Z1037,Z1037⟩,⟨(R u8 Z2030 8),(R Z7015 u104 104),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u57 Z2951 57),Z7566,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4192,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1350 94),Z6216,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2378,(R Z7135 u98 98),Z2378,Z2378⟩,⟨Z3201,(R Z7765 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z676,Z4472,Z676,Z676⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z6558 u98 98),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2632,(R (R Z7273 u44 44) u108 108),Z2632,Z2632⟩,Z3373⟩,⟨⟨(R u8 Z794 8),(R Z4679 u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1814,(R (R Z6910 u44 44) u108 108),Z1814,Z1814⟩,⟨Z2806,(R Z7447 u98 98),Z2806,Z2806⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4054,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1148,Z5851,Z1148,Z1148⟩,⟨(R Z2138 u44 44),Z7036,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2998,(R (R (R Z7660 u44 44) u104 104) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z506 u66 66),Z4232,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1383 91),(R Z6312 u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2429,(R (R Z7157 u44 44) u108 108),Z2429,Z2429⟩,⟨Z3258,Z7787,Z3258,Z3258⟩⟩,⟨⟨(R u94 Z707 94),Z4528,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1584 91),(R Z6622 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2656,Z7334,Z2656,Z2656⟩,Z3441⟩,⟨⟨Z826,(R Z4720 u120 120),Z826,Z826⟩,⟨(R u101 Z1890 101),(R (R Z6939 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2858,(R (R Z7468 u44 44) u108 108),Z2858,Z2858⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4112,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,⟨Z1199,(R Z6062 u98 98),Z1199,Z1199⟩,⟨Z2276,Z7070,Z2276,Z2276⟩,⟨Z3096,Z7676,Z3096,Z3096⟩⟩,⟨⟨(R u91 Z557 91),Z4290,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z6392,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7196,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3275,(R Z7810 u104 104),Z3275,Z3275⟩⟩,⟨⟨Z751,(R Z4576 u120 120),Z751,Z751⟩,⟨(R Z1632 u30 30),Z6664,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2682,(R (R Z7363 u44 44) u108 108),Z2682,Z2682⟩,Z3517⟩,⟨⟨(R u86 Z920 86),(R Z5273 u120 120),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u37 Z1908 37),(R Z6972 u98 98),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2875,Z7509,Z2875,Z2875⟩,Z3783⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4156,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1232,(R Z6132 u98 98),Z1232,Z1232⟩,⟨Z2339,(R Z7108 u98 98),Z2339,Z2339⟩,⟨Z3158,(R (R Z7745 u98 98) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z621,(R Z4408 u120 120),Z621,Z621⟩,⟨(R u21 Z1461 21),Z6478,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2563,(R (R Z7249 u98 98) u104 104),Z2563,Z2563⟩,⟨Z3303,(R (R Z7831 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z773,(R Z4636 u120 120),Z773,Z773⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6892,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7403 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3578⟩,⟨⟨Z1004,Z5711,Z1004,Z1004⟩,⟨(R u37 Z1962 37),(R Z6998 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2933 121),(R Z7544 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1015 u4 4),Z5736,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1973 37),Z7003,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),(R (R Z7549 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u8 Z369 8),Z4168,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6142 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,Z7113,Z2348,Z2348⟩,⟨(R Z3183 u30 30),(R (R (R Z7750 u44 44) u98 98) u108 108),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z643 u5 5),Z4428,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1499 u85 85),(R Z6534 u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2590 u98 98),(R Z7257 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R Z3315 u120 120),Z7848,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z778,Z4656,Z778,Z778⟩,⟨Z1733,Z6897,Z1733,Z1733⟩,⟨Z2755,Z7425,Z2755,Z2755⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u86 Z1132 86) 94),(R Z5785 u120 120),(R u94 (R u86 Z1132 86) 94),(R u94 (R u86 Z1132 86) 94)⟩,⟨Z2086,(R (R Z7020 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u57 Z2956 57),(R Z7647 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z475,Z4206,Z475,Z475⟩,⟨(R u27 Z1364 27),Z6240,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2385,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2385,Z2385⟩,⟨Z3211,(R Z7771 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z686,Z4496,Z686,Z686⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6572 u104 104),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2645,Z7281,Z2645,Z2645⟩,Z3382⟩,⟨⟨Z806,Z4688,Z806,Z806⟩,⟨Z1821,Z6920,Z1821,Z1821⟩,⟨Z2827,(R Z7452 u98 98),Z2827,Z2827⟩,Z3663⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4074,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1180,(R Z5869 u120 120),Z1180,Z1180⟩,⟨(R Z2168 u98 98),(R (R Z7046 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7665 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z512,Z4244,Z512,Z512⟩,⟨(R u91 Z1389 91),Z6325,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2438,Z7170,Z2438,Z2438⟩,⟨Z3264,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z712,(R Z4540 u120 120),Z712,Z712⟩,⟨(R u91 Z1592 91),(R (R Z6636 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2662,Z7339,Z2662,Z2662⟩,Z3460⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4730,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1895 101),Z6947,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2864,Z7476,Z2864,Z2864⟩,Z3742⟩⟩,⟨⟨⟨(R u8 Z310 8),Z4124,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1208,(R (R Z6073 u44 44) u108 108),Z1208,Z1208⟩,⟨(R u101 Z2304 101),Z7076,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3103 u108 108),Z7685,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4308,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1421 91),(R Z6456 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2523 121),Z7209,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3280,(R Z7816 u104 104),Z3280,Z3280⟩⟩,⟨⟨Z757,Z4594,Z757,Z757⟩,⟨(R u94 Z1643 94),Z6694,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2693,(R Z7374 u104 104),Z2693,Z2693⟩,Z3545⟩,⟨⟨(R u27 Z945 27),(R Z5399 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1913 37),Z6977,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2880,(R Z7525 u98 98),Z2880,Z2880⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1027 68),(R Z5749 u120 120),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1997 101),Z7008,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2944 121),Z7554,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z4178,(R u8 (R Z379 u4 4) 8),(R u8 (R Z379 u4 4) 8)⟩,⟨Z1307,Z6186,Z1307,Z1307⟩,⟨Z2354,Z7117,Z2354,Z2354⟩,⟨(R u94 Z3193 94),(R Z7755 u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z668,Z4448,Z668,Z668⟩,⟨(R u94 Z1533 94),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2594,(R Z7266 u104 104),Z2594,Z2594⟩,Z3325⟩,⟨⟨Z784,Z4662,Z784,Z784⟩,⟨Z1765,Z6901,Z1765,Z1765⟩,⟨(R Z2775 u22 22),Z7429,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 (R u86 Z1136 86) 94),(R Z5839 u120 120),(R u94 (R u86 Z1136 86) 94),(R u94 (R u86 Z1136 86) 94)⟩,⟨(R u121 Z2102 121),Z7025,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2976 121),(R Z7651 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z483,Z4214,Z483,Z483⟩,⟨(R u27 Z1374 27),(R Z6263 u104 104),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2404,(R Z7150 u104 104),Z2404,Z2404⟩,⟨Z3239,(R Z7775 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z699,Z4506,Z699,Z699⟩,⟨(R u27 Z1558 27),Z6592,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2649,Z7301,Z2649,Z2649⟩,Z3413⟩,⟨⟨Z813,Z4700,Z813,Z813⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6925 u44 44) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2845,Z7459,Z2845,Z2845⟩,Z3670⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4088,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1184,Z6030,Z1184,Z1184⟩,⟨(R Z2193 u44 44),Z7056,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3052,(R (R Z7669 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z541 91),Z4252,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1393 91),(R Z6362 u98 98),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2449,(R Z7180 u104 104),Z2449,Z2449⟩,⟨Z3268,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3268,Z3268⟩⟩,⟨⟨(R u94 Z717 94),Z4548,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1606,(R (R Z6644 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2666,(R (R Z7354 u98 98) u104 104),Z2666,Z2666⟩,Z3491⟩,⟨⟨Z883,Z5077,Z883,Z883⟩,⟨(R u101 Z1899 101),(R (R Z6952 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2868,(R Z7502 u98 98),Z2868,Z2868⟩,Z3750⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4136,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1218 8),Z6078,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2317 101),(R Z7085 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3117 57),(R Z7736 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4380,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1425 91),(R Z6464 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2553,Z7229,Z2553,Z2553⟩,⟨Z3284,(R (R Z7821 u44 44) u108 108),Z3284,Z3284⟩⟩,⟨⟨Z761,Z4604,Z761,Z761⟩,⟨(R u94 Z1648 94),Z6712,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2698 u120 120),(R (R Z7378 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3568⟩,⟨⟨(R u91 Z973 91),(R Z5408 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1940 101),Z6981,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2885,Z7533,Z2885,Z2885⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1032 68),Z5755,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u8 Z2021 8),(R Z7012 u104 104),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R u57 Z2948 57),Z7562,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4186,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1330 u30 30),(R Z6202 u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2371,(R Z7131 u98 98),Z2371,Z2371⟩,⟨Z3198,(R Z7760 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z672,Z4464,Z672,Z672⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z6552 u98 98),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2626,(R Z7270 u104 104),Z2626,Z2626⟩,Z3339⟩,⟨⟨Z789,Z4672,Z789,Z789⟩,⟨Z1788,(R Z6907 u98 98),Z1788,Z1788⟩,⟨(R Z2779 u22 22),(R Z7444 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1140 86),(R Z5848 u120 120),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2126,Z7031,Z2126,Z2126⟩,⟨(R u121 Z2980 121),Z7655,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z497,Z4226,Z497,Z497⟩,⟨(R u91 Z1380 91),Z6282,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,(R (R Z7154 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3246,(R (R Z7779 u44 44) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u94 Z703 94),Z4520,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1565 27),(R Z6610 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2653,(R Z7312 u104 104),Z2653,Z2653⟩,Z3433⟩,⟨⟨Z822,(R Z4712 u120 120),Z822,Z822⟩,⟨(R u37 Z1885 37),Z6934,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2855 u120 120),(R Z7464 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3694⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4104,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1196 u85 85),Z6046,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2220 u108 108),Z7064,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3076 u44 44),Z7673,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u91 Z550 91),Z4272,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1397 27),(R (R Z6374 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2471,Z7190,Z2471,Z2471⟩,⟨Z3272,(R Z7806 u104 104),Z3272,Z3272⟩⟩,⟨⟨Z728,Z4566,Z728,Z728⟩,⟨(R Z1629 u30 30),Z6658,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2676,(R Z7358 u98 98),Z2676,Z2676⟩,Z3509⟩,⟨⟨(R Z906 u22 22),(R Z5161 u120 120),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1904 101),Z6956,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2872,Z7506,Z2872,Z2872⟩,Z3775⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4146,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1223 u22 22),Z6122,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2330,Z7091,Z2330,Z2330⟩,⟨(R u121 Z3143 121),(R (R Z7742 u98 98) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u68 Z605 68),Z4398,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1429 91),Z6472,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2560,Z7234,Z2560,Z2560⟩,⟨Z3297,(R (R Z7826 u44 44) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z770,Z4616,Z770,Z770⟩,⟨Z1659,Z6887,Z1659,Z1659⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7397,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3574⟩,⟨⟨Z989,(R Z5634 u120 120),Z989,Z989⟩,⟨(R u37 Z1959 37),(R Z6995 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2930 121),(R Z7541 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5775 u120 120),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u8 Z2031 8),(R (R Z7016 u44 44) u108 108),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u57 Z2952 57),(R Z7643 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z459,Z4198,Z459,Z459⟩,⟨(R u94 Z1351 94),Z6218,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2379,(R Z7137 u104 104),Z2379,Z2379⟩,⟨(R u94 Z3202 94),(R Z7766 u98 98),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z678,Z4486,Z678,Z678⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6560 u98 98),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2639,(R (R Z7275 u44 44) u108 108),Z2639,Z2639⟩,Z3375⟩,⟨⟨(R u8 Z795 8),(R Z4680 u120 120),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1815,Z6911,Z1815,Z1815⟩,⟨Z2811,(R Z7448 u98 98),Z2811,Z2811⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4056,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u21 Z1151 21),(R Z5853 u120 120),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2162,Z7037,Z2162,Z2162⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7661 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z507 u66 66),Z4236,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1384 91),Z6314,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2430,Z7159,Z2430,Z2430⟩,⟨Z3259,Z7789,Z3259,Z3259⟩⟩,⟨⟨Z708,Z4530,Z708,Z708⟩,⟨(R u91 Z1585 91),(R Z6624 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2658,(R Z7335 u104 104),Z2658,Z2658⟩,Z3446⟩,⟨⟨(R Z827 u72 72),Z4722,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1891 101),Z6940,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2860,(R (R Z7469 u44 44) u108 108),Z2860,Z2860⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4114,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R Z1200 u85 85),(R Z6064 u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2278 37),(R Z7072 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3099 u108 108),Z7678,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z558 91),Z4292,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z6394,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7199,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3276,(R Z7812 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z752,Z4580,Z752,Z752⟩,⟨(R u94 Z1634 94),Z6674,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2683,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2683,Z2683⟩,Z3519⟩,⟨⟨(R u86 Z922 86),Z5376,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u37 Z1909 37),Z6973,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2876,Z7510,Z2876,Z2876⟩,Z3784⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4160,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u86 Z1238 86),(R Z6137 u104 104),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2341,Z7109,Z2341,Z2341⟩,⟨Z3160,(R (R Z7746 u98 98) u104 104),Z3160,Z3160⟩⟩,⟨⟨Z628,Z4412,Z628,Z628⟩,⟨(R u21 Z1467 21),Z6480,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2568,(R (R (R Z7250 u44 44) u98 98) u108 108),Z2568,Z2568⟩,⟨Z3309,Z7833,Z3309,Z3309⟩⟩,⟨⟨Z774,Z4640,Z774,Z774⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6893 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2729 101),(R (R Z7404 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3589⟩,⟨⟨Z1011,Z5719,Z1011,Z1011⟩,⟨(R u37 Z1969 37),(R Z6999 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2934 121),(R Z7545 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27798 ok27798)
