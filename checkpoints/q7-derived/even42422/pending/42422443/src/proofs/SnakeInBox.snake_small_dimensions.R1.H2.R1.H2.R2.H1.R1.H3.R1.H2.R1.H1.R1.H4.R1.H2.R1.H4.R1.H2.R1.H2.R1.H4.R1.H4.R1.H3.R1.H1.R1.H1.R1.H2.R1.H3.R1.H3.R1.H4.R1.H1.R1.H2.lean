import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s21192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135033563021803622) (lf 57349) (lf 57349)) (node (lf 1071953480082833550) (lf 135804450734092) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104419007622332438) (lf 7305703371390492999706) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9372081034554964132026)) (node (node (lf 221195) (lf 86868935376926) (lf 221195) (lf 221195)) (node (lf 1515577) (lf 1062924286097981448) (lf 1515577) (lf 1515577)) (node (lf 8265145767599913156766) (lf 130856782774366) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358969537)) (node (node (lf 8043618172539877081226) (lf 9298023798844391161900) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 1153006175592333324) (lf 12819325103) (lf 12819325103)) (lf 7584129065) (lf 3342667)) (node (node (lf 6641602578041397330052) (lf 9372081002112122585152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794253) (lf 7305793436785970806798) (lf 1794253) (lf 1794253)) (lf 1007699) (lf 1144021519011135528))) (node (node (node (lf 1335443) (lf 7084324427007554584600) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333678124) (lf 1112496870032703508) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16711950489) (lf 8781713113267584204826) (lf 16711950489) (lf 16711950489)) (lf 139104664527037)) (node (node (lf 1450121) (lf 9150359772062875484200) (lf 1450121) (lf 1450121)) (node (lf 16711622825) (lf 9445426594857286320136) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 8117450201319434911804) (lf 17248821469) (lf 17248821469)) (lf 3293449)) (node (node (lf 6241296397) (lf 9298167914032467279916) (lf 6241296397) (lf 6241296397)) (node (lf 106115557171377) (lf 15838576652) (lf 106115557171377) (lf 106115557171377)) (lf 16040943843) (lf 3195245)) (node (node (lf 15503581351) (lf 136347495825480) (lf 15503581351) (lf 15503581351)) (node (lf 14832738501) (lf 90169885884436) (lf 14832738501) (lf 14832738501)) (lf 1728691) (lf 1116999922052169780))) (node (node (node (lf 13221568645) (lf 864774698855563288) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 13154803780) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 8191345250811324891172) (lf 14698569883) (lf 14698569883)) (lf 140203773386943)) (node (node (lf 954846693886673028) (lf 1116985074618269736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094124085) (lf 8707745983091911983112) (lf 4094124085) (lf 4094124085)) (node (lf 134706081079493) (lf 9445795924111591833670) (lf 134706081079493) (lf 134706081079493)) (lf 3195173)) (node (node (lf 999903581552459926) (lf 9150593962542034059310) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 1062957271447273484) (lf 1613893) (lf 1613893)) (lf 1135037413930598572) (lf 3219847)) (node (node (lf 828759099802173604) (lf 1144037459111051360) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13893165199) (lf 8781442893991406600212) (lf 13893165199) (lf 13893165199)) (lf 16980549845) (lf 1116999922857476160))) (node (node (node (lf 7305658333200028598407) (lf 756691606333358110) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002839869819446395028) (lf 999920075568562268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135030266232471756) (lf 122058407919676) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 70927023611969)) (node (node (lf 1677910025) (lf 9372062974519473537064) (lf 1677910025) (lf 1677910025)) (node (lf 139101174472885) (lf 792714901499052044) (lf 139101174472885) (lf 139101174472885)) (lf 1108016365720846502) (lf 3359035)) (node (node (lf 15235080355) (lf 1116998268757803072) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 1153052355081388044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1144045712696983758) (lf 1144021517937393688)) (node (node (lf 130304007577765) (lf 806222407751811080) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262509764628) (lf 8707863083279293595668) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17249018101) (lf 1144030866671910996)))) (node (node (node (node (lf 1106053) (lf 139651063988336) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 140749501890572) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 7231970438291049119770) (lf 14967038103) (lf 14967038103)) (lf 114852675792889672658288700)) (node (node (lf 1171471) (lf 9150593953745941037086) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 7231763262812585050120) (lf 8120639541) (lf 8120639541)) (node (lf 9371950412022486253726) (lf 8707709976285125509168) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141303956119745)) (node (node (lf 761883) (lf 94565516771372) (lf 761883) (lf 761883)) (node (lf 17114325167) (lf 882795691481792524) (lf 17114325167) (lf 17114325167)) (lf 8121098313) (lf 3408215)) (node (node (lf 8412526040113556504708) (lf 1144031961552699464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794255) (lf 8781541969884674048014) (lf 1794255) (lf 1794255)) (lf 2007267) (lf 107213927022636))) (node (node (node (lf 872488965) (lf 9371720692151699734552) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 1062947928283119636) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354475966616) (lf 120957285662756) (lf 136354475966616) (lf 136354475966616)) (lf 9445872513900345131196)) (node (node (lf 14161191059) (lf 8264925063722461151272) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 103363220307976) (lf 138001394393243) (lf 138001394393243)) (node (lf 15504023779) (lf 8117459212916736180292) (lf 15504023779) (lf 15504023779)) (lf 3244301)) (node (node (lf 6375596059) (lf 1144008871808729132) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 891809487940616204) (lf 869299194305118384) (lf 869299194305118384)) (lf 62129722662957) (lf 3162479)) (node (node (lf 26940786647049) (lf 1144050653250650184) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 107762072190996) (lf 6375989319) (lf 6375989319)) (lf 8121131061) (lf 954870335869190202))) (node (node (node (lf 1105927) (lf 1143997876692123672) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 1112496871911751728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389369947) (lf 8707863092075386617892) (lf 8389369947) (lf 8389369947)) (lf 9445881518900173848766)) (node (node (lf 954862087250813060) (lf 9150593959243499175976) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 68723839311925) (lf 8781541966586139164680) (lf 68723839311925) (lf 68723839311925)) (node (lf 1099008066820260036) (lf 9445795936206219739228) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178801)) (node (node (lf 532511) (lf 7084387492795500675124) (lf 532511) (lf 532511)) (node (lf 97926681115941660810297348) (lf 999907975236206604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 3383707)) (node (node (lf 828759099802157192) (lf 1035953266137808996) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1843407) (lf 8707709960891962720276) (lf 1843407) (lf 1843407)) (lf 16443416757) (lf 125357412614216))) (node (node (node (lf 9740205143286557491204) (lf 7895981169550786134046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1515687) (lf 1071978769118249054) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 120959433146436) (lf 69825498701855) (lf 69825498701855)) (lf 70926889525345)) (node (node (lf 101715094446217) (lf 8264925065921484406828) (lf 101715094446217) (lf 101715094446217)) (node (lf 9298023808194401697964) (lf 990873288056143884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7584145509) (lf 3195205)) (node (node (lf 55528894308389) (lf 963875880890449984) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 6493947546356924235790) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1144045712428351662) (lf 1008893187278503966)) (node (node (lf 129754184655012) (lf 1153019920025387016) (lf 129754184655012) (lf 129754184655012)) (node (lf 121510330785941) (lf 6493992588950267789338) (lf 121510330785941) (lf 121510330785941)) (lf 8389615723) (lf 1026943873429831776)))) (node (node (node (node (lf 1597573) (lf 7084261376612771282968) (lf 1597573) (lf 1597573)) (node (lf 62125695688745) (lf 882803942785318926) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711868629) (lf 8117459189826991996954) (lf 16711868629) (lf 16711868629)) (lf 139105067180253)) (node (node (lf 10671480967) (lf 1144001175227334686) (lf 10671480967) (lf 10671480967)) (node (lf 12953526453) (lf 6493920521460625080328) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 8781532981377116962864) (lf 8657838175) (lf 8657838175)) (lf 1157563659344150720)) (node (node (lf 4093861901) (lf 8412670155297269645356) (lf 4093861901) (lf 4093861901)) (node (lf 4362592305) (lf 1062939679260966924) (lf 4362592305) (lf 4362592305)) (lf 13282196226605658701896) (lf 3162463)) (node (node (lf 6912548903) (lf 1144037459110920264) (lf 6912548903) (lf 6912548903)) (node (lf 1925315) (lf 84672327663636) (lf 1925315) (lf 1925315)) (lf 2023651) (lf 1116999921515298860))) (node (node (node (lf 1409392645) (lf 9297942723055982067736) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766697) (lf 882803943590625306) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087579) (lf 7231916400593078714404) (lf 6376087579) (lf 6376087579)) (lf 9445872510601273245884)) (node (node (lf 3556974613) (lf 864783494948585512) (lf 3556974613) (lf 3556974613)) (node (lf 1126003273486450842) (lf 129751499767816) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 9445723865418042146884) (lf 1876069) (lf 1876069)) (lf 3211535)) (node (node (lf 122606218076311) (lf 1008901980485648430) (lf 122606218076311) (lf 122606218076311)) (node (lf 1153027620231119024) (lf 1071953475719790604) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13429734148749317144620) (lf 3342703)) (node (node (lf 3288670217) (lf 9298167936022699835476) (lf 3288670217) (lf 3288670217)) (node (lf 6375989263) (lf 129752305074196) (lf 6375989263) (lf 6375989263)) (lf 7852564565) (lf 107215269199936))) (node (node (node (lf 10134560903) (lf 1116976278525575192) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447573) (lf 891820490371940420) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389369941) (lf 108863462883376) (lf 8389369941) (lf 8389369941)) (lf 70927023841393)) (node (node (lf 10671562903) (lf 1026913081534218280) (lf 10671562903) (lf 10671562903)) (node (lf 8389107757) (lf 8707863076682223829000) (lf 8389107757) (lf 8389107757)) (lf 9003074083391570215076) (lf 3375413)) (node (node (lf 6510092319) (lf 1144013269854912564) (lf 6510092319) (lf 6510092319)) (node (lf 954875284410613892) (lf 999920069864292364) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826438291503) (lf 864774700667502616)) (node (node (lf 59926672416805) (lf 1117019159479058534) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150867) (lf 8781532965983954173972) (lf 14430150867) (lf 14430150867)) (lf 974951) (lf 138551552344136))) (node (node (node (lf 9740205152083657170948) (lf 7084333437505344225310) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1466535) (lf 693629111150673928) (lf 1466535) (lf 1466535)) (node (lf 140202833862875) (lf 140750642741316) (lf 140202833862875) (lf 140202833862875)) (lf 70926621089857)) (node (node (lf 1269787) (lf 9297969755648862617644) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 10334978060) (lf 4228341791) (lf 4228341791)) (lf 8121098343) (lf 3162439)) (node (node (lf 95119098552483) (lf 9371954901322555981888) (lf 95119098552483) (lf 95119098552483)) (node (lf 40136939708425) (lf 7231862345302922264590) (lf 40136939708425) (lf 40136939708425)) (lf 8657969263) (lf 878296496611885096)) (node (node (lf 11142112670088899641358) (lf 135799618306060) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16443416773) (lf 103364428267546) (lf 16443416773) (lf 16443416773)) (lf 16980599019) (lf 1144037463741677664)))) (node (node (node (node (lf 1597575) (lf 6346436649659320827928) (lf 1597575) (lf 1597575)) (node (lf 62126769446957) (lf 1071955127135223822) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711868569) (lf 9445723842328297963546) (lf 16711868569) (lf 16711868569)) (lf 141304224653533)) (node (node (lf 7600842271574514024582) (lf 7084324435803647606824) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526441) (lf 84671522357256) (lf 12953526441) (lf 12953526441)) (node (lf 1843423) (lf 8707854091473201627184) (lf 1843423) (lf 1843423)) (lf 3383707)) (node (node (lf 761877) (lf 9371909854331165917228) (lf 761877) (lf 761877)) (node (lf 8657575985) (lf 13153894412) (lf 8657575985) (lf 8657575985)) (lf 7449976939) (lf 3342687)) (node (node (lf 11342766215) (lf 1144039658134208584) (lf 11342766215) (lf 11342766215)) (node (lf 8634058124478226382986) (lf 8117261028144852451348) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2056403) (lf 1116999921649516590))) (node (node (node (lf 4630683653) (lf 810731503327019032) (lf 4630683653) (lf 4630683653)) (node (lf 434227) (lf 1062947928685772826) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 8781442902787499622436) (lf 14832853147) (lf 14832853147)) (lf 141304358985951)) (node (node (lf 99516071190675) (lf 1008898681950765096) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738222026797) (lf 8117360100739585015816) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930162274341) (lf 8781641079862801956934) (lf 59930162274341) (lf 59930162274341)) (lf 3326223)) (node (node (lf 122606218043535) (lf 1116988373153153070) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 1062952873400696844) (lf 1614019) (lf 1614019)) (lf 139104127639725) (lf 3408249)) (node (node (lf 101716705222821) (lf 9298185957018279116896) (lf 101716705222821) (lf 101716705222821)) (node (lf 1958095) (lf 7305703368091958116372) (lf 1958095) (lf 1958095)) (lf 16712114405) (lf 1008913531800387648))) (node (node (node (lf 11208351879) (lf 6420223629252828135454) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460757) (lf 1062957276212330564) (lf 134702859460757) (lf 134702859460757)) (node (lf 1008927827197329612) (lf 140749300564016) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 70927023808609)) (node (node (lf 14429708439) (lf 1116985074618597416) (lf 14429708439) (lf 14429708439)) (node (lf 103916399665325) (lf 1152999578522468364) (lf 103916399665325) (lf 103916399665325)) (lf 131407143526599) (lf 3522869)) (node (node (lf 6510092313) (lf 1008911876090298432) (lf 6510092313) (lf 6510092313)) (node (lf 1630279) (lf 1062971565098647564) (lf 1630279) (lf 1630279)) (lf 140203773485287) (lf 83572212760600)) (node (node (lf 33538124849165) (lf 1144050653250650224) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 9445624759837960749076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023655) (lf 1008922877850550356))) (node (node (node (lf 11342651529) (lf 864777994706092062) (lf 11342651529) (lf 11342651529)) (node (lf 2023615) (lf 882780298318807048) (lf 2023615) (lf 2023615)) (node (lf 140202699612375) (lf 140750776959046) (lf 140202699612375) (lf 140202699612375)) (lf 141304359002361)) (node (node (lf 837756402512576650) (lf 864785691287486508) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575611) (lf 891797393312530444) (lf 12953575611) (lf 12953575611)) (lf 8121016361) (lf 3342663)) (node (node (lf 95119098552453) (lf 1135012667536048192) (lf 95119098552453) (lf 95119098552453)) (node (lf 876635) (lf 120955809267726) (lf 876635) (lf 876635)) (lf 7584194609) (lf 1035935127954047016)) (node (node (lf 131403384938639) (lf 103366105989132) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 129752707727386) (lf 134705007206549) (lf 134705007206549)) (lf 17114816731) (lf 1135032463510175844))))) (node (node (node (node (node (lf 286725) (lf 1144040762276560998) (lf 286725) (lf 286725)) (node (lf 1071961176731410574) (lf 122057803939852) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038163) (lf 8117360110635189665818) (lf 14967038163) (lf 14967038163)) (lf 2072701)) (node (node (lf 1171595) (lf 1116979577060130846) (lf 1171595) (lf 1171595)) (node (lf 4362543157) (lf 1071931485486940168) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194654) (lf 130857722298476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358772929)) (node (node (lf 221205) (lf 9371810775139363586092) (lf 221205) (lf 221205)) (node (lf 12819325087) (lf 11006148620) (lf 12819325087) (lf 12819325087)) (lf 8121000009) (lf 3391829)) (node (node (lf 8412526040113757855906) (lf 1008922871206674504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925325) (lf 8707745986390446866446) (lf 1925325) (lf 1925325)) (lf 111830139851395718072385586) (lf 878300894926897196))) (node (node (node (lf 1597587) (lf 7822194189957278826520) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333678120) (lf 990890334245060628) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136354475983060) (lf 96768029491236) (lf 136354475983060) (lf 136354475983060)) (lf 139104664395965)) (node (node (lf 11812323464) (lf 9297933724652820332584) (lf 11812323464) (lf 11812323464)) (node (lf 16711622809) (lf 90169080578056) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 8117459208518689669180) (lf 17248821469) (lf 17248821469)) (lf 3326217)) (node (node (lf 6241624077) (lf 9371954890327439704108) (lf 6241624077) (lf 6241624077)) (node (lf 141300197728441) (lf 15972810764) (lf 141300197728441) (lf 141300197728441)) (lf 16846282987) (lf 3244397)) (node (node (lf 8486285992611741450374) (lf 138546787516488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480325) (lf 8117306064141126238228) (lf 15906480325) (lf 15906480325)) (lf 9224480056518695862450) (lf 1135014320561684532))) (node (node (node (lf 11074183301) (lf 9298023787849274884120) (lf 11074183301) (lf 11074183301)) (node (lf 1466515) (lf 17181335680) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 8707854084876131860516) (lf 16846119067) (lf 16846119067)) (lf 9445881521099734106334)) (node (node (lf 954862087250813074) (lf 1134999473396187176) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723570860085) (lf 9445615746041636225032) (lf 68723570860085) (lf 68723570860085)) (node (lf 134706081079461) (lf 8707863122861712195676) (lf 134706081079461) (lf 134706081079461)) (lf 3227941)) (node (node (lf 999903581552459918) (lf 9371954891426951331886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042054213) (lf 1071964470836232204) (lf 55531042054213) (lf 55531042054213)) (lf 1067481769849749676) (lf 3416479)) (node (node (lf 792726454291169416) (lf 9298276029010826690656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 7231970434992514236436) (lf 16040845519) (lf 16040845519)) (lf 16980549813) (lf 1135014321366990912))) (node (node (node (lf 1122313) (lf 6641602572536254922782) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123072213014) (lf 1062970470351863900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 129754989428796) (lf 1826911) (lf 1826911)) (lf 70926889590897)) (node (node (lf 1677893641) (lf 9372080988917983051816) (lf 1677893641) (lf 1677893641)) (node (lf 139101174472877) (lf 846758097832804364) (lf 139101174472877) (lf 139101174472877)) (lf 1108012517094375590) (lf 3350935)) (node (node (lf 1017911383462019235) (lf 1135012667535720512) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98531217821735768159698950) (lf 81373390077966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1144045712696983726) (lf 878300893987373086)) (node (node (lf 130304812916909) (lf 12013600776) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832804051) (lf 9445732846229017837588) (lf 14832804051) (lf 14832804051)) (lf 16712114361) (lf 117660831318102)))) (node (node (node (node (lf 1138821) (lf 1135043458626453624) (lf 1138821) (lf 1138821)) (node (lf 35737416622125) (lf 140754065293324) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430036119) (lf 8117414153830718210074) (lf 14430036119) (lf 14430036119)) (lf 114852565098911132447113276)) (node (node (lf 9961593097067773902854) (lf 9371954882630858309662) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362543145) (lf 8707502788712033533960) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 7305793455477668479024) (lf 1843297) (lf 1843297)) (lf 1157564759124410592)) (node (node (lf 1812111373) (lf 1116987273641525292) (lf 1812111373) (lf 1812111373)) (node (lf 17114325151) (lf 891802890870751244) (lf 17114325151) (lf 17114325151)) (lf 8121098281) (lf 3490135)) (node (node (lf 8412526040113757855876) (lf 123152819290184) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925327) (lf 9445624756539425865742) (lf 1925327) (lf 1925327)) (lf 2007251) (lf 1026927928967725100))) (node (node (node (lf 1409359877) (lf 6641611576436974796824) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 1112518860265586708) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 122056797306916) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 14161240211) (lf 783718701655769128) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 107761266884616) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15772475619) (lf 9445624786226239815748) (lf 15772475619) (lf 15772475619)) (lf 3293453)) (node (node (lf 6375596047) (lf 9372062976718496792620) (lf 6375596047) (lf 6375596047)) (node (lf 9445602264933595545776) (lf 990888681219162124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68727060930605) (lf 3211631)) (node (node (lf 3288670245) (lf 1144052852273938504) (lf 3288670245) (lf 3288670245)) (node (lf 7449731143) (lf 108861583835156) (lf 7449731143) (lf 7449731143)) (lf 8389566565) (lf 107214866874426))) (node (node (node (lf 1006706695) (lf 1008889886931681304) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 1112510066051481648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057749) (lf 8781713118765142343716) (lf 68725987057749) (lf 68725987057749)) (lf 9408965512754617893054)) (node (node (lf 2080579607) (lf 9298167911833444024360) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311917) (lf 9445624753240890982408) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820260004) (lf 9445804943405474496604) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211569)) (node (node (lf 794655) (lf 9297996781644673400884) (lf 794655) (lf 794655)) (node (lf 11953940565910645915652) (lf 1062958370958917644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 69826572574827) (lf 3441023)) (node (node (lf 1417261) (lf 9150621013826612281444) (lf 1417261) (lf 1417261)) (node (lf 1843405) (lf 8781496937186935144468) (lf 1843405) (lf 1843405)) (lf 9298276040562678857908) (lf 126456924258376))) (node (node (node (lf 9740205152082650513412) (lf 8264916051025648255006) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1515671) (lf 1153043562411065438) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 122058944790596) (lf 69825364418591) (lf 69825364418591)) (lf 70926889525313)) (node (node (lf 10268876937) (lf 783720900679024684) (lf 10268876937) (lf 10268876937)) (node (lf 1135012671898730668) (lf 999880487445102604) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 8121016421) (lf 3227973)) (node (node (lf 88255274414894044227608610) (lf 1008911877164236864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 6936669404126758780942) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584211053) (lf 86870747643934)) (node (node (lf 129754989985965) (lf 1153057303420731400) (lf 129754989985965) (lf 129754989985965)) (node (lf 14832804037) (lf 8707601877799440515098) (lf 14832804037) (lf 14832804037)) (lf 8389615675) (lf 123158389456992)))) (node (node (node (node (lf 1138823) (lf 711652308840333336) (lf 1138823) (lf 1138823)) (node (lf 62126769446959) (lf 990890333842407438) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150809) (lf 8781541976481743814682) (lf 14430150809) (lf 14430150809)) (lf 139105067180221)) (node (node (lf 11745222791) (lf 6420241649148895789096) (lf 11745222791) (lf 11745222791)) (node (lf 12416622761) (lf 7231790284410349322248) (lf 12416622761) (lf 12416622761)) (node (lf 8657838173) (lf 9445615768031868780592) (lf 8657838173) (lf 8657838173)) (lf 3252619)) (node (node (lf 6241345549) (lf 954857686519414828) (lf 6241345549) (lf 6241345549)) (node (lf 4362575921) (lf 1153011673150554124) (lf 4362575921) (lf 4362575921)) (lf 13282196226605658701864) (lf 3211615)) (node (node (lf 6912598055) (lf 1035953265466703944) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 6493947549655459119124) (lf 1925339) (lf 1925339)) (lf 2023635) (lf 1135014320024813612))) (node (node (node (lf 2483134469) (lf 9371729699350954491928) (lf 2483134469) (lf 2483134469)) (node (lf 12953460909) (lf 1112496870435356698) (lf 12953460909) (lf 12953460909)) (node (lf 14967087323) (lf 8117360116132747804708) (lf 14967087323) (lf 14967087323)) (lf 2089087)) (node (node (lf 5704458261) (lf 9150449844055423057960) (lf 5704458261) (lf 5704458261)) (node (lf 1126004372998078618) (lf 140746616209416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 8781713136357328388164) (lf 7315693637) (lf 7315693637)) (lf 3244303)) (node (node (lf 105014032031887) (lf 1026916379263565870) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620096901296) (lf 1153018270220419084) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 13429788193594314407980) (lf 3482023)) (node (node (lf 3825541129) (lf 9298185950421209350228) (lf 3825541129) (lf 3825541129)) (node (lf 7449731087) (lf 130851816718356) (lf 7449731087) (lf 7449731087)) (lf 7852564533) (lf 954870336271843392))) (node (node (node (lf 11208302727) (lf 1134990677303492632) (lf 11208302727) (lf 11208302727)) (node (lf 101716973625493) (lf 1112497972765573188) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492374438441861204) (lf 120958090969136) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841377)) (node (node (lf 14429659287) (lf 9150611973642008690728) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187765) (lf 9445795890026731372552) (lf 106115557187765) (lf 106115557187765)) (lf 1099008066820014244) (lf 3391797)) (node (node (lf 532505) (lf 1008905280094470196) (lf 532505) (lf 532505)) (node (lf 1026932878448541828) (lf 1062970465587003404) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 110621361578709332567834702) (lf 878307490654584856)) (node (node (lf 33538393350157) (lf 1135033558256975974) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698586323) (lf 8117459186528457113620) (lf 14698586323) (lf 14698586323)) (lf 974935) (lf 139646433034251))) (node (node (node (lf 10268778631) (lf 783713204097630238) (lf 10268778631) (lf 10268778631)) (node (lf 1466519) (lf 738665108095467528) (lf 1466519) (lf 1466519)) (node (lf 140202833862871) (lf 120959567364166) (lf 140202833862871) (lf 140202833862871)) (lf 70926620958785)) (node (node (lf 3959676955) (lf 7084387488397454164012) (lf 3959676955) (lf 3959676955)) (node (lf 8523341883) (lf 792718200033984524) (lf 8523341883) (lf 8523341883)) (lf 7584145481) (lf 3211591)) (node (node (lf 99517145063587) (lf 1026926275673751616) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528713) (lf 9445471634152094990350) (lf 4899528713) (lf 4899528713)) (lf 7584210993) (lf 878307491728326696)) (node (node (lf 131403519221927) (lf 98416625664012) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295802005) (lf 107762474844186) (lf 14295802005) (lf 14295802005)) (lf 16980599003) (lf 1035953271707844708)))) (node (node (node (node (lf 1204363) (lf 756688307798474776) (lf 1204363) (lf 1204363)) (node (lf 62126769446953) (lf 1153019920428040206) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711950549) (lf 8707863086577828479002) (lf 16711950549) (lf 16711950549)) (lf 141304224653501)) (node (node (lf 11879440521) (lf 774711499716657192) (lf 11879440521) (lf 11879440521)) (node (lf 12953526425) (lf 6493947543058389352456) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 8781641067768174051376) (lf 17248821471) (lf 17248821471)) (lf 3178761)) (node (node (lf 499725) (lf 8412724198492798189612) (lf 499725) (lf 499725)) (node (lf 106115691421873) (lf 13288128524) (lf 106115691421873) (lf 106115691421873)) (lf 16040960235) (lf 3514795)) (node (node (lf 15503532199) (lf 126451354222664) (lf 15503532199) (lf 15503532199)) (node (lf 1679557) (lf 8707556838504631844884) (lf 1679557) (lf 1679557)) (lf 2056371) (lf 878304193998700596))) (node (node (node (lf 4630814725) (lf 864774696171208728) (lf 4630814725) (lf 4630814725)) (node (lf 483379) (lf 1062939679261089828) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 8707709969688055742500) (lf 14967070931) (lf 14967070931)) (lf 141304358887647)) (node (node (lf 99516071190661) (lf 1026913080728682536) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575931) (lf 8707655911099364409352) (lf 4362575931) (lf 4362575931)) (node (lf 130307497681093) (lf 9445723866517553774662) (lf 130307497681093) (lf 130307497681093)) (lf 3375385)) (node (node (lf 122608365592719) (lf 1144009971320029230) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630403) (lf 891820483057057804) (lf 1630403) (lf 1630403)) (lf 139104127590605) (lf 3449251)) (node (node (lf 97318121808009) (lf 1035951067114553440) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695887) (lf 8117360107336654782484) (lf 1695887) (lf 1695887)) (lf 16712114389) (lf 1026927930309902400))) (node (node (node (lf 13355835527) (lf 7084306415907579953182) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 1112519962998456388) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232520916) (lf 107764756545596) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023808577)) (node (node (lf 14429642887) (lf 1134999473396514856) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 693635708220506124) (lf 139100906021045) (lf 139100906021045)) (lf 127008828350631) (lf 3359031)) (node (node (lf 1297089473536049176) (lf 1026926274868215872) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 56630687899719) (lf 1153043558988234764) (lf 56630687899719) (lf 56630687899719)) (lf 140203773485231) (lf 107212585173016)) (node (node (lf 59926403915789) (lf 1144052852273938544) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 8191345242015231868948) (lf 1744981) (lf 1744981)) (lf 2023639) (lf 116561319690324))) (node (node (node (lf 756688309476966532) (lf 8265006123018195828766) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1368215) (lf 891787497707765768) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 129757136912476) (lf 140202699612319) (lf 140202699612319)) (lf 141304359002337)) (node (node (lf 981871590588432522) (lf 8265006130714777223212) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575599) (lf 990876586591076364) (lf 12953575599) (lf 12953575599)) (lf 6912811049) (lf 3162443)) (node (node (lf 125905692598437) (lf 1144019866925006912) (lf 125905692598437) (lf 125905692598437)) (node (lf 12175328519692063621130) (lf 129751902421006) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 70926084186161) (lf 107213658914856)) (node (node (lf 131404458745999) (lf 107764152565772) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002017000365523092) (lf 130852219371546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816699) (lf 1144039662764933220))))) (node (node (node (node (node (lf 286727) (lf 136352529055856) (lf 286727) (lf 286727)) (node (lf 8781505959783715618958) (lf 129754385448972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134471) (lf 8707655920994969059354) (lf 14430134471) (lf 14430134471)) (lf 70926889492573)) (node (node (lf 1269899) (lf 1144001175227007006) (lf 1269899) (lf 1269899)) (node (lf 3825639465) (lf 1152996279987568648) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161129118) (lf 140753327095916) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224751841)) (node (node (lf 221197) (lf 1008900880974020652) (lf 221197) (lf 221197)) (node (lf 17114325179) (lf 792723697592205324) (lf 17114325179) (lf 17114325179)) (lf 8120999977) (lf 3490133)) (node (node (lf 8412490009117514285188) (lf 1135023662652096584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679499) (lf 8191246159524894654478) (lf 1679499) (lf 1679499)) (lf 2023669) (lf 878304193461829676))) (node (node (node (lf 1597603) (lf 8412490000317058220056) (lf 1597603) (lf 1597603)) (node (lf 11216124835161333661736) (lf 1112510064172433428) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123159665344664) (lf 107763145932836) (lf 123159665344664) (lf 123159665344664)) (lf 139104127525053)) (node (node (lf 10134659219) (lf 9371720700947792756776) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 8117306057544056471560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2105569) (lf 8707854098070271393852) (lf 2105569) (lf 2105569)) (lf 3178765)) (node (node (lf 1302559) (lf 1116987273641852972) (lf 1302559) (lf 1302559)) (node (lf 141300197728433) (lf 17180917772) (lf 141300197728433) (lf 141300197728433)) (lf 1941613) (lf 3309933)) (node (node (lf 1384489) (lf 139646433361992) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 8707601874500905631764) (lf 15906611405) (lf 15906611405)) (lf 2007157) (lf 1144021519816441908))) (node (node (node (lf 13221666949) (lf 9371810764144247308312) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 17181892736) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 8781641061171104284708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881521099734106302)) (node (node (lf 7822230218758660702340) (lf 1144006672785145896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860077) (lf 8117459179931387346952) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497435301) (lf 9445732885811436437596) (lf 130307497435301) (lf 130307497435301)) (lf 3309861)) (node (node (lf 999903581552427150) (lf 1035923579323858990) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953868501719538221060) (lf 1153029265336860684) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1135037413930401964) (lf 3506557)) (node (node (lf 828755251310133384) (lf 9372063005305799114848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 7305757411287486660628) (lf 14966972559) (lf 14966972559)) (lf 16443547861) (lf 1144021520621748288))) (node (node (node (lf 40134926082057) (lf 6862963501421172195358) (lf 40134926082057) (lf 40134926082057)) (node (lf 1515699) (lf 1071977669606621276) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 130854501072956) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590881)) (node (node (lf 10330428896601853558792) (lf 7084333445201925619756) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100905971885) (lf 882786895388639244) (lf 139100905971885) (lf 139100905971885)) (lf 1108016365720617126) (lf 3547567)) (node (node (lf 1351717) (lf 1144019866924679232) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442498) (lf 8117234003248553295886) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1076488969238724782) (lf 864777999202385950)) (node (node (lf 130304812884133) (lf 882803942382665736) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916741) (lf 8781713109969049321492) (lf 14295916741) (lf 14295916741)) (lf 17249018041) (lf 1135024766928781398)))) (node (node (node (node (lf 1204357) (lf 1144050657881211000) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 806225706689396750) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798001593970114710) (lf 8707709964190497603610) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792886373586534460)) (node (node (lf 9961593105863866925062) (lf 1035914783230836766) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543129) (lf 6051198663690790535176) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329693) (lf 8117450194722365145136) (lf 70925010329693) (lf 70925010329693)) (lf 1157564759124213952)) (node (node (lf 4093861909) (lf 1144008871808401452) (lf 4093861909) (lf 4093861909)) (node (lf 9371810785588751483038) (lf 990882084149297164) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7583899689) (lf 3539287)) (node (node (lf 1368103) (lf 1117015860944044104) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 9445795893325266255886) (lf 1695883) (lf 1695883)) (lf 2007219) (lf 1035935128222482476))) (node (node (node (lf 2483101701) (lf 8264925054926368129048) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783081) (lf 1153019920830693396) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376104027) (lf 129753378816036) (lf 6376104027) (lf 6376104027)) (lf 9445872513899808129212)) (node (node (lf 7748434236364146507923) (lf 864783492264230952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004373065261234) (lf 108860778528776) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504007331) (lf 8707854102468317904964) (lf 15504007331) (lf 15504007331)) (lf 3326221)) (node (node (lf 52228882915343) (lf 8264952088618760306734) (lf 52228882915343) (lf 52228882915343)) (node (lf 1153027620231151800) (lf 999895880608120844) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 68726792429613) (lf 3285391)) (node (node (lf 2751766537) (lf 8412724220483030745172) (lf 2751766537) (lf 2751766537)) (node (lf 5302181903) (lf 120956211920916) (lf 5302181903) (lf 5302181903)) (lf 8389566549) (lf 1116999922454822970))) (node (node (node (lf 4764803079) (lf 9150593950447406153752) (lf 4764803079) (lf 4764803079)) (node (lf 93091568007182266614972436) (lf 882808893070671932) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510321749) (lf 103365904662576) (lf 6510321749) (lf 6510321749)) (lf 2105473)) (node (node (lf 5838675991) (lf 9371954888128416448552) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 8707854069482969071624) (lf 68723570810925) (lf 68723570810925)) (node (lf 1062975421309026468) (lf 8781713150650979549278) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244337)) (node (node (lf 4362330137) (lf 7822284277342989189172) (lf 4362330137) (lf 4362330137)) (node (lf 125908377247941) (lf 1071965570347876364) (lf 125908377247941) (lf 125908377247941)) (lf 69826572574823) (lf 3309953)) (node (node (lf 33538393350181) (lf 1117018059967430756) (lf 33538393350181) (lf 33538393350181)) (node (lf 15034073292) (lf 8117450179329202356244) (lf 15034073292) (lf 15034073292)) (lf 991351) (lf 13087146056))) (node (node (node (lf 79791760605869319544422404) (lf 8412490003615593103390) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2023609) (lf 1153057310265835630) (lf 2023609) (lf 2023609)) (node (lf 105784551419033653416149022) (lf 129755526299716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889394241)) (node (node (lf 12416393365) (lf 6862999537914772619308) (lf 12416393365) (lf 12416393365)) (node (lf 1135011022429913260) (lf 1062930883167813644) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 6913040457) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 9150593972437638709312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 8117261024846317568014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 70926084202605) (lf 107212987826206)) (node (node (lf 1433647) (lf 98415820259340) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 8781388854094412939290) (lf 16443482325) (lf 16443482325)) (lf 8523833403) (lf 1117015865977405536)))) (node (node (node (node (lf 1204359) (lf 8264852997332330070040) (lf 1204359) (lf 1204359)) (node (lf 35737416605737) (lf 999897533097164814) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950551) (lf 8191345245313766752282) (lf 16711950551) (lf 16711950551)) (lf 139105067049149)) (node (node (lf 11745353871) (lf 6641602578033813061672) (lf 11745353871) (lf 11745353871)) (node (lf 12416622745) (lf 8117233999950018412552) (lf 12416622745) (lf 12416622745)) (node (lf 15101321437) (lf 8117459201921619902512) (lf 15101321437) (lf 15101321437)) (lf 3318163)) (node (node (lf 172045) (lf 9298113870836938735660) (lf 172045) (lf 172045)) (node (lf 8657575997) (lf 11811553292) (lf 8657575997) (lf 8657575997)) (lf 13282160192310947151912) (lf 3277151)) (node (node (lf 11342766243) (lf 125351842578504) (lf 11342766243) (lf 11342766243)) (node (lf 1794187) (lf 6936669407425293664276) (lf 1794187) (lf 1794187)) (lf 2023603) (lf 1144021519279570988))) (node (node (node (lf 4630618117) (lf 7084360455804573614104) (lf 4630618117) (lf 4630618117)) (node (lf 12953460905) (lf 990890334647713818) (lf 12953460905) (lf 12953460905)) (node (lf 14832853203) (lf 8191147092427720228900) (lf 14832853203) (lf 14832853203)) (lf 70927023726687)) (node (node (lf 46732801155093) (lf 9298023796645367906344) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 7231916385199915925512) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 9445795923012080205892) (lf 7315693605) (lf 7315693605)) (lf 3260687)) (node (node (lf 122606218076303) (lf 1035923578652524590) (lf 122606218076303) (lf 122606218076303)) (node (lf 565315) (lf 882808885621522444) (lf 565315) (lf 565315)) (lf 13429788193594314358828) (lf 3539315)) (node (node (lf 97318121824421) (lf 1008923971792142422) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695943) (lf 140747421515796) (lf 1695943) (lf 1695943)) (lf 7852433461) (lf 963877535526600768))) (node (node (node (lf 13355786375) (lf 1143997876692451352) (lf 13355786375) (lf 13355786375)) (node (lf 103915996881045) (lf 990899682174271556) (lf 103915996881045) (lf 103915996881045)) (node (lf 139103322218709) (lf 129754184122416) (lf 139103322218709) (lf 139103322218709)) (lf 70927023841345)) (node (node (lf 10671546515) (lf 1035920280788975656) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187757) (lf 9529573388) (lf 106115557187757) (lf 106115557187757)) (lf 1892455) (lf 3424565)) (node (node (lf 794649) (lf 9298023806540972556346) (lf 794649) (lf 794649)) (node (lf 1026937276495052932) (lf 1071977664975962124) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 110620845065368920025317422) (lf 107212584845336)) (node (node (lf 59927477755949) (lf 1144040757645934694) (lf 59927477755949) (lf 59927477755949)) (node (lf 14295916691) (lf 8707754996888236507156) (lf 14295916691) (lf 14295916691)) (lf 2040055) (lf 139646433034307))) (node (node (node (lf 92919001325703) (lf 8264952079822667284510) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564839) (lf 9126903816) (lf 1564839) (lf 1564839)) (node (lf 140202833862863) (lf 122059079008326) (lf 140202833862863) (lf 140202833862863)) (lf 70926084087873)) (node (node (lf 102815008776339) (lf 7822257251347178405932) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228243487) (lf 846761396367736844) (lf 4228243487) (lf 4228243487)) (lf 7584145449) (lf 3227975)) (node (node (lf 125906229436579) (lf 1035933474928508992) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899512329) (lf 103363622961166) (lf 4899512329) (lf 4899512329)) (lf 70926084202545) (lf 107213658587176)) (node (node (lf 131404458762415) (lf 1466380) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443416725) (lf 120956614574106) (lf 16443416725) (lf 16443416725)) (lf 16980598971) (lf 125357412712548)))) (node (node (node (node (lf 1335435) (lf 6641602569237720039448) (lf 1335435) (lf 1335435)) (node (lf 11215908654132681343016) (lf 846775146168942612) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101239449) (lf 8781650062872800903194) (lf 15101239449) (lf 15101239449)) (lf 141304224522429)) (node (node (lf 1171593) (lf 8264916056523206393896) (lf 1171593) (lf 1171593)) (node (lf 16711688377) (lf 8117261021547782684680) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 8707863098672456384560) (lf 17248821471) (lf 17248821471)) (lf 3211529)) (node (node (lf 761869) (lf 1008900882047959084) (lf 761869) (lf 761869)) (node (lf 141300197744829) (lf 14764703756) (lf 141300197744829) (lf 141300197744829)) (lf 15906726115) (lf 3309929)) (node (node (lf 15503515811) (lf 1117019159478976584) (lf 15503515811) (lf 15503515811)) (node (lf 1810637) (lf 8781343814799604269076) (lf 1810637) (lf 1810637)) (lf 1859795) (lf 878307492533633076))) (node (node (node (lf 10000343173) (lf 7822284261949826400280) (lf 10000343173) (lf 10000343173)) (node (lf 1482931) (lf 1062947929356861476) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 8117450188125295378468) (lf 16846151899) (lf 16846151899)) (lf 141304358887615)) (node (node (lf 117110136316053) (lf 1035920280117641256) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723839311931) (lf 8117414143935113560072) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497681061) (lf 8781650087062056714310) (lf 130307497681061) (lf 130307497681061)) (lf 3178785)) (node (node (lf 855771350710796430) (lf 8486511175887282241582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 990899676335603724) (lf 1728707) (lf 1728707)) (lf 139104127590573) (lf 3473785)) (node (node (lf 101716168319113) (lf 1117015860944175200) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972615) (lf 8191147083631627206676) (lf 14966972615) (lf 14966972615)) (lf 16712114357) (lf 1035935129564659776))) (node (node (node (lf 13355901063) (lf 756691603649003550) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 999907980940656710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1135030266232520908) (lf 108864268189756) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 70927023743073)) (node (node (lf 7895918115861830975622) (lf 1144006672785473576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021037) (lf 738671705165299724) (lf 139100906021037) (lf 139100906021037)) (lf 131407143297191) (lf 3506487)) (node (node (lf 11208532131) (lf 1035933474257174592) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1071986461069115404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203773452463) (lf 1116999920173121560)) (node (node (lf 59927477723149) (lf 9372081032898448162936) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995510293) (lf 8707854076080038838292) (lf 51132995510293) (lf 51132995510293)) (lf 2039929) (lf 1117009268907638868))) (node (node (node (lf 106507) (lf 864777997390446622) (lf 106507) (lf 106507)) (node (lf 2023575) (lf 990866690986311688) (lf 2023575) (lf 2023575)) (node (lf 140202699579551) (lf 130856648556636) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002305)) (node (node (lf 981886983952621706) (lf 864785693971841068) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953575583) (lf 999883785980035084) (lf 12953575583) (lf 12953575583)) (lf 8121098341) (lf 3195211)) (node (node (lf 125906229469349) (lf 9298276011418640646208) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695949) (lf 130851414065166) (lf 1695949) (lf 1695949)) (lf 8657969201) (lf 1116999921246863400)) (node (node (lf 855780697969049742) (lf 135802839924748) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1761367) (lf 140747824168986) (lf 1761367) (lf 1761367)) (lf 16846250171) (lf 126456924340326))))) (node (node (node (node (node (lf 548871) (lf 138551552344176) (lf 548871) (lf 548871)) (node (lf 1071961176664227982) (lf 130853897093132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967038151) (lf 8781442897289941483546) (lf 14967038151) (lf 14967038151)) (lf 68726792364093)) (node (node (lf 1206988890263601156) (lf 1008893185466564638) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825639449) (lf 78074452492296) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918370892693662) (lf 140753461313646) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224751809)) (node (node (lf 499739) (lf 1026915279751938092) (lf 499739) (lf 499739)) (node (lf 12819226783) (lf 846766893925957644) (lf 12819226783) (lf 12819226783)) (lf 6778593321) (lf 3359063)) (node (node (lf 8412526037914533249156) (lf 1144030862041055304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695939) (lf 8707754993589701623822) (lf 1695939) (lf 1695939)) (lf 2056437) (lf 878307491996762156))) (node (node (node (lf 7158066364012550996100) (lf 774702706307989528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524526761) (lf 999897533499818004) (lf 97318524526761) (lf 97318524526761)) (node (lf 136354475983000) (lf 108862657576996) (lf 136354475983000) (lf 136354475983000)) (lf 9445872513900345131228)) (node (node (lf 10403094675) (lf 783718698971414568) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 8707601867903835865096) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181475939) (lf 8707863105269526151228) (lf 7181475939) (lf 7181475939)) (lf 3195149)) (node (node (lf 2080595983) (lf 1135001672419770412) (lf 2080595983) (lf 2080595983)) (node (lf 141300197695665) (lf 882802288551657484) (lf 141300197695665) (lf 141300197695665)) (lf 68727060930661) (lf 3342701)) (node (node (lf 2751782921) (lf 1135043453861691464) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 96766955749396) (lf 1695823) (lf 1695823)) (lf 8389599349) (lf 878307492936286266))) (node (node (node (lf 13221798021) (lf 1008889885857742872) (lf 13221798021) (lf 13221798021)) (node (lf 93089501971846011145191444) (lf 882803945067020336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810525) (lf 9445723847825856102436) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 954862087049461892) (lf 1008898683024703528) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738221977645) (lf 8707754990291166740488) (lf 35738221977645) (lf 35738221977645)) (node (lf 134705543946405) (lf 8781713149551467921500) (lf 134705543946405) (lf 134705543946405)) (lf 3457327)) (node (node (lf 253977) (lf 9372080992216517935150) (lf 253977) (lf 253977)) (node (lf 11953940559313576148996) (lf 990900775847247884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1135037413527748780) (lf 3539325)) (node (node (lf 828759099802173576) (lf 9372081019704308629600) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040714383) (lf 8117414150532183326740) (lf 16040714383) (lf 16040714383)) (lf 16443547829) (lf 123158389325896))) (node (node (node (lf 9740061028098481635332) (lf 7822194193255813709854) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1564857) (lf 1153042462899437660) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 140750105870396) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590849)) (node (node (lf 10268893333) (lf 783720897994670124) (lf 10268893333) (lf 10268893333)) (node (lf 864795044787683500) (lf 891794094777597964) (lf 864795044787683500) (lf 864795044787683500)) (lf 9076870067985174806694) (lf 3178821)) (node (node (lf 55528357437477) (lf 954868681635692608) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583311200390) (lf 8707529813608332689422) (lf 963883583311200390) (lf 963883583311200390)) (lf 1144045712696787118) (lf 954870333990141982)) (node (node (lf 103365905588388) (lf 999897532694511624) (lf 103365905588388) (lf 103365905588388)) (node (lf 14295916693) (lf 9445804903823055896596) (lf 14295916693) (lf 14295916693)) (lf 1153058410315284664) (lf 1144031966183538774)))) (node (node (node (node (lf 1335429) (lf 1144052856904466556) (lf 1335429) (lf 1335429)) (node (lf 35737416622121) (lf 806229005224329230) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101255893) (lf 8117450182627737239578) (lf 15101255893) (lf 15101255893)) (lf 141304224768189)) (node (node (lf 9961593105864873598986) (lf 1134993975838375966) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825541145) (lf 81372987424776) (lf 3825541145) (lf 3825541145)) (node (lf 6510338141) (lf 8707746005082144538672) (lf 6510338141) (lf 6510338141)) (lf 1157564758855778496)) (node (node (lf 6241345557) (lf 8265096202707324796972) (lf 6241345557) (lf 6241345557)) (node (lf 1581121) (lf 999889283538255884) (lf 1581121) (lf 1581121)) (lf 8120770601) (lf 3195229)) (node (node (lf 3154452519) (lf 1135030259721961544) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 6051225691885624573972) (lf 1794243) (lf 1794243)) (lf 2056439) (lf 107213927350316))) (node (node (node (lf 4630585349) (lf 9150368770466037219352) (lf 4630585349) (lf 4630585349)) (node (lf 12953460911) (lf 846775146571595802) (lf 12953460911) (lf 12953460911)) (node (lf 6241869851) (lf 130852890460196) (lf 6241869851) (lf 6241869851)) (lf 9335178535360133824700)) (node (node (lf 1220629) (lf 8265006128515753967656) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 120955406614536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8634112179769926238370) (lf 8781641078763290329156) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162383)) (node (node (lf 87421577519247) (lf 864786790799114286) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231151792) (lf 1062946276330831884) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 13429788193594314408036) (lf 3309935)) (node (node (lf 3825606697) (lf 1008922872280514644) (lf 3825606697) (lf 3825606697)) (node (lf 7449862223) (lf 122055723565076) (lf 7449862223) (lf 7449862223)) (lf 8389566517) (lf 1144021520219095098))) (node (node (node (lf 4764852231) (lf 9298167903037351002136) (lf 4764852231) (lf 4764852231)) (node (lf 103916265447589) (lf 990895284127760444) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389402717) (lf 107763951239216) (lf 8389402717) (lf 8389402717)) (lf 70927023841401)) (node (node (lf 5838725143) (lf 8486529186987256873000) (lf 5838725143) (lf 5838725143)) (node (lf 8389107765) (lf 9445723832432693313544) (lf 8389107765) (lf 8389107765)) (lf 1099004218327990436) (lf 3309873)) (node (node (lf 6509813785) (lf 9298023803242437673012) (lf 6509813785) (lf 6509813785)) (node (lf 1026937276964839618) (lf 1153030364848504844) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826438324327) (lf 711652313336627224)) (node (node (lf 26941055082509) (lf 1135032458745348196) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 8707745989688981749780) (lf 5839167571) (lf 5839167571)) (lf 1040503) (lf 136352529055816))) (node (node (node (lf 9740205152083657170950) (lf 9371720695450234617886) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564851) (lf 666607512983797768) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664121374) (lf 130855037943876) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926621089889)) (node (node (lf 828746454143238280) (lf 7084360466799689891884) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592315) (lf 1153002877057400844) (lf 4362592315) (lf 4362592315)) (lf 6913040425) (lf 3342661)) (node (node (lf 88255274414894044227608580) (lf 9298167925027583557696) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 90169483231246) (lf 4899528773) (lf 4899528773)) (lf 62129856946225) (lf 1116999920575774750)) (node (node (lf 61026184060943) (lf 98416222961676) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832803989) (lf 96767358402586) (lf 14832803989) (lf 14832803989)) (lf 17114833147) (lf 1135030264486920288)))) (node (node (node (node (lf 1335431) (lf 711652311524687896) (lf 1335431) (lf 1335431)) (node (lf 62125695672361) (lf 1062947927880466446) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101255833) (lf 8707854079378573721626) (lf 15101255833) (lf 15101255833)) (lf 141304224719037)) (node (node (lf 13892837519) (lf 6862963506918730334248) (lf 13892837519) (lf 13892837519)) (node (lf 16711622837) (lf 8707529810309797806088) (lf 16711622837) (lf 16711622837)) (node (lf 15101321437) (lf 8781541988576371720240) (lf 15101321437) (lf 15101321437)) (lf 3547567)) (node (node (lf 499733) (lf 8265105209906579554348) (lf 499733) (lf 499733)) (node (lf 4362543153) (lf 12616957964) (lf 4362543153) (lf 4362543153)) (lf 1925227) (lf 3318163)) (node (node (lf 11745435815) (lf 1117018059967332424) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 7231817312605183361044) (lf 1925259) (lf 1925259)) (lf 2056419) (lf 107214061568046))) (node (node (node (lf 2483200005) (lf 8264952076524132401176) (lf 2483200005) (lf 2483200005)) (node (lf 864788446912544936) (lf 999897533902471194) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846135515) (lf 8707655926492527198244) (lf 16846135515) (lf 16846135515)) (lf 115457138711701987074490430)) (node (node (lf 5704687637) (lf 9371810772940340330536) (lf 5704687637) (lf 5704687637)) (node (lf 35738222026805) (lf 7305703361494888349704) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778560549) (lf 8707854103567829532742) (lf 6778560549) (lf 6778560549)) (lf 3293455)) (node (node (lf 122608365592731) (lf 95665028399150) (lf 122608365592731) (lf 122608365592731)) (node (lf 581699) (lf 990895278289027084) (lf 581699) (lf 581699)) (lf 139104127639781) (lf 3252619)) (node (node (lf 92919941079177) (lf 1026943867859796064) (lf 92919941079177) (lf 92919941079177)) (node (lf 1827023) (lf 7231916391796985692180) (lf 1827023) (lf 1827023)) (lf 16980582645) (lf 1008911878976176192))) (node (node (node (lf 10134610055) (lf 9298275989428408090648) (lf 10134610055) (lf 10134610055)) (node (lf 134702859460773) (lf 999906881429028932) (lf 134702859460773) (lf 134702859460773)) (node (lf 9298167940976811344076) (lf 130853695766576) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023808625)) (node (node (lf 14429642899) (lf 9150620980841263448104) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 990869989521211404) (lf 139101174472891) (lf 139101174472891)) (lf 7449927751) (lf 3506485)) (node (node (lf 794689) (lf 1144016568389795898) (lf 794689) (lf 794689)) (node (lf 8412670172895966150788) (lf 1153042459476590604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 110621361578709332299202606) (lf 1008889888743620632)) (node (node (lf 59926672416781) (lf 1135043453861691504) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 8781541973183208931348) (lf 14430134419) (lf 14430134419)) (lf 2089207) (lf 139651063988296))) (node (node (node (lf 10268778629) (lf 8412526032412612132894) (lf 10268778629) (lf 10268778629)) (node (lf 1564823) (lf 792708304429219848) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 130855172161606) (lf 140202833862815) (lf 140202833862815)) (lf 116061638510494949099438144)) (node (node (lf 120409073901723) (lf 9297996777246626889772) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 882790193923571724) (lf 8523341871) (lf 8523341871)) (lf 8121016393) (lf 3293511)) (node (node (lf 99517413531813) (lf 1116998268758130752) (lf 99517413531813) (lf 99517413531813)) (node (lf 876623) (lf 107761669537806) (lf 876623) (lf 876623)) (lf 8657969261) (lf 1026927928699289640)) (node (node (lf 131403519221903) (lf 2023436) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330671253) (lf 122056126218266) (lf 121510330671253) (lf 121510330671253)) (lf 17114816747) (lf 1117018065000661092)))) (node (node (node (node (lf 1597579) (lf 6862963498122637312024) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795126824) (lf 882803943187972116) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16711852185) (lf 9445732849527552720922) (lf 16711852185) (lf 16711852185)) (lf 139104664527069)) (node (node (lf 1450127) (lf 774711502401011752) (lf 1450127) (lf 1450127)) (node (lf 12416524441) (lf 8707556831907562078216) (lf 12416524441) (lf 12416524441)) (node (lf 1843421) (lf 8781713125362212110384) (lf 1843421) (lf 1843421)) (lf 3227913)) (node (node (lf 761917) (lf 9150593961442522431532) (lf 761917) (lf 761917)) (node (lf 141300197744817) (lf 14898937868) (lf 141300197744817) (lf 141300197744817)) (lf 16846266603) (lf 3178861)) (node (node (lf 11745419399) (lf 1144040757645852744) (lf 11745419399) (lf 11745419399)) (node (lf 1941709) (lf 9445426601454356086804) (lf 1941709) (lf 1941709)) (lf 1859763) (lf 107214464221236))) (node (node (node (lf 11074084997) (lf 8265006119719660945432) (lf 11074084997) (lf 11074084997)) (node (lf 1532083) (lf 12013928496) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 8707755005684329529380) (lf 14967070875) (lf 14967070875)) (lf 140204578824415)) (node (node (lf 810731505810817156) (lf 92366493515816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504365) (lf 8707709954294892953608) (lf 33539064504365) (lf 33539064504365)) (node (lf 125909316706469) (lf 8781713137456840015942) (lf 125909316706469) (lf 125909316706469)) (lf 3178789)) (node (node (lf 999886538786652302) (lf 1008901981559586862) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1859779) (lf 999906875724562444) (lf 1859779) (lf 1859779)) (lf 1135037413930598604) (lf 3187075)) (node (node (lf 6789194545579406164104) (lf 1135030259722092640) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16040714439) (lf 8707655917696434176020) (lf 16040714439) (lf 16040714439)) (lf 16980549861) (lf 107215269527616))) (node (node (node (lf 13356032135) (lf 8264898036627138740254) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 1153057307581481030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1135028616763703500) (lf 120958896275516) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 70927023743041)) (node (node (lf 1253401) (lf 9298275998224501112872) (lf 1253401) (lf 1253401)) (node (lf 106115557138605) (lf 9932275724) (lf 106115557138605) (lf 106115557138605)) (lf 1108016365720846534) (lf 3522871)) (node (node (lf 15235063971) (lf 105560633049152) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1153051255569743884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773255855) (lf 1135014318682636312)) (node (node (lf 103915728511141) (lf 135798812934152) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308438262509879316) (lf 8781641052375011262484) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 13872528070710259515448) (lf 1135023667417153620))) (node (node (node (lf 122891) (lf 1008893184392626206) (lf 122891) (lf 122891)) (node (lf 9076653869361316282518) (lf 999873890375270408) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194702) (lf 140752253354076) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969569)) (node (node (lf 981886983751221386) (lf 9150449846254446313516) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114341567) (lf 1062934181702746124) (lf 17114341567) (lf 17114341567)) (lf 7584129097) (lf 3244363)) (node (node (lf 125906229436549) (lf 9372062987713613070400) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679555) (lf 8191147080333092323342) (lf 1679555) (lf 1679555)) (lf 1007733) (lf 1135014319756378152)) (node (node (lf 1071961176731410598) (lf 120958292295692) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104422856248672278) (lf 7231916395095520575514) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846119099) (lf 1117019164512288870))))))
set_option maxRecDepth 524288 in
private def p21192 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e604280f881ff021407f4101810a0402680c3751a010db619d836c86cb0cec1b24cd58106335204cc0830131190e2eb8642856708fc15942b1847e0ac2325c5d70c9519162eb864481f7021407d43d9867a0f621a8c33906a119262eb8648815b090c056425f847a097a271c5d909c5139e2ec84e689bf176426f4ccf8bb2333a270c5d909c113962ec84e486d70cec1b5436786760d9a257c33f095d0d3e19c834e86af0ce41ab435586720d521a9c33906a5058e1208162881b176c20645958b2a359a396c3db08b11c5639687149aef1ba434e4437877e0e6221ac43708690e861d08d769a930ef46a44dbb86fa0e2422c472f8e2e1cba0fbc1f70ac936e602083a106720fac1a84db7808606126dac03503b612e4349405180a2014c13f45318e4614c2351c6e30d4536ce19c83a107d6011c1a846e5809a357a0c5c49b0d1d060e0c5800f030504be097827e886b10d42d146df84c61b9436f4db180420312605c33907360d4257acc0b15ea042459b4c0b820a04746054daf836201ba6d6c69d0d4f1d043534dab867a0e626d4c1d718c5369e24c83cc9b4b0ce402383529b4700a46c64d6f810a35ba66bc23f19ad36863dc87c50cb21f026cfc5f90c8d367601481b1010e34141124d9b91be232c32c88e29b3318f40fd85669b2f35fc22e42af847e0c0c1574d958236041c08f8afa9b27168c67f833f0731364603180a29b1f09a40ff4d89801236221e8c3d10b4536360d88cee9b17005c0c24d89802e06026c3c03509661a4a038c63f0b4501be038800100dd35d60258d74855b08fc1564d738c7635ca67fc5230a42168a392c035010e1aac38b872519fd361601183989b07037c0604d818b12165c3174d7f8bea0ab26bec33f0b4535ee14d83289af30a6419543f786720fda356c6e30d5935de1f584588e1f1d043874d75836201aa6b9c49b0909345e04280a71a2d35c618c82209adf029c21f80fa9adb00a40434d6b8bb6175c23f4d69896612dc6254d6784e2167c2704d658bae17946974d63837a01ea6b0c02f096e06b428ac515068d357e014806a8c2f101c23f460f8c1e185c2d14d09835634226aec5e5084d1da63b4808699bf0fcc06047b784860904013476999be14ca367c7170d9d0fde02283a107ee0d42243c7170e49120e243838909051b6e2eb83050db5191e2eb86468ecb01041aa46af8d5e1cfc34d47018e020dea3abc2ff06551a7e39b869e8e431d04390475181d6028a3a7c74f0f6e1da43ab474f8eca1d3c3a8476582b21d926adc385071a0f326acc11d18050a9611d82a49aaf09ac133813c84ef09dc1984d559aa6021a374c7410dd1354e35686e30ddd1cee37a87370d651b5639d86d48e9302d412546e18e921b823a7c1510e9d1da60a681590ed135460cd84e29a9f08d419741fd85f607f26a6cae5020a2e5a6a5c0cf079e10020fec197045a07f2695c5d51a55352620384809a8f0a7c03c80ee9a8b0bf41984d438baa0a846954d23861215925cac27504ce071a2f3c5d50542179a00ec5d50bcd002e00e800b172a098416f81848db3350c69146978d2e1b62125c23904951d0e2eb85ef0c851c0e3a187029a87021408a810302322bea6a0c23d05c20a442e1825e9a5b176469643278bae12641934d37963a04245784d258b7e18aa3b2c14f0ec90aae042823f05552e5611e829104bd1ce60828b948da71b4c39c414387de34da09fc13f04ee050a691c0851a46349269fc36f06ea2ab269ec4c91a77165c3134d25810a34ea691cd231a4934ee6918b989a73127c22c4d37893e115a69ac4a909910aae17c82aa9a6717542dc8d2d04d2179a698c5d50b7a0a5c2f346bb8e0e1aea697c26904ce19142cb84e09a5b12a427146d38e861b4a36dc5fb0c8d1a6634c86db04c534ae2db85e69a53166c13f4d278b8e0982692c11d15b5348e082810915d1336611f8cd89a4308fc2eb85fb0b45097611e825c84c308f41304d1f84aa061a68ec0eb00f5346e6118c5503b62c5268cc1dd189933662fd8cd88e0f1d2438342038bde1912100c20104ea080a68bc43901f518c611f82ad0b1e09fa316c6310b0e18b268ac5970995134e11f82aa899b17640ce84ad09c10cce266858909a50cbe1998267065d344e4b889c10ce22712688c97713ae19544ec4d0f8b8a1322193c68305fe191a18fc327063e09fa399c40706cd1c7668084b30a2b1bb428a86958d2a1c72391c7230dd71cdc375436986760da2363c7330d8d343631d849d0ace0e4c23f41c9833613920e1c1c304d20722685c1a109521382684c033039e021c683c21f1a0b1a9c3a086ca99df0dcc6774d038af233fa680c335096600bc1a34693810e1aa434986eb068d33fe259853099fb16fc2d14cfb805a06b40354cf98a360e62362c7170d8933de21d85a299eb146c2a14cf383de0232678c43f07311b0e01986c3010f01f40434cef809a01aa046c07f011933b601d81ab096e05b2675c29b06611bc639f86f099d315bc2984ce7885a11ba672c04f0119336e18585ef19b5338e3528ce18e7e1aba66fc7250e2e1aaa361c16d0d521cdc3614cdd879e0ffa66dc5d708ee19ec3234cd9860a0aca66bc3050bf60aba66ac3c70131334e66989d10a02235a669c4e909de2362668c4e909da2682667c19b09c1034e20680d3085105e60b88179004d) (ReplayFast.packedGroup 6 0xd9a710c29b065936166c280fe8e371c6c23f46d380123882126c6d304993a66119832e9baf1aa4375890b8076375a483c021030d24061d6835c91ef04b46bf48f388aa170431348c19d4e230427888bc91e3078474048ef8096373c03541d59212241c27e890a839b075474c81cc83ab075468c8b1483ab075459748ed91da240447882b711ed23b647688f3058623ba476c2bd059223b2758c46707fd2ce605e8b389d5f00bc0344ead806a021a755c61d08b53a660eb81d49d2b012c0278a7a991335dc6774c3b81ae009a3a0c3350e812ce62e4826083ab075464481d9186d07560e981cf187507360ea8b39039a2c42583ce991d2907560eb81d103aa2c1a754c393070214fa753c50b09ea267246bc4f30a12143446b4ea5806a35541a24ea387260e24750c5d90bae158274fc04b00d53a7602e83689d37010c05f4693866a1a4a74cce991d36143427f88d29d373a6446c850713993a66284850f0a06234274bc05100f53a5674a8e97132a14144d04e978a02142c4cb4e95917e230427e88ba9d271a9404346378676392c31b805b01453a461dc83cc9d1f04942404461809e0d7a22dc45b07021182746c63508dd1cc6356873086bb013c1ae40e981d23a2e12880be9d131aac35b80870002022a743c07b08320d9a2a3cd31030115062a083830a8d3a1621f80fc9d0717c42f983988bdb002400b8188854b17b4152428d8b5a0a3416487489acf0e6c6b34e818a36151273fc5ef0c8d39f61cf83cc9cbf01fc09684311cbe022a73dc03303b6021a736c3371cd939e6185864a9cd712847354e7787b237f273ac51b0a7d390e7218d869ce70e4c2a1473b80561cea738c3e307da37f26e8c3c31ba1373e6e7869a9bf7151c2a185f11bf539be09284849cdb366428c837a9cd7186422b4e6999c21b226b1c0e91ac5399e1d8812b011d39966708e549cc7005403d4e61887e051272fc6b90e01397609a8d6e9cb71c4c2364e598d4601aa72bc4a90b4512e601d84b90695395602783ad01150dee37a837a9ca71ac43748d009ca3102c1b34e4f805e0d1403483db1b0539360f7808e9c970154724c33b0c6d33ce1d98cf29c8f07bc67286b30dea36622fdc45d08b217042f885a2860b17ec18286449c8b012c01c873b1aee3782721c30301fd378601c8de09c83017c27083649c7f110c22084c1897613042d14e3d809a00ac1b9873b1c771a6c3788d989c731cbc35b4e37824e35fa71ac19d095a058a674c51919d138ce2df84ca9c630ebc36e4e2f852a097a716c3430f7538ae0fc81fb04fd1256219849508b138a609c813b04fd389e05380fe9c4b0e6407f85fd0559388e0ba80268e13099c0a0470380ae016413f4357808e0e042218441097e0d5a097c133025d0ffe1e783ff07be1c0c3844e21802e061a678ccff19e1387e07680e704fd3876021825c886f0cec21b4e1b824a022a68ec03d1a39386602f827e9c2f0ec4095808a9c2b029c709c03d07de03ac060440388060f6230fc3a50c3e0fe422f4e118a3633c60428cf09c1f37d42d14e0d809601a239dc0e300d112361af873b0115114e2468452886f146c21b4e0b839e021a704cdff19c9381e14c81c09c0b0ec4096808e82e705cc0134e03817e17240604e01806a073c25b80871aa7354c1a34dff8d621a9c0434dfd8a3e37ee28e85a29bf30d7c0f684d50ac91c4e37d87129bab0eac6ea4df786ea37ba66fc04519bd37c61d18df09beb02a41ec4df3804206126f8c4c51b4936de6db825e81930d7c39d8ce48187032400680c29bdf00a40d68dd71aee357a6f6c4410b4536ae30f8611086a36ac2d14deb8086061401080c09bcf379c6d14de98a3607842a14de79b5a35b26f2c36f1bc712dc1a34de187ba0d126efc5ef0c95377618285fb0c95376e25484e09b330eac6cc4dc5876637121f8c3e507e2168a6eac4b706de37526ecc6f10dcd375e25b8375068d37561a384d70dce1bc41af4dd38de21a6a6e4c0391b91374631d847e855f17fc1574dcf99c2022a6e6c5c507f5372e302857b0a6937262598dbe99e30f0c6784dc7880e0d926e2c04b19e5370e27f850100d50d8e1fe83629b8310b438044c782ba009a25fc4bf098e168a6dfc3dd069536d62dc84a90995366626b835e9b2f135431985529b0f029c07d4d7f8096022a6b0c1d71ad9352e1df83669a5f0f0402d80989a1b121466ec5fb060a0ab2668c1ef19c91d3611f8d968a2b0cd428a474186ea3582349c0350d25034e2ed80d28e7f0cd46c3400b8522002a38ec3750e391cde1e18d0c8e6b0cd46da4733878e3662394c5d31a951c6e2eb8d2e8c6f0ef43994345866a0d121a4c33506910d2e19a834a868f0cd41a343ff8ba60ffa2efc5d319b917362e685de8803174c20045cf8b9e18da1b1c33706c50d8619b836086bf0cdc1af471789d63342047c07f011d091e11c8246849308e4124424d84720932045c07f01150d7619b835c8dc708fc6bf46b98dc61ae237dc7410df51b063a086c08e171c6c38547058e361c12388c7170e991bd639b86f48dbb1cfc36e46ff8e7e1ca237ec73f0e21160e39a858286f71bfc1bd46fb8dfa0dea36ec6fb06f5098e36e82629b7b0214041813e99cb0eb403f8ce49acf01041a9476586721d926a8c5d91aa1080e2eb82029a17176468541c98bb2072207ec08501f9)) (q (ReplayFast.packedGroup 6 0x393a7b7c23d1edd3e3601a8f8d04aa3b2c2588021068e3a6c37780df0d4638327d1c49b1ba1057e02182551f1a3b2c010815f1a1e031a7d0c325046d2b2e1ba836f159514c628c84b30ad614c27a6c1df1e993e7e1d886dc8a6b14d43554f9d8b32189a7cdc6150c4610d42d183e3080a36ec1ec801506cd3e662df86268adb14642b6852e9f2f14642b5852e9b9f012c6e74f958042003c0634f9388663a3a7c8c1dd16e93e3e6b68dad1c193e360ef8ece9dc717542eb868e8e4b14642b587248c7b0efc348868d0bca18f470c83671dc60da27c5ce191c912dbe39a8b6e9547076c5514f898dd21cb27c3c0ed07ea10a27c2c39d09463a427c1c43908b93d5e12a8f5682870e740a14f35806a12cc79a4f8185b202fa372c3710dc93dfe0d88e3a9efb075c7bdc4b306de1a4a7bcc33f02be009a0adc4910632056a7bbc23d018935c62bd8d709eeb10e40804d079a0e3b1a7b9c0eb1eb53dc607583ef08513dbe148827e9edb0fbc7a24f6b83b6308a7b4c1cf185902061d78080991300bc68081b119113d9e1fa825b01893d961fe81251e4d3af633e82028e171c2c75e4f6385fe1922201c3e708053d6e1f78f5a8e1b1b9c68044038152100a178c2f10e19242e34e86e912153d860af84ae86db15741b64f5f818e00840c44535890e14d20c5c63b0315378e01d8de29ebb09d40a041bd837a06dc13f4f5581aa3d52129c03f037a094a7adc2550185372e0fd8d2e81bb0f0406e47218af60c643908dca82db1a7c0b6425384a60602390c2250e421b2a7acc63512f53d5e0538e9a9ea310e407e4e5b885a123c72d408181023d4279ec43f1e793d5618180f502813d0e18c82249c4737cc22c8623086937ce22e845b07da10d2617c4391c4d2e6608a8105023a2e6239cc17f1c4507660068df28273046c08a873881cf0e041c9854481bb17642ed805b06d9029661781d918c9015e02b81390812029407380dc9ddb0e943128f431dd93d4e1d2853f0726115a799c37d1e653d4621886dc9b6309546d8818301be06940374f4f8d521a7c35286f107523c3c3724f4d8372093a7a5c243047e03fa7a4c625073e10e47a3c49f08b93d16053804304aa031a6f6c4431bd93d0e1c9845c9e8310142d14f3f802200940c0424f849e060a79ec0a702013cee2e3825c9e73161c2cb84ce8e7b176c06c827e8d8f1b1c39e4f378c3639fa79ac36f068d3c0e2df84ce9d9f09540c14e5f8762397a760c5b51e053ace1d88ece9d0f01547434dd5807637521aec3ad06b9346624c8eb291af075c68c48c191ae2302074c03d01d1379601d8de49b7f00e46df4461875a1182179c3b71d810a9617982a4880710ec20145318a620d1a09dc3c502760c2404c4b39852a2ce2799c38b0a893cc631285409ddb18941d28eec9dd70e947754db79b6e060a797c36f1b313cb606881449e570ed47644f298ade1552793c42d08d93a2e0768e8a9e4b171c2644f23873e07942a14d239a461582790c03d067602140538ed9004d3b462548cce9d97010c768472d8e5a3b2a78fc43908bd1d361ce84970e99391e0278e469e3b0edc764436389aa0d8c2404f1b89ae145278cc3b506cd3c5e05c80269e2b012c70b4f1386ea3c460eb873e9afb0cf46be4dc786ea371a6bac3751ae93c3e277835e9b8f06c472c8d0082db019c002816c9b2f0ef42038dc71b2e120a786c0291b4636b47634e6d88ee191a157c3731cd903de07b82ae86bb0dc41ae4dd382560ec4247842d1ba53c2e20384249e130ec40454e599cb21bba718c42d1c6115a61b98d988ac715a41c585629e0f029c07c44c78676017c263455f881212021a6c34d09920e941fd455b8ab6157c1cc45eb8bd618222d9c5b3049536560428af59b2a2bd2782c4671d793c0e05b844d12993c062e480bd1c5d002e2e480bd00153bfe20f80be9dfb1b843684efb8b86097275dc5a91d750c0618082b29df30c042b34ef7861239fa77ac61d08b936f614985c702fa09823a7cdbd0e9d3bce14b825e9de30a5c2de825c9bf30eb46fc4eef8c361512776c1e30a893bae31285448eaf0a7434087569dd30fbc2124e698b72179a6e9cdd308d91c6635c87189c17023c7348220806700cc7054ee78c46168a772c05b004d3b8e20584dd04fd3b866e281ef1dbd23de1d888f69dbf39a410f41bf853e06fa6b1c03f1ac53b761de8dc69db70e440134dcf9b9e01a26c5c0091b153b6600b84cd06d13b5e1da8ed580aa0da2769c4a909bd374e38c86b9011501b66e9806c9c7701341b98e3b19dd3b4612a81809ce7130c25e85a28dbf0e0473942f184760bc436f4ecf825623ba766c3c700b613641b44d85810a110c1548d849d1f0eb47474da5873636926fcc04f19c21bc46fc808c9d9700d41a2434f87360d3a747c6f119c2013c1ae808b07fa3a3a764c39d093e0f326f7c375009637ba1afc04d06bd3b1e0eb80869d8b1bb4243852e9d8716742c48ec307360fea761c59d0b1212a41a983fa9d830e7c24e83cc9d7f016c7244e6b874a39aa75ec0cf0bbd0f8622585ad07c13aee14485cc9c33017470c4e1d8186029c2de82971c3a030275cc3b5076e10326bcc2351af13ade026837100d13ad633788fc9b63010c6d881889d67101c211494d879e0f7a41ec2fd1c4120d641a80b30162253241ac835016e20f2753c05b0782) (q (ReplayFast.packedGroup 6 0x9a413d804501dd3f1e020805500f53f1608e8115178d3d4e3198f528bd70b0c2f54ad186722b427c3c5e31f0d3d9e0218f669ed7075c7b54e43814e390a50ec11b143938960428e248bf70e4c2fd4fc38bee0e627e0c37501153a462528e909abf1a7c02581b106ea357a7dfc36f01153ba624f8ee880db00b403646dd809e18ec1e180c98ace15840f684d50191001e1d8807f19c21b740038e169f7b0c647ddc57d12bd3ee628c83af1e513ede2b08d231b3d3ed62078ea69f670c646334d098ae607bc6844fb18afa3d0a7d7c4a51cf93e261b88df89e173e243734045808a3c2a726c3b31c993e3e35986f51e5d36be1ba8dae9f131bc47974f6983ae3da2649cb5f166615bc5b04c8f992632d42be8c8e992715e42bb8c929eef15ac26b8519075615527bac3090c893db62df8d3b09a13d7e7a58d1113bb3d2c4ee4f539ebe34447a58f529ebf195c32f865112f9277633589dc9e9719c432d8f4a9ea7195c32789789e97199c4ed4f338cae197c47f4b0998da12d45844f1b896612dc5884edf9dbe0232785c3f318153c2621c8f889e0710e422c4cf1888633c21a9c00900be376c1a944ad826a121223cc3711d490db623c836c833b067425684e29deb049c72a4ee79e66159a262c4c51acd27167738ef512da197c4e24ef58cba19d44bf4ee78ce219bc32b89708313010c12a8188895f1474257447588ea11c41cc4d73878635ca06bc3d701ae02b2250c4a11de93b960258f089d1b016c1e08368949f07842674241848208f4021818693e7020c120824306763b923a5c9ed024e27ca36ac6d50e9528be0f282e8943b08fc08e8115020a293c50e8c2f145d39c629e84d09cc30c4c3c34e4f828e052c41f4def847e090c7ba49f3824a08fc12189ed13e604ac080843f1405378e1378273047e090c07c8e611e952d9e138826f04ca09cc5b34dd987de2aa601e80eb155117ae2d785ea9b6310e47a54d29823604146044cf1814e0aa407f4ca789561382652c119167931261ba806e987f072476984cd03092a2e0828c0e8def2a2c37b45338ad614ca616cdd90ad1303609a809897d7128430c83a51ea639c429f470b874a1c2a2b4c04d0ad12f8621f813501f50abe02683ab055d2f2601681ad1c7515b6302856c80db0dcc02681ad00da36625cdcc2503b62c62515ca2b145209fa5b3c9f713ea09fa568c33f06fe0e442a28f030a852b1e25b8f1a957f15142a0851d099d2a9e08e8fa4953f041408e8bf4953b045408e811b178d2a2e39785528e1718947c1461d8c3a3e0a30ac6151dcd0fb62c78d28837309540dc4263823a041454e41f5918226844cd84f9117d06e60218a9e81170284746808b0372098c0fa806f0e1507d61318035010e1a94670806f15160fb470b8ad1051e07d2545c035010e1aa437583470d3e1a94378806f1d3e13bc2308f2b022a2f52131c26300de2ac40218035010e1aa4375869f00de012c727810502363032131c035010e1aa43758de30d3e1a943788ce11d4a01bc1318aa68e9b012c39d415f887e3e9c72481371c31022e0508a8b157e077c0dc806f006a057c752874d00de022c54b474d8e9a02cc7c74a8b81422afc0ef81b900de00d454580871d4a1aa41ed869f0dd60d1c2588db1022a2d9a55fc0a118592a8e73080fe8e172ec40908c7a837302840dc43ed809e07d67958ac6837307d4746806f0e9a0454045c04b020a00d45158a291736047408d8bdd179210e41ce870b1c1a051c24f84591f060f6c1f683e30c2a0d146be86e719c2385c0458be1076633c45f241b5837206d413f474d822a2a5a0fac0a103963a345f5815f00de1d340fa8a3b82360474652474d82362afa0fac06f020a2fac74681cb006a046c0258c0d185e10e468b83030e9a329c0a28eb31c2e03440d281f50d61057e0af8255008601bc01a8a3b1eee1a743748a9f868e0d1425883db1ebd28ee08e8acc82bf01bc01a83411546057c37781a50d463a7c0828f6d153d098e1ed8a3b006a012c7068e1701be098c6248f0b187d310e08e8c7a97d701bc74680a117d637bc5584beb823a04146218beb1f5b0e7421c8d3987de34e27c9c4b7188530b6746806f156201bc6f78c2c9e33015478c4e0f874a039c22e470b873a1a7434d86e919c21cb470b849717c1187e02a807b0bce10a21aec3b507990a3e1db84971f25098e01a8e9f051e012c1d6835d06be395467285d3019a064417a82631c2e1c2a308c3a50c3e117c3088e0e9f57078c2a086211bf53ea61c9845e9f4f12646a44dcf8762373a7d2c105182d07d637481f49f1b03ac7ab4f77806a3e340d28e9e9d1b01bc5bd4b75876610c40968e8c80df02840374b6f80aa34725b6c2ff0acd07d61a3834509620f6c6f541f383e607d2554c2431eed0e9e0928e5483eb07d413f406f8e7e0e9c0378a8f822a2a3a551c347068a12c41ed8aa2874f01bc1d3811d155d0e9e0ee806f15520e9c03781051eda2a62551c04303be09547af43a7874e1cfa240c49909010e9e551806f813e340437786a30dce3384292803506821cfc0e581dd16de047408a810500de012c7068d5f028e06946bf83a716da3e347648c5e96db0e9c7648bac80df2dd45b1815f04aa069403780df1eae030c1f78b6c96df338408e8735006a2dbc70681471afe0e9c7648c289e1712647854e4f814e) (ReplayFast.packedGroup 6 0xa54005831b01de00fc0dd80f680eb2ccc3028b2e807f00fc0b9400b86aa02f459c807509a603d416f82951a8e104c077841d00ee0614467800b163a04545dd8bdd144a075c7b782fd090611945ed400b81ea0b7c1aa80bd1a8e2ce414a80ef00ee06146c5800b03b23de4209807505a618443718ea704bd184616980f91732243a244c119023a2b8220bc10902322e5a1bec38106fa0bf417f848886ab245c20b80f504aa0b8448a83550c2210845834355882e02ec07a825506aa234c2698b0909a6234c07a841704aa3c6a4c1c3431361245e4698075163912d625a8cac921f04640848ada889f346c0e88b02889b113c228844d131d113e4c2844f130512d625a8c3c882f0a5407780771a8e03d416f890f063a105c2ea85bd122e3dba487cd31160d234e469890f082d265e08e81151799243e07a8255121e245603c82350385243e58388d381ea248407a8915052a03bc12a8419084201d426982df05a60b8405188d305fa0bfc78384830e2e243c232825a91a7020c05c85bd0baa03d416982e1052a08f41988f6f0d020164234837f07020e0c4694921864a34c248bc18504c124562de85d501ea0b7c14a80eb04c200fc03c81851ede0c7469848d391a6058467c490f921e2454490490f88a2113c4874915889a24521cbc3971db523561ca838f004d026e17e891701360cc2460cb9b18d91c5e7b48d1a80eb127c03a40f79ede176407b407581ea0b8414a845b017a03bc07a82e108b62ce416f803f00ea05ce0db818480eb03d4170845b167200fc05e82df08260f8c20f817307120e541c78439015a01d438b417381ea0b8422d80bd083e0f8c2098b3905be0b4c22e817301fe351c0ec4173870a0df401f80f505be02b40b987179b163de41b3825e82e70dfc1c28075807e01d40b944ff81ae02b41ea842289a703d417082df0a8112f653b81ad1609096e5a88105182903d614a825b01ea09d41944435898e3d2a20bcd47160d097e27180f681eb12f417e8435119e096c07a829509fe0cbc34487171e0e03e407e825f082e00541c483930b12171c2b3836709ce097612e84d289ff12f417e80f509fe3c1c38bc717020e046c5784717962e04145f846118c22113422789b28c2326b422889b889ff096c19788cf1a820a5412f85bd0d15131e1be8381090912f614a825b065110d612d829505f60ca21fbc2fd028106160ae818487db0e0c7d441dd83ba31b212dc29504b616f412f8d3101ea10843438f0108b602e41f6425b852a08d412d825f0b8e2c1a12dc0f50172096c1f6c09f07da0aac57a425b89fe096c21a823503ea2c1c1fb8d34886b08d40fa84ff046a08cc14a87170176131c1d288c1097a096c780823d0bb210d422c84170c21230607b818519ea133238bc25f1a82171c2a044c7846a2c1c6ca84c703eb1c5c0fa88c109ee143c46a44c789fe12f405d80b9045e265c4cd84c709c1266e26e851b077e233c2b34997846630fc69682751c420ee47d749938a8a039c73b46e385fa1b8a469c3d90c02168a467c5d705fe3dba45ec2fb0bb206847b7471783ea23044e884fb11b11b8e155813c87db0bf47838af484bb1c5c1f6899d09fa266a114c4b104ba08a2318c64f119913fe14a8ef11e7608d458344d389a613fc4e48509139513fe27b84f31399134e4cb899309e226521f6c4ff0a062742155caa301f1097628284fd0ef508a63be88050a021fda07ac29505f203d47aa825c81ef3f5466989cd11a6272a07ac2f905560a547108fd101ee1b8c66e82ad07da03d400c8f1709361a2c20c81b5876e11fa0cfc19f036a08a446a84ed117d08a62778507133506d60cf88d1132a13ec4e4419f833e06d427a850d132506d60cf88bb09e6233a0cfc4e90a0213fc45e40f5833e0aac14a82f9055a0fb41948fd109a603d42c3825f0176131c11e858f036a17f42cb8cdd0c6233e40d183870ace137a0cfc29505f20ab41f6858704be08f4194858f036a17f42cb86e30c620aac114819f1b6e33e419c837f1fc315142644fd19fc20be47e88d8709a53f461c4838f1fa13f8614a82f904be3d562c382ac9e2f0be431881451eaa0ca402c809b004e010c077463182ba18c267cc0bb1e2d06660cc8cf89fbf3a3c34d4fd187023f427eec04b1ba53f6e35c8f1499f70dd467d4dcf8256373a7eccce31c2d37fe01a8dff1c2d3c2624f8f089ba30eb448086dd07fa0e4c6e84fd388723f4a6a9c02f1aa635b2064c04f075a03227ebc12b1c9924660bb891899f3065401342c1858202c42d9416f8bee190a0b5c083078e33e206ac6db061604fc0a28d9f01aa03fa001c16f000605aa552cfd7186606c45524fd7835606b455c4d158b0e34522cec59d0b2e1112469c4f511a53f4e19d8fd29fab3f547eb88d109d623527ebc50509f227227eac50b09e213f44674fd3876a0e62564c35b15913f4626982ad014e110c7124fcf8096371e0178dc69f9b04946b74fcb8ace15840d084e29a9310fc6a44f4b876e0f326efc3bb1d91343e0fd8cd4938f242c74f49498b8a0fec2ce8d0e92330a4c77d491785fa0512435c3091bbd21a632f89c6858b0b34162894888d30eec1e6438b87120e2c30044678cb6197c46c446588ca245c435846b12451196233886908ca21ba233c46708d224624a5c2b905960b1c4a54d119ea634447a5897a9f93)))) (q (q (ReplayFast.packedGroup 6 0x1c0e3818098930b353408a89849327105c5e68103181d26160818af6832717440c98072834317640d0827e924315840d08566922f046408f8ae2922b0674271833f004d0fe638c846e87d30fa41fc8d92921f0e7469c43e38c320e940f08beb0a8a039c2618dfd07c639aa46ac1cf16311c5e62781ef18dd113e22787171641113e38b844e8083010460548d38a3231da467c6a90dd63cd245ec49f1dd9222e0f28540910700d4763474b937a26fc333896a8e73136476a470183562b1a37bc4d70dee15a2372cdf31c460f8c30a46bb9f3637ca357c5db0bb20d92345cd771b5d15fe0e7857e8c2f3b1c6718cf28c2309ac13381448c1302dc12545e98a6e14ec1cc45c785d223b462645ab8b0615122c9c1e50311160e30986211af9114e216860508a5129e2d585e9094e160a241c42d090516460eb8ce90e3e1c9c67086ad19e600047634581876e10ec1cc44bf806a12fa2bfc57303623b822abc3b103de18d42ab44ff873e33d21b4c05f09ba0da225fcdf91d2512860258e9f0d5e33ca204c4090279126e0ed8d6c890701fc7cf42cf859e02dc1e44423853a00721f6c2ff1b3d09262d782c904910fae2bf858107bd0f562de8ef284c316f414b826081b7036c61d40e5819a0f3c05a84010d7603921e4c5ad04961b5c34b87050e8e0f7c2c08608871b05bc3a18544870b07145204325838a0c921afca4f0a7d0a561b8835e838b27d40e283c90719071614a8499070a071473e8a04838b0a5424c81c5147e027c73e8fc0872f027c045438d870a28fc11f8115023a041450e838d14c628e46178a28871b027c6f18eed14690a560e2802f070a28fc13782731d92027c0a2838d140a27b43a58a03052a0dd475988810a16220a1c6ca3f013e0e2e6f1811d020a28d20e2c1c513c50e160e28a3f13c631244fa434d8a320ecc380432580c2290217ac6e91bc907160508a3e80c328fc0508060825307140958129142637bc50741c5942a29840938def146d04061db8da680c30bd403040d38936185a030c27304de0ce41cd80d3008e018424c81451b66011411f824301df03e407b406184e209cc1ae80610799034e1398265008a03bc1cd826f0b4208fc12180d3079a0e2475c83b7084a05141f5810101ed034e1388265038a034c1cd859f0b36163413785a104e608fc121849f094a126400e81f5160e138c2ca84cb086e0aac22240d3808a0e3476486d880c3018406942f5813e28fa179cf531ebe260214ac58d04ca3ebc00e417f80523dfa0bac1290c6a124444540d78052035c04340f583de0ecc76f40d79b5a1b92069c38d0f6d02e602783ad03de3b7a056c319113101ce17a80cb0d31002e14a80f505c20b7c00585c700e603bc12a80450c2101ce07a82d301a60fb412a80ad00e60e141ca84a10db102b612a802306fe0e3c250809b81fe03da039c07301ea0fb412a800b02fe05d404d80b90b8e0b8401380d70b22164c05682f3069a3e0c192811d022a2892192c9f102322802179c5db0845035e00583ed00e605d40bf802701ea034c18e829505c20b4c00580b901360c941f6825502fe05d40be85c7047a13fc05582f30b2e035c04e82011d221a2c1c0863b072d0bce27f80ab063a168c22180fd013a0f540a2838b05e611fc264841318150f5605585a3088618e41cbc14501f90d5e62781d71631034e05080d2837700d46aa834a81af171c11e8e5706ad034e039829501ea0fb412a809b0016171c16982e1047a0cc413c82fd05fe035c06983d5037602b206bc17f02ea03e406b88d501ee0e1422e41bb84f20bf47a880fd07f6110c25f40d782fe05d42e3823d01ad034e04d80b901ea095421185db00e6002c0bf81750b8e0b4c170823d1ab610d406980d78e720e5c46a81ba81a7108c06b83d701fa034c1c0835c87db002c14a80eb1a4d0d5e11e8f6f00a2068a0ddc6011af9026e005809b02fa245205dc43f1c4d026e20e80f505be0b8424183ed052a002c05d848301ea0b7c17080e7094a03bc05c82d301ee03f40fa8357013622f472581bb1da51b8e08e81151759120e14a84a5017603bc37180f70906126404d44838016171c07a82d3047a03f422084430906176472b46e3852a02ec00580ef0b8e36e4264800b017212a40fa40bb8176107460580f504aa002c2e382df05c21846199839f157d134e0eb8ba6890702e40fa43ed87da3baa226c2fb045e0cc21abc2ff08ee026c32383f719e203ba12fcb1d02e7314c0e78c28817b2a2c59e40b981ea002c0b980bd0172106417082550b8e175416f823d008a097c4c9833284bf0e7c1994173852a03d40058d27083e1084077807312420d546ad82e108b60b4c12f80f702e606121aac2ff0d020cc212fc00b1b7a0a54693817f01de0d5407a841f0842027449082e104be0ee41e683830ace22f42b04355876a3a1a12fc45b04be116c1aa8ae915ce0dbc226435588b60d541ab846582322caa1abc45b02322d1c56b8cd116a90d5625886b10d661ba437a8dbf168e2b5c5aa831b809e3cba12fc11504be0c6c1aa804f1f1e33445d34355823a2f4a18dc11d16c9097e08e8bde8377146c7734185932e3294572417382fe175411e833906a20d5c39c8d31070602ac3408601097d03de5cc890f15f6040c574407783ae314a01fc5f919ed002e1aa841f06aa02f459c80f505be) (q (ReplayFast.packedGroup 6 0x1bc1c88339070e11942d58ea114b516ae19c833b14a617642a3c4d70ae21ff2232c209064a1002141c283100e201433387be87d70f7c3f687ef0cc61faa1efc3df100e19bc40543df8cd2199440243978f8e1f4433487cc85930b2432f867110190bc6178865f0cd6203a178c8090caa201a164c7c50cae1f02141c2830f86198c3e042838ce219ac405406f867201bc638416989ea1e32037c2f105922a14017806f16be282c504833b159611940b4839106fe0cf41c385430a8a2b442588e730bde0b0c1418b60868b2b442f78e7285930bc41648c59006a0cec565846502d20e441bf83450a86151425883470dde1ab43518ead1b1a09244f589e90b050d1617882c918b201bc2328ad303620d1406b42c986760bc4565839708ca08240e283df009a00d419d82f1159605a41c8837f067a150c2a28ad109620d1c37386f11b320fac73985ef0592321a1efc2f1156501be178833b0a8e2c941ef8acb00dd151e23282f1067231642a38b4519122a122a3cc5905e20ce405185471586182c6b0454785e20cec5658f1118b10bc619d8c7901422c94178816907be151c5218a4505e9151e0b48b2518b20d141b78788868b075c64242f587220dfc2d542f1849231640b48c67065e398216cc299089905a617886870d2e2d5c2a3811902d20b6457742f18d0e1a5c5ab8547071e004401182f101be042458081190e090bc634382f116020d1454286d701d6040c57742f18d0e0d1454283df0d2e0cec5a78339004a004419e82f1024a1b5c07583fb0b8a172404e8ad900f239540c386b105ea2c4a36bc68707be0cec5a7836f0ea90d161ed83df0d0e0cec5a7802f06e20d1437786a30dca2c0436b86870a8e0e3c008802301be038c382caef1f02389a372c6870d2e04245ab46d786761a1c5a7804d07be0dc475746978a8e0cfc19e86871416282430a838f06fe3d1a343c6d70d0d0b661c780110046389c16c80c68d0f1a1c2a3837f067e27ac4f4811d159e127c37246878d0e1c1434b846503960f7c75686a90dd61a7c01a801100460dc408a8eb71d4a0d1c06f83db01823d3c5f1470588ca1a1c1ef81cb020a1c14752809d07b62a84082846503960f7c75686a90d3e00d40088023022a3adc6c18b9e8e0b0dc404e8aa08daf02743434697826a0bc2343c46503960f7c75686a90dd6151c343869703ca37945b946978d0e072c1ef8ead0d521bac79a8b8c8d0f072c1ef8ead0d4a33840828e55024a2ff4178c38f05e1182e19c833b19562d14354869f18b2368c04e8ac28b4b0cfc19c860b0ef2140428587f30b4a1ffa306c04f1bfd182e19f833909e213d4274877d0b4a1dda2f5c4f10bbf13d43be45d387220e1c2b287ff044e16ce28587788b5f0cb413484e28b4b16e4068454798ce151c1c38ec9023e2d5a2a3c11b18cd12b66a88772894f38b43d944a18fea1ddc28587f6856f0adc3c382bf0f390ade15c82b70f05119619d8c78842f085c3c343eb87220e1c1f5440187220dfc0f185aa87d73a8453643e1836212821efc33918e10f662df84c8879f06b41ba89c684ef09ac13b42f1804603ea167c51b0772159a166c39f03c2151208bce690a8d02d605a811b023e045c57442c987720b0e4908d2d0ac10a361dc8560850730b41a3424b8012003420283d907120d9a11cc43d1ce5063e0c782391246195c48f424998ce074c62c42398cba19bc495418f924a24a432c891c831b09d42718d2282d32d5c07ac1091601034626781e10991033e2b781d701ea07bc0008d068197119457040b59f8a245c59b4073887e0f14256400b80e6108c344899100160554424400b8842264405a8951001603440a58884816b10844c880b5118a032c34389ab0c9a0a1420f898708960b3a065c0cb016a231414281690842264414e841f065a10644c382b5131216d40c6824a819702d446282850842264417d82fd05f224ec4428957031e107c20c80cb130e262478285d305e102d605a8073084502d60b4829d016a01e411a8b95065102d634389ab019e16bc32689a50842264420c841f1312261c1e7844b07be1c143a2860d0bd614ac05a895682d3107c0b441938d0e108a0b4c0b7130d033e15a82cd058624344ab823105f235ea05ac2d5121901ce2de89510b76261c2db89ab0bc2178c0b480b512ca01cc15a82c312ae0be419640b58b7a25440b48849050e16ec4c380b5047216e44cc85b713560534164828d0da21b5c34b87070e0a033c20a8991089619b41e441698b76261c2de895102d222142db89ab0842264422584191312169406580b71d6105a62f085e30b7a25442dd89870b4a064c0b4896505fa20f419882b50c120a144ce41698b76261c0c980d10b6e26ac2de89510b72266414182c9049216cc0b480af1a8e23120c9c419131210844c885bd12a2063636b87051d8101ce4d6893b0b7a254411c85b9133226ac2d68849016a0a1c12586d10dae1a5c38387050e8e01cc06784151322112c1f083eb0966182a067c8490b5a0f6c3e987d5131210942e983cf019a177c200894d0916129c1d4842d0e2611ba039c7070b7a254414382390b12064c0a7899f132210544c485d30e5201cc1ac818d09c5032e06580cf109210644c449ad85f60a7421185b9135a23141168330935b266428089a492330b9448c499d846a23124cdc5bb0845) (ReplayFast.packedGroup 6 0xce4172825511821e522f1c0c707de004401180c70b8205a4068806f0c4e07742f786970bc61ee2372c33914b21efc2bd8324821701bc19c833d0ce6196c338810b0b820fec22a87ea82170ce40858184821f0ce4634810f17e5174e19c8ba8821701bc1c7837f0672116408585d3062a2f0a2e9c38f0672008c2968cdb01f6335c37285d30f3602dc3d445d38576174a372c763016e1d9a085c38f06fe116419f8339067a008c311810b0a5a175c66d8d210c2a03ec518876d01e61eaa296c7e1016e1e92085c33f06720cf4510852c816701bc0b487c10dae11543ee80d1071e0cfc19c833d004608f438b80ff0f5a0aec372810b0eba02cc51086151785042e2e1823d067e0ce419e8e2f0c2a28cc510810b13f91c5e2e185f505b618a2372c38f0672008c07f87ad05761b94389cc09020a2cd2372c33905ca095437244178fba004401187a1018e02dc19c8bcd071e008c07f84168daf1b5c3f64707850601ba382c33f06723c92343c6870cea197c3f846e591821e4236bc6750ce6201234bc6970fe2196c3f646978ce619844064687901219843f5460b83fa18522f1c6590f89172603781690505134619f83390b7213422d7c5b70bde189a2a3c8051012193c403452d943e1852283c2fb16d90cae293878a85db11dc36d41dd8022008c05f841d018d05a61768e990a0e0bb4068833f06720cec296822f0a8e07743b8832b09be05a2195c391067e0e1c19d832b0b5e15922a3c3390f1e077658c81dd18b514b6176832e8a0f0bb46a744a18efe1f4428387f886431fd4296880685db03441c7837f0672004401185e305da0c8411a8547045234c42118d2b0b76031c22f8184845308a42504547867e0ce401280110666132412b818085db178c068833900320e1c64782ed0b920cc422682fd0656151c3cb45c9867e0cec134829909c61722176cd31053a34ac17682f9066117ae2dc8d348bc7034419c8233191e008c1c782d501fe0b8c16f80110bc6201c2f580bf130917ae037842119d6201417f864f1011178e011838f05aa03fc171823305be01bc1bf801108ba17ac05f80c7083e33ac17f85e28bd70ce44c9435786ae31b22f1c5e30bd61fc432787ee8bd71964332880e8bc7202c40686530fd9177e2e083fa8ba703cc60445b38f8601bc19d82830f7e34cc33487bd0f720d6c20a87b48b5716ac40786610fdd16ae33686550fe10bd617a880b0ce61fba2d2c80d0caa202a2a3c0990e2e2dda15cc4ad05721dfa256c77b05321efa1a2c6650f710bd6333866d0fd90ae6331877c845b0cfc19d84ad0f79089e19887c083ef09d4134833081a307dc068806f07220cfc19c8387067608b415c857d0ae2291c64882f5044e09a414e85e309c635f42b087bd0bde19ac40042f58672034403782b90afa291c11681f7067e0cec17a82830592160c2d584651aa208a41a287ba88cb1ffc27e87f285eb034419c806f057215f42b88c91065607dc19f833b05ea09a414c84e30b661ffa195c391067e0e1c19d818c85eb034419842b983ee034419f833b0ffa3544271826904ea089c114834506621efa0fbc2b90a8e1194037822d0572151c1af84d501a20e4419c83870b4a15f42788a4703ee1f043fb8d230aca0a64195819705ea05ec0e045a58572151c40284f70f9908b61c883871d4208b21afc5eb06be20122a3c2270a8e0a743df84f50ee50ae603785a50baa34c40fe82270a8e178c15c85d30bbe13d433587770a7a1dfa2efc77b09f61f322e9c4e909de1dea2d2c34508cb13ac2748804868b0c3c068806f08ca0d122a3c2a1044d0d1619c833d100a0a0c3fb857d059214f45238a4906891196187806f067a177433886730cb60a0c3fa87eb101214f42eb85ef15a239cc13784990c8d08c62eb85ef1af907de19c833b1922135c64541178b72133a068c20903ee0c9419d833f09be0e441bf80d10a8614fc08b82310fea13ac27788051a861dea118c4e90b4a13c46a187f6822f0e441bf820903ee0c9406885430a7e0cfc19d84df0ffa1fcc2d284fd1a861ffa068c39106fe01bc0fb80d10a8a08b423285ab022d08b619d833f09be0ce4529854714b5045e03781f701a22b4411680250022045a116c06f03ee0cec19f84df0ba60b24305822d09e22032116c3390cae177c11682310f31182e3ff86571005177e32b85de8ba701bc0fb833b067e137c19c88050ffa202432d87bf04621e5c116835e8463154463740d186760cfc26f833901a214f42dc8283046216942e4c8050ffa0d7e27c877a83ef07dc1c383911d420dfc19f8339067634c40fe822704d20a842f184e31afa0ae42b085ef06bd0ae61bf833f06720cf479f84cf1bf5089e1c8837f1a5600742dc853e83fb09942c6801c83ef0e1c1c88ea108ca0dfc19c85c909aa15940fb856119ba174c27a84f109d21fdc3be87ad044e07f4740879105721f022e9c3870b92135423283910ac233740fb85651d420dfc19c88050f5613ac27c87f50ef6089c0fe8e810f1e1efc15cc5ab057229322e4c33f0676172440287fd1aa21dec28787cc8b9311941048325070e0e44750833f0676174c6a884e304522484305877d0a1a17222e9c38707223a841bf85610ba63a042d58cf48c1701bc331850b0eee16ac3bf45c98f9e142c3ba45ab87220dfc19f801f070e36ac2f78d2488cb))) (q (ReplayFast.packedGroup 6 0x12b43bd407980f206fa250c0e505ea128425280cc8303060419944ad9aa21ff2250c683092b002c4038509101511962df823085eb0e1c17a40e5870e039417ac37f079903963e682f501ca1f3c19f833b09e235443e540e585ea0a8407287d1022f1a1469540e585ea03943e687cb0c06045c27487c885eb1f343ba84650f9e0bd43e8800b0cfe0cac27a87ca85eb11943e787cd0d0a01bc17a87d70cbe064c3d844658eea142c3e64459838a082419843438fba1f3c1a187f6882f05ec7384401847a170c2d142c7858e1e12087c10f082d0f7e2e0823086570cfc19d832b09bd02960528b22849b16a4126435f818e03da068c0d106be1de2195c3910022007c00c838700460cec49089150ac10a26144880505121ff427587f48513119427484f10fed0936144824d1d750336066800b0f8503ce00580f3101d045e1c8837f067e0ce408b85b902f63f82190c3210f260cac3c74321864214ac29487f887ab161c3224117867e0ce408b40d181a20d7c28587fc821f122c0874397805e3ada1b4c11d122d0d562da8608868b0cf42c04129824a04a2165c1e31ddd00fe2eb803e85830e7c1ae4287850e0b02162c2cb05890c9e32f89dc85e300d41a342ef877e1ce2164c29d06a90af61dc8e7c85770e7424a41938b6e064a15cc3bf06d10a4617f8ebc8017180c00542859dc618f2141c3ad0db908ee1c185fa821b002c06687c3045e01bc00587ef07be201c1c883870676159469987f901ca14043bf40e5867e0cec6a840d1867e0cec1af84e30ffd002e00580e501e6033403780d105fe04343e7880504760cc414c850d057108ee005810d01ca08ec11a877c8477002c08688050a1a1f3a086c06f0cc61f34086850f0ef50436072806f0cc61f3411a806f0cc60394079800b01a20bfc06683310a1e12b2068c80d0cc62022005c0d10836039407980b306760a0c086800b02d21f843d28e691a661054210878110061f9c3b0828504750a0e07280d10846161c19340d181ca266c037839701ca0a74079828306aa175417f832d016608240e28401071e0dfc012845701a213440ef8e691d9616e41c7833f067a008c690809a81a302cc03780b70cd203443ec40e5819a01bc07287b90cd21efa072c707019a0a443ce87b1019a10543da841b0f6602cc1a187bb1cd216cc3b98421050a1d4c03280e4852334c43834283901219a43f8419182f60cca079c06f0c6603cc0c88546845b0a4417c82d30659064632b8651101503ce319806f01e6064420d822d021a0a0c3d1828b81660cec20a84210fca1f443af8343050e1fe47348d330efe08ec400410d883608f4086428380de19440c8841b045a02cc19d879f082a10843f187cd0eb602dc1438e691a661dec3fe823b80ca0d6c072422d8fbe19443ed41918322194432987ea8323201c32e87ee821b17541c8838f0022008c21085bd1afa180416980c107a903ce066806f0f8619443df40cd821a033419d80f31cd234cc3bf880109ea201a079c0cd0fa21fe405983430fbe16ec2f384a0819b01bc079810d08360334037866b016602dc3e640cd80de19ac19f833d067639a42dc8d3308420bc43ed877b0eb61ff420a8d210b5a0a2c2e881910fc61eac066823b05de0af434c86d10e9234c43cf41698fae1fec1a187e0821b01bc187828282170c2c73640d186861fa205bc7f506861f6a059c06f067203440b480b30576042c1a2810d0592116463680b7101e18145e6841b0a5902de037810d016e0d1408586550f461414116875e8a0b02cc03782bb021a05a42108458816f02cc08683450592042c0b480d100de0ce43e1879d18da18145e680b1016e1d4c20f87b288b316ac3e287c30ca61ee2087c6870f8a19743df410d821e02cc2ea833f067a182c05985b7068a03441c78339004618a42fa80ff08b2045459a810d15ed11665e18b9702222b9220bc6870f71043e05985b7068a03441c8837f06720e1c31686271b0a043c5d44345821602cc00880231dfe031a15dc2bb01660bd62db82ed83fa08c215dc0b3071e0dfc008802302160bb420f845f018e0aea176c0b30216004401180bf05760b261c7837f08ba106c22f42bb86720612116c0b10ba5042e69880b281e703cc40386750fdd03ce335866d0fd502ce0b4806f050608b4176810b0f5a0aec1648023071e03fc03783390dae0bd466d876f01e628c411880b30b860d12085c22d0592172420b810b047a170c118422d82d201bc14181690f820b24068806f0dca08c42df87bb0a0a13ac11644178022008c38985e2859301bc0b482c90f7e01bc0b482c9082e196c404441780de05a41648804868b0ce419e84170b8207760ee83fa81670cfc19c8011067a008c05984550c2a1e8406387dd016e288217ac0d106720044011862d016611543d080c70fba02dc5e142ed82d20344037801100460bb416482f5068a16942fa871711e6031c0858804868b01bc0b482ed05921efa17ac6971b410bb60b4806f067e0cf469082ed08b20bd43e083450f851166068838f06fe0ce400880230e2e1704063845903090bb666c838f004603fc17680fa8b4b1694333865b101d1c4e068871702d201bc011838f01fe0ce4389872905ca095446087868e530ce45f98339020e316a389c23d0b8608c4011838f01fe0ce432d87af05761c4c11e85c30462) (q (ReplayFast.packedGroup 6 0x15bc28c81ef0766164406784ef0aa9172e35c834c8a6b00d40eb85351d8d064e32c88b103262362261c64d09851406280886912dd17261d98e368b8b113417d8d8e82df05bc32185f9037d130e4e08f630e86130c28244d1839e13422dec84500ca22da2ddc8f70e322dd22dac4ef1375119e458846711b911ae4e0888708d626d22d9c9250cb623f2162c9c5058a16cc339866113b116ce16289c512f619644bb45ad8bbe10a22d5c5b70a5516a64af89a10cb626922d2c4d7128916664d089a50c9e268a2c1cded01f9130e324864304ce161c00e449587123eda1d5c3930929036e1d586f6801b003406d42578986095a281c6690a051406335850081a70ef406940d18bb603422c0c4a50581156e1f7845a8aaf010c060443b8aea155a1a6c07f069910361f38df487af16242cb862a86ff0dfc74d40db87ae036c206425784ae18842e54239887608e2127c299049d142e334850a85730efc15c85478d5e143a296cd9b0ca61994470452b9a62179c0c14529938226fc32a896a8a1f3864728827e8a1b0dd46a944f3857213ca285c66f0cea25f2284c9a70cde268a282c74b0a0a270c338896e8a0b19ac334866312d9140e33a865d13011406328866912e113ee6cd8631119113e618580b687eb0fd406141338266343a27ac9770a0625ca183c30b060e159a193c3e71ce50b164e28d13137a196c4b542bf89ea23b4162894f057e2552179cf5305e63444193866312fd13de4c78663131913d6187894b11d913ce39e8e191a950ab666e8ef9055913ae45788cb0caa233226fc66d116113466eb8d6c895b0c3c14244a7807a105a250cf39079e191c161419983320702127c1e5049d0e961d2843902d50ade13782b6892b0e241f6856688eb13bc1b04237864208da232c48f08dd117e2cc858707f5116604480a288ab0f540d58a72821b043429f4417810a029c0134401810a38fc0df43f387520ff439b8b5887d70c64249857d12d50f962be889e87bf0a2411243d5836212f21e8c02f1cb20d1a1e7c2751a5a348a1cbc0eb072e0f3c6508e1518110f3e0758f731eae02f21cbc3f319be0e5c3b2817d052d0d461f283508733047408a8bde872f0fcc07580c28723074c632438f83a6317a1c3c4f90ced06be0d7831704490dfe006890686cb18cc673436389620bc21a9c30b1a1d0cfe5ff8bb7156a3854646433b86c6159219cc69b072d0cb60d881ab15190c861e1832086570f14606432983ca3b3a190c43d0a4606fa18acaf31a2e2b82144c28918b20c5462642f582322b7a176c11f18990b4e1e18ea31ad50b1e0718dce852f0034731428b863225aa144c3131f65094e10888e4846f0f0c7508cf7037d077e0ef8fa0846b081c222400b801617a206dc00b01b5066600581988463002c67c416b801605aa116c00b1c2108a60058474842f002c2ad421580161eda103c00b1d0507760058e24837f002c1cc4179801605e2013c00b004d005e00b8252807700ec3804181805a0f3a0b4c2ff0cfa39fa08bce290e05043e2ae886a821b0b9477d40ff833634b2079c0f310b621c4108887c81e703cc42c821310c103ce107821b10e503960a48e4e81a317141e840419e323b5c6b380411da2104c7e340cd84ea0ae432540b78016367c7e1864681672c1c69681f480df0504381402587363a42011c1051ab1007e23d8d9e80330ed41cd836706a60d92008c5791b39002e00580110165002e05b800b019a004625282f480170bd4005841b037d002e072800b003203cc008823504660094087401985fe0a74340832c8023002c07282ff0022007c00c802306761d5c194826905320342005c0e500de0434005406f80de004401180c700de03cc05b838f06fe0b7c169870504aa117c71387f906422a9c78d406f81ca02dc1c7837f004601bc341800b0fbe045c3d1822d01fe117c07b41178d06002c05b828b037d01be072806f021b1a040df406f85fe02dc03783eb0592108c08683d481e702dc079839106fe08cc2a240f381ca0b240df40e5816e03cc17a8689037d02de05b811701ca043e19f833b0512354411440e5867e0ce41ec40b7832605a41c8801100320e1c19d818100de043c210841b082a039405b8d331cd2158403d81dd040e1dcc3a987bf0f6a1ef4032854d1591081e32f87fd09f61dea0eec78109f6200a0c0c37f0d0a0b1a08bc391070e0cec17a81bf0baa16dc342821700de106c17682310b06045c1348267052e0a7415080b71a6614f42b0818103ba313411b809f040d045e17a8117037d06060c087bf0ef608543c7418183021e0432f877285db0bd40df868503f90b1e1c383cc842f08fc2fa8216856f09940e282090651085e2ea85b71af9077615b87a7058e1e6a068c91501a105a62db867905d902de07284a7016e197c0b441818436085a012c705067200940088180837f0774072832b037e201427987fe868709941378458867b07bc113c0351c11077617a81dd01ca129424a41dd8bae0ce419e85ef08020bd411385c108aa0772113c2f50cf601bc1ef822701ca02dc338834287bf12b41ef4401867e0cf420043df844e0d0c3e083df05fe19f41328458844f03940df84a108ca0714104826f04ca201426882270b7e0cfc19c821b04321df420b879089a30dfc1c3867b079912b607281bf867e0cec28784f70a12) (ReplayFast.packedGroup 6 0x23e047803901cf0e7c08040c9897e37e40e586e706c613fa047c0c901ce1d9c3b28b99023a00e41dc80a1057a122c0c6851b073e02140df842b1d42288c5ed8bbb17a604ac08d8f1905de023c5e3840f082a37b4352825700662e8a0c6c0390a360e7c1dc8085037e3a8408e8a2317b62eec30681cb039e1b7c5d140e781921d9c0738a6e82b713fc267843681cf00e428d83b91d420e7c7d782bd0142122c57089ef15d62ba4095842d011e1afc1b480f70db206fc24a815b15ce3c6417783fd081e10546f68dd30c42095c00280e715ba072c676415b89aa395435986f506de1182064c039073e040408a80c90ece0aac058c119011200e405182bd09160ee47d7851b1d422cac5a38b5113fe2d5c0958f1905de1054207810315f602d404283c5085637b4047862104ae1af435f80e70eba12840ad81cb035602c400140d58772146c0c686410daa1002064c039057a00e4252876705560ee428d80c906de37e2064c6e70eda0ee428d808916a22cac5ab812b0afa0dbc06480d511010aae050811914f90a3e7ef874c83e70f0c764403980722ea408a803907723b24652403985562ec408a81f3055600e41ba874d1c8a1a6c5a9828f1e562d2a0f9c2ab17620aac01c81f300c602241ba808b014507ce01781f316b10aae01c806301120aac62480a28557022401c87750e720dd424c83c3005e3f3c680818115c21b9c3778add0e921a8c3ab8ae71c1a101c06f82ab12921092155ce4900ba00542038499078608240e2810107020e0c1238fa7057211fc6ab8f4d0c7e0ab415541318262157a3bac739175e00e47298f1486733e2419c47398ece00e43ba812118920dd439c47758ece1dce08c8b1c8ee33f3c58a476f86e22d1a3abcf2b15cd14be031845889033cac5a441f386ea0b1a01cc03903e62aaa18fc71f0a5d07ce0f98039156107ce0f980390eae0c7c7be8aac863f07cc01c875707720c7c764811d15890c7e2408115152107ce01c8a74831718ec1e18567124207cc18f85e5031500e601c8b190ece265a01cc75700721dbc0508bab17621d9c7be87608edf045401c433b89320ee4080838107060cea240c0891f7d00e63ab8adf0ece00e408c8b5280731d9c1dc8039023212023b6c36f1bc112065a3804f09660dbc1a386e719c21bc477a8e171caa240457d8b51024a0ff421f84808677013c1d68ce10de23954672812503da0cea3b3c3b91d911d9608e8a948ec704745ee4761823a2eea3afc10517d11d7608c8b0c8eb704ac72d47599e5631a23abc757022a3cac08e8bac8eaf0bd47958b1c8eab028453a4753866a120c3738dc8879f0ee41cf851b05870b0c1e780b6894312dc586418d8772146c32084a109fe078c0c6474b8772146c2b08d231e6d0f5e6f6823f01f106361eb8fcb031a39fa2c5c58b1f391d2674783931f1112762df8d3485070ee431d849d05051d1e04286df001514be30285770a5d11b6095846c8e7b0bc430ec1cb0c391c5e0428439037d133e2df84a9099d08d611a81be8dab0b0c1e78e7e8c830ee41cf851b059a128429f461d896213fa047c3b119c21bf4047846f03da18cc16742cb8a360ee4750839f0596078c7d58495086e16fc72b45cf83ae320a24bc10518410c86093812b18390aa61ce861c848f19041c183b907960c1c26341dd823e2c5a0ccc3b9087236c40ee82a9064101ee12386d50b9d0146028819900f5121640a815310f50fa60428fd2874f10fc74742a9892e35aa0eec39d0772021421c80a71a2e30bc72181dd028a0aa4796827d07d21cf40618f1f09461c5a190c497073a0ee4042832085070a0c6e883930df20e9c2424745805a00ac56e432186421cf621c808507d23c0a39cc0770e7d155e1ed85568e6f0ed402a8f208e53041408a8b928e3304146014713885a172a191c3b302560c8c7eb40bd823a02f236fc441088639cc36f4707887e343479e4705809e3c2a018c6d700622a4a380c5191e5117160898a9a850b3b8c142422f845e171224ac39309291bde1cf88f0886f0e7c7404401873e37a21e2c39f086d003600d800c82d70e7c0b5422d873e08b21d1c3a30801045e1e281168dcb081c31344578e86190c2fc84568dbb0e041e646d7956a021c56043e1805e0dd41f0469984f6138474e4697838a27ea344c937114e086c497461d89461872343c1ef19a238e47bb46858256049c57e46838eb205bc42a46818ad62a0233fcfd71c7210ea33ec1ef1629130e31a84c28cf72c7c31a8b248cef03a40cc418983123b44765465b9b6a10a21b6c36d042d143e4848065104d0ef671c808c8177392402f8009002a0ef435780bb054e3a2c287465984b2168a324c1091cba2be220bc043082d176e13d8f5c86d7176c1b545ff80ca231a2fec5891a750fc60248e1a86a317f42ff424b87e2092c1a845ff8bfe06fa300c6011b0d0e9e35c83a68c7b074c6d443f583ae06ea043c1d707ea021a01dc36f007518c60f78c768c533b146df460b8c5a33c431345358af212cc29a43f58c121aaa12cc25907e9176602a8d4a86d717641b546098e5e15ba300ce431e5a3d5a2e5c3350b963f5a2fdc02915550ab61df82ac8bd32f5c0538c128bc73a9c7b28d2e821f1a44087868e850b183c14245d391d6083c47e45d181c6206a191c7191e4d0036010800c863b0c8c18e82b88adf))))) (q (q (q (ReplayFast.packedGroup 6 0x1443b38aae824f047419f405180a202f400b81271e5608aa093c051002602f417783bf0d5e176420282470465014600b80bd002608545b7805101423cac08e8126850b0c7414241279c960efc38c81271f5e3e92093c089027e0adc6628c1519860c642be812705590ade044813f0256041460b8c19063215f4156c76b10fa0f1416c83aa848f127c6ec86150ab5085600b80bd002601440758b6f0142077470a83bf042a3ebc51d423d8236318210ac0eb16de02840ee8e15010a0efc3578ed5007a022410a851b073e0da41e242158236318a0eec0a7010a00f41234051817a0efc76a84d50bb20ff40098b6f034a03ac725801701423cac0ee81d711061aac35284870d9e1a5437e80510af212cc6818535044a0fd4289837706f2199c1ed85dd0852122c252846d198a042460f405183ae220c3558055007a021410a86cf01122dbc0d28e4b00a208f425285790a6a089430184ac847b220c35586cf03ae15e41ef41dd8142004c00b80bd1e56008c51f80891c960144086c11b189903a60828c0481ab03ac01e83ef093e3dc47748d31001a0312064c23909fd02f6074839f020202f40448767014603a41dc8faf01a902f607480170026032400b83b91d920e7c080811d002e004c044811b1942043405e40c9873e04041dc8ec90192047404481dd0236043465140c98a360ee41b780c881d3005c074823d055a296452889e51e1a0c92156c23d01d207141048458847b03a411e8243002600f407580be8457047408d8ca081d3005c1dc8ec903be08ac22c8013002e08ac3b380e8854f047465b40e981d20474639428387b603020eec105182103a662180e911ae3dea074c0eb011203a4028828281d30cec35281dd110639ec7ab8c2280a30ee4075803d010a029c098825901d2066475080508507233c0ee42479eae19da115c0170ece0284115823383be005a115c0891a7e022a0f9c3ad009e12320efc11d18d1077601a8ec7004506f608e8ca883330a9c18380f8831b0dcc59d418b88aa12f200bc017163104c67ab8f450c02107436e4017831a0f0c00b839f1b4d005e0c580891b22005a07ac06307a9005e0c68013002e03d45408aff1c9603ac0938b4b1caa0dbc35986f512020ff4774810916a503d60c6818b002e07cc22c8e4b09320f0c04483cd0702091c07a8fa3081235ca07acb1b09322c741b781dd01e9005e0448013031a062c24c80171e360ccc0f4844f123605543a88824802f004c0c6818b0112066411580a3078610fc24c8d6b0262029c07583cd1ece091c0f58017047a08fc0ef401781d6010c0de8d1d002e3a5a115cf8d14e9077e2cd89f9056e18bc15f41dd892615dc4c5418b831a08ac119818b011201741568365163504f60f681de80bb12641ae8e49048e0e0402e813d1f4d062e0c682330456004c10481c509320b4c0388375005e012c0c58b4b16a60cec141869b0dce2d7c1a384931b86262a0c5c0130412071424c82d300e20f0c21f813106ca07740c58383079901c621f849908060f0c03841dd968e2d3c25981dc86cb0cec3864071880e057c76e847f1f0e1364038422b831a0f0c119849901422a0425983650dba08aa1b2ca7d15022a1424985770c0a26dc4df83498b7e34f2119c1f3031908ae050863b01a629ec1b7828283bb124c2bb8605136e26fc2df860a831b0774031808901460f9c0ee822b00261a141a48afd031a04245a8418d86ea08240e283b90a363a841cf802f09023cac1d6818d11de037c0d68233161e0e541f182c308010d260ee8f150d6a1c54359869f076208ac34283e7073e0ee428d804b00261d9c1b286f70692006c054823486cb10340ad848f06c90d2678a86b10dd200bc20084b106ea373c1a480df0aad08ce795849f07de0e7c1dc851b1cd6050c0df86d50e9e08cc27f422b83ba018c04480a307ce146c1cf83b9010a06fc215871703ba3a8410481c50556056c319822b03022c3a115c04b076204ac78a86b30d6a1a7c38a84650819056e1dc851b059e1584115815a881b33ec58643f9805e35d464c43e783ba2c7c78a86b10dd234045904339866a370213ecd01165d09666f183931b0e390c0a28f2d04fa036412c840d19fd07760ee8a7507723b24009833915ea0ee47d7851b073e3b246ca81bf092a03ac01e8ea101120da622180a71bc6380c6f6862b095214fa19cc089021a0ee47648d36863f0ee47648b1c821b03ac01e83b91f5e146c750839f010a029c7ab81bf1d16380c05f8de3092a37b4254810d09fd0af6302857b12f107763b381dd14e90ab65a981e382122bfa0eecd371642004c0f181dd1639078e05380eb007a02247ab8cf11bc6380c06083db07ce2c7c09589f71606168c25c82ef0dce399458d40b189060c7a047c48f07f1004e3b38013030900e635286e70e7a35b2009c03901ce023c0318089014608240e28767002600e428d83b91d422a740f184ff086e1d2c267874701ed004e0588aeb011e14bc1d887670162023c02580390a360ee4750839f041207145748f150256123c2168dd30d661ad41fe86f50e2a11bc31982cf0ac2135414a8ae71a9608ac00984ff086e06fc26786df01ed0aae0f086de81630454058876701ed02c601c808f0ece038c0c680b10072146c1cf83b9010a06fc22084430ece08240e282cb016906361dc851b0671) (q (ReplayFast.packedGroup 6 0x1a946708341002631dc30681051caa32040198bfa809300140864033824a0edc24c8706800b03ac7ad8f57153d000e01980eb0006001402488d7010e029c7ad8c5302122fba053c0330006012404381db000a1d7a043c8d701d63d5c7b54049800a00cc0248e15023a3262024c0e9000b000c01980eb03ae18f40828bf91eae113a001c003006603ac00383410026022400281ef067a3ab435586a50d9e33846798e4d009234740d280cf043a087c2ba8087198205340a884a5040220b2043cd1d034a033c1a080131c961cdc09581051835001662a80030e4a001a001c007000600141a080130b9d001600383410026315a001c0070006029c75686a90dd60d0400980870009029e75686a519c20d04009860d1cce18c464b40878006001c24c83b71d5a1a941a08013010e32fc082836f074e3082043cead0d521bac35584870682004c79a8c9711a6340a002ccbd1e6a3332001c00700060d04009803301122dbc72581130e6e125c09f8321096606ec43681a51d5a1aac367834100260454082811d17da301c0bb85790a6a3ec443b811b035e0f22001c0070682004c0b28d69006603ac01e80070682004c08a80871d5a06ec36186ab0d520f6c00281050d8a1bac6ff8003048a03140538c1d1c9637942f44087834a00cc5b780070682004c75686a90dd6379463b4033800e0d0400981151766001c0198ed709aa04540938761076604540f780870ec5049e7958032810f220c39887008067001c08a8ba7006a04540438033006a045402780b98c2e2ec2043c34100260c7a019c08717a9001e08a8007008a2e9c00380331ace01740208045022a2eac0f7805d01120d6476982010ae61692003c1151752313c05c8d1d009200cc67986b70e5e001c1db84990ade39f46364007800e31aa05cc0b918da0e7c003810118d502e60d28033019e313a019c05d066631ba003c007026204740228115020a04e2003c463000e045401980b9039e049c6dc8ba8824f04541d0811d17ba13145d140b9810a001c0198115024e047402e8bdd179a2f7c262804117462f4c2b981ab0171049e01981151b722f3c0938f491309049e08a805d1b722f440f7812b07622f0c18985731c1500ce0938fd700661ac2088c49f067100ce353804500660474082811b072e3092003c3b1010a001c0eb812b1d121cbc088812703de033c2c884ef0e01049e022823282272dbc7688ed6822304545d4805d010a359c6dc84b10b220e62003c05d00c604c40228127192210c40888519000e313408986a5191a39ec7b98c30826304545db8db90ec1049e08a8045024d021622c8131067602247e08105047a02147d68376810b08f402281df067604c4042434b9b0e390c308814504f6151a11ec089014608f4098833b022a02241a58ba5023a2f746d98fc1179d0d2e11e833b06ca04545d0811d1e2a2eb43588db30dd234045d4423d822a2ebc19d804b047a04c415fc115176108f67ec849a826304c402286e3047a0afc098423d826201140828115172104e65ff8bb71f5a3232098c36902720cec08a823d023a3c5435886e9023604c41a58fad18bd0d2e08d839f153a127c21c8f2b0e5a0dc45e24131823a0da409c811502623d245d64131867604741b4813901123eb4098804b1bee30a211ec36902720cec0258115011208f45d781311bee30aa09cc10506760d9c5fb802900963c546ff86b1039604e457a86e9121e127c1c9834a86cf0d9c0828bef023a22f40828bf486d304141b48bf2826318041c4813086d30eac1d04367820a0cec156836706d20de41ca804507573eb40ef439586ce0e541d0c11517510e56156833b06ce0da46f881150afe2e821bcc11506ee2e5c6f8857f171d0dde0228bf286d3012c0148617022a2ec40228c6c86cf0ab419d8dc51abe1aca1a5c39f0a8612c41a583db1b760f321b2c115175d0cfe08a8ba686772a3c08e8aaf020a3eb454c422b811208ac7df836f1c8e2aea19cc6250ab50ab602e811d18fa017418f8fad05590cce02e8045063f04545d9431d9c92002476e8407076a1abc2ca82ef1f163b0c6b28d18860f217445c815111590bbe720836685a71604252865a85971a0c163c06511b902c628c80b0857f10e424f83a0856f047465742ad820a2fea155ce6b04c70e247644259820231d2123cfc118d908ce02e8c6e84571c1479a4215896616420ccc42d011f0ec4095808f1e29056e1cd810080bb004c022805d07723b2437140bd8a363a841d1408b9d9203da038cdb901450176009804505ea0c7a028c11915d900e61b982c6802f01fc1d88fdb0671004e00b811d00261d6405e401380a2022405180890026005c05e805d1e5601c40ad811d01120dd4045803919c23c5412d415b80e202f400b8f2b00a2098a038c017023a01c2042c0891f8101c60388013017a022402e8f2b042a0efc357815b010a08240e28cc3078a06041558c4082b7005c0388013017a022402e8209038a3cac10a8f1519c206641158e9102b5066651d83750071056e05380851e560efc12c8199045604c405b815b18f501c600980bd0112005c02e821500a204740428f2b0412071456683c50886110408d82cb157901761df86af0c6e08240e2807100b9085602880890146005c6248017023a0852115c3830702029c1df86af1b0e066430884f2842b) (ReplayFast.packedGroup 6 0x16000801900ba2d740018b53000a006c597857300a62d2c01d8b41008a36e45768a81006e3dfa029c0190002000c7958b5280370064000800316a6127c1ce801b06ba2d2a00dc019000201745ae800501422f245404019809601740008b2300320284795801b000a00045e48a748097000c0008b1c803301740008b2300022c54001800103de00642c080530932127c5ab8b510aea012a029c2c10033000c0008b1d011201c4000805316350016002801880670ed4357400580660012025c3190c6a399c24886b70d9e1cbc3888223070e10ea019c00300022c740198001162a00c46f8804b00a70004723836f1631012e0008f2b1635012602a83ef01d6347430f8589199d00ce019804180021d52019c03100c6127c6f8805d073e000401989f713ea2c6458a83e306ea07847958b1b09ae15a437c86b900820edc219828f00a6172456f81251ade2bc2020cb1b09ae2c942b8867b071a036c4ea85171da6150a00cc0011605004e21e85f7037d001e31a88dc8007000c050805d00022c8c04285190766006400983350006000403f80071c963c641fe80410eb62cb2020c0850032004c0008713163d001e003801b80022c6a00cc0070006017400080411635004e003800300ba000459d8b431c963c6459f83fd091e0c8c0508b26800f000402e8b23010a01240018001014219f2002c0011641000e00c80011632001c04280310a320ecc002804b0006000403f83351a0212cc1ba8181009e1b9c1e886050c0e338471881a516b63184046813d161d001e04280310a32001400080190006082434b805d088e0edc24c805f0dce004c21f80070ad6340459d84d706e6006c06d4007887e12641db84071a920bbc23f8137000d004e02f86e7000a0214680801280bf001401883b319c235fc09286ff010a017c00280310de200042b48b1a80bf126428c856b1b2d013e02787231a01004e00c800102122bda002c001003229e44ef805d1506000c1048697010a12cc05283b70932017c215842f14e20014043871f0de20c6c53d84071dba1c6c0af400580be10ac00080a5010a006453c84b30026017454186810a32000c10486970892013c314871f14de1bc418d8a7b01a618e4002405f8002029424c8085003229e4009805d15061a0419a8519076601fc02f86fb14f61ac43958e4907e2365a052c0850002006453c84b3066a017454185190006082434b808914fe10b43a980b100be29bc5428a7b094a0ed41e68381069604245384003810a000453a87710032000a047c2eb03d2010c68f4087950615b454240858002004c59040198026000400c804500a10066018815b00022c7c022805d000201fc216811914de3f7415783fd00322b9a009c05d0002004c0738b1e8067000458c83e114e9005e2ba8f588027123c0098089002e080401980011632011417a4033802e00cc19a8017000219f421684630766000403f8fd702561ac435a86fb0e2a11bc33d854b094a24fa00bc001002e0174591405f866e0ecc03f837b0635005e00080170b020284073867b14ea066458f401780be000458d80a114ea005c58f84d71c7a014c7e68ade802f00041d9842d02323c540478adf0d66011437a8b19002e153c14a405f80022bc40738b1f091e017c2c080a1164a16ec53a405f80022c6c5788b1f025a135c3aa805386e607ca027c4b31f2d012602783b3077a3dda019c001162900c602e801380022c8a003c597000a0c72001cb190003000400180e70109000600080031e3a0212000c2ad000e00040258029002600c46e286170d661a7c022811d07f232b2018c11d000e314a009c007022a2e9c0008029055a012c08a80b88003001c1568003022a000454b8a910b22033c10a84b1065a36940184001855a000c02280130066000401a8cf31582182435b40338026011400382ad00061b5c10a8ab0802701140018085000e0ab455a8a3f157208ac0918ab7189a02ec2e240078006047408a8089000e004a00dc6331cde07ca009cc691f822aba003c04517590016724805f076e1abc20384991f4e11fc18586451f16387c6ae40038142006c08a8003000a2e9a001c01b0006001c1a08013022a041408e811b173a2f7c7a48bca800b006c00281151a122e8200dc01b01d600140038049006607741a0801300a6013c1b78087014a391c61140a58682004c0828bec810f0dbc6ea8e0118ad014e1a08013184e31446848c768067006c00280070066043408d80a680670d0400980a50065012600383410026000c002801b009203ac01e829700a607d477880be80a7014c258819e80a7044414181bb023a05ca024c1c909ca014c68e401b80aa001476b8e35094e3c642028b6f03360ed400383410026044c001836b1c960e7c075803d0382381c2ca8ccf194e0a4c2c48049022216740df801b018a103c3a74049873e079c6fd40058006001c1a080130112001402a8e4b00922dbc6b18201036e1cdc2c08ed702260ed4270813f0b2a13342c985470b2e0cbc1588643061901260028e4b0006001c08a85811dae13545d38341002604545d98115175e19fc5da4005800a001c08a833f17560d04009811506de391c5d9400580060e7c00280070092021c05381d31d5a0cf43528ce11fae0962053c1ef18ba04141138bf1023a38541c740878682004c1c880339d5a))) (q (ReplayFast.packedGroup 6 0x2ea037c06f0001020e135870880ff3ed4000407d8b3201f44d58657134d01f63288663135101c6282850b00e219b4332897680e3142c4bc867313ad01b6280852880cf00041e3808d0bde148c2b3405f84a2030a02ac09f0001014e000839f08860432025c2d701f1012625a84b31f2500f608a84d280732d3c589806d16c100d6000809d007500ae75f8000800b027400040038106000609b800300e200043b380670072001409c8034800b01541f78045014200ec795803d1cd618640028393059a0dcc5e4802b00fd00f60538fbf016100d601c876700e2015402280350076091c03880551f5a127c19c804a807301541f7803d055600e201ec7671e3a028c01ac49f00aa00f406a80491dad000600180010ece019a000c00300e201f402a8fad07de127c1ce80450a92146400081310576156c2b58457121e180c2158085007600d43b481d700a63cac624805e810b015424f855b0c460fbc15d8131007a03ac30f80d48003000c03880550002021430182630285021603880551f5a011404287270d5a3ab469440858a3214ca029c13f010a014c0ba8c5881130394242815502ae2042043c30505d101762b880f480ab017408a80708097041408d80868083083c45f40058096028409c80550076127c038808906ea00ac0208571000904e609b8f1d000504de08e8070807700ec09b811d14e904de6ef8aae8263128c755412d875e3a342f184d503da1c02095c57b1e8504a62bd8768821b147c05d40f58c6a2692039c13500e6337474240e98932231a06ec083002e3a84161849509b23d0475340bf840e33f2015c39f0946186401540bb81060eec0df40b3823a04643248ae6814b047c08e81b101ea12246268e730b2500d601a85fa811b16dc313406189c6158a01bc10d0cda1984471403181ba12ec685869909c21654697827507460502015ce0f03963ab422e86a907261bac1b1853e80370dbc0d88de70c3a034a00bc01709323d2c192839f0036005c0ad802b006e01c2015c27104ca006c10481c70b1a0e7c2cf801702b6132475f84e3033d006e00b83b71d9202741c58070802f167c2c683250056005c1cf84c9003602341cf803100c1023600d802b013a0292030c09d017d00c62bc84b3073a0f2c04e89b70176123c018401b93c60c9413882650412071c2c6859f0056005c1cf84c9073a2d9c192801b04e209bc132827306ea3c447008a63147a04641208a2a806f00dc0528f13017d011e754816a802f2d9c1928209002e0ee42cd858d04de09942d0823f04863b2474883310c8e07f41c5808314860bcc313851b059e025407c823480572d9c1928017077201140128ec9005602740468121006100ae10480a3047e09c41328209038e07f42cd826f0c8e167c2c685a1048602cc58389f3008e132c0b582cf088a025407c401b94aa04744fd4017864a005c00d809d0776082413882650b2a071c2cf858d079a39f40cf839b0991006e104801704de166c325827104e602ec00d8205028a16540158573091e04a4439888d0aa22242015c20904de09c4102801b0b2a15cc4dd89c10aa224fa00bc26f0b36192c13284a5025602ec00d802b0c6a03a4052806104120c641988016825704b4137859b0c9604c409584a5148504ae1c2849f094a09bc132820906320cc40954131825a1294137859b0c96167c1388a5714d229ac0e283430aea0c640988967081e106c75389690b52139c52e835b12e904c624f812d094a295c1a18a6b038a29a42ba831902620f6c55489e706ea257a098ca5714c216342d083fb144e0f744b3412d893e1294137859b0c960994022809f066204b4530811d140504b6030812d14ce28240908a2c825b0c64095c017140e047453240e9838a0d0c18c80e880bf012c157805e824f12ec12584c0824b0c0415983030131003600688548247237446c864f11b5044e41d8959029e21e2088c37101a5043645b8653116903a62ba897a81b71a2c68040d3809a0f42067c9a306922652062cdcd0bbe14fa000c0011f2102fe0008a168177000450a40b9800207c2058c001170d029e0008b82814b0004508408d80022832044c0011711021e0008b6a810b00045b4407f80022dc2038c00115a9019e0008b7c80bf0004544405d80022d8a02ac0011709014e0008b7e809700045c0404180022e2a01dc001150d00e60008b7a806f00044f040318002284a015c0011435006e0008a188033005400480be801b214c3278850800b152423184910985000e5bc80018006000458f8f1d0095000e00c80030002011458c40038256000c77286b10dd234040024003801a000c000801b1656028453e401b80320114006800500ba00047d6801b14f22a0c53883350a323cac74a8e5e803700647d68001008a02bc231800500ba022409f80a1062a2c9c5988431066a0d3435c867d1c09003600c80450032001402e800100963eb40068a791506006c538400d80ba0004591804b003203ac774812b08c600140f78e4d0d6e1cbc7dc84d51dae00347094019805600640188001162a000458d8687000900ae795804a8033000400c80031639006600c8037000202847958e95008200ac70b80e30d621acc374869f0dea019c00280011a0215a40d68b3b1b662c2a01bc00101420174541802b1e5600e45a6401b8862172a00cc00115bd) (q (ReplayFast.packedGroup 6 0x129401684d91f0a0a14022402d804600ac10a803906ea0d64266804f00ee00b40f081430e7e1cd408a81cb04d605540c481cc80ef008c2b58f2b03d604740f3404f899a00e40fb813d0e7e1cd408a81cb04d605140c481c8805b0ebc326802300b600e426a84cd00ee041408a8741005a057c0e1841703d100b601c83750966340402785190e3a1bb40d981a70e5e1a542aa85530a220bdc05c85a7005901de26684d500720dd40178063066a07ac13e8531009e146438e86e703960b44040818b045206fc0c482a9014101d611381db00720d040f58075096615dc067406b9e56008a034c10d1cf9017601c8375004604340af814500560e7c7d78155044e05bc02e404581ca046c114403d830e09540d5403b86ea00e2011c03d027e008c01d811d030100ee01c8371023a079c259803900ee1a4a011c03d0076008c02281d28047008c022c11d027d008e09f803d00c6060402281a50045011601c837101ae034c0e584b109fe00e40178e3b03b9008e0118053064a077c115811b04520ca41938f44807b00f409b803b02ee3eb408281ee807b00ec01c802f06e20134022869d0de601a403580df01c204fc01e8fad093e00f41f781a5007a00e41b8809f0962022c75281cb02ce04146f581c0813f00e417886ef02361ab4061845b04523ab412a8625048d022e01c837101160ea4787408b8b62013401c8371088e0ffc23a403d82720a1c24f803901161bbc3568ead023608a4385803d03d1022e1ce8439093e00e41b8872c808b00e41b8839d0076011409c81051e120712022c6e90d4e00e41b8802f1f5a04fc0828ead05e2046c0e584b104523cc40dc81c30e6a070201dc17502320454026803906e2076c39d8e3d0d3a04f4374810304fa098c0df4039800a066201bc02303b604240df4031921636ba016c6c70b99009601b84ea800b0014059813e800b029c1cd810d002e009401680050066085401581270a3e00c2002c005007602cc1578045004a04340168faf00720c640538ed3036205b4045402d8736043401684a5079900b60538025005a3b4c022800500760abc0d8816d016600e418c808b83ea15f42dc8423116100e601c80e301e900b615780a71a2a00940228017000a00ec0d8816d01660854103802b095236d42708d0b01a238cc1348fc9019a0804169828905e62bbc04f85d0804b001401d82af036202cc05384b1021a009405e802d16262c447648b0d048e1c82016c0bd02b600940228005007606c405980a70962022c5a78ae7005a2d2a045c2af014e02f468a80250166001401d81b102da016c10a802b09b236d4719808b0266191c0518247114a228c450864f1649022e022810d011502f60228017014e043412880bd01ed00b60e8802c82b70d640ad80b3055e001401d80450e8a06c467786a10d9e0ac20adc025014e056c14742b1855e091c0028025007606c40598fb116490abe02280b315be36cc3b9412b823a04aa0e6c17700560732095c11503a502ce12880450dc501566b08d05025500b6071802d025500f602a803c8007000c27c400181660002156c00306a104b60968000817702ec0004125824a000206ec0dd000101ce0398000808f011c00040bf800602fa018c0310001004e0018012811f015404742ab97c2000213ec05504f90a5e00186e4851f000c1e7428980aa351211ac00304690a1e02a872885070cac000427780060db20b7c00302dd04ce099800084e7372c000427186a60002135c05511ad098e1d2800084bf01541444237800608da05bc003016d045e08b800080470154011425980aa0d5a03cc05500f1092602a824884a3377c000424b80aa09da005c0030015091e02a844e848b01542e342438e060002120c05519d508fe0018344847b0154164418b80aa062a03ac05500e901de02a80768467015412f4231800608c20b5c16b000108ae02a8aa484530154626422780aa3162111c4690001087e6878000842f000c11442159d1a0002104ce5d0001081e7538000840b38ac000412f825e000202bc057000108066978000827704ec00041ff8006085a0fececd000107ee001820683f31ccc00041f780aa327a0f9ccd50001026604c80008127024c000405980b200020f8c3c7000107be02a8c0083d7015459741e980aa2efa0f3c0551931078602a8c9c83bf015452541dd80aa326a0edc0551655074e02a8bba839b01545de41c980aa2f020e3c05503fd071602a8b928387015460241c180aa2fa20dfc05515e506ee0fd8000836f07e400041af80aa0cba0d6c055066105e60018178835701540f5419980aa313a0c0c055192905de02a8bb882eb0154628417380aa071a0b6c0550385057e02a8c3682ab015461a414f80aa30ca0a2c0551871009e0018026826b04d400040918122000204ac0950001025e04b800082870154596413f80aa2c5209ec055166104e602a8ae0826f0154594413187820002086c3bb0001016e02d8000805b00b436586cd0d8205b207acbe717b205fc57740eb80aa0732072c05505da2caa030c2fb05fe018428340d580aa07da065ccc9023a2d7a042c0010a420212052c0550076029455240b1850e3bf415240a780020d3c1cd83bb079a106c58380551b4a359c0e140a380aa07a2050c0550195027e02a8c92813b32e41b88cae80c3148403040858b3a) (ReplayFast.packedGroup 6 0x25cc05186d3029615742778974830f0e0473a813f021a19340c3866d123a26dc05186d3029615742da4187870239d409f89270146273c36984ef029615744e941398272231a0a5c271003e026209ec061018205d421080350372070432a89a5058e2152030c0250c9a068c086806082670d7420a820681df32dc1b88cac818315f406f4025806a0014012839f079604fc06081bf029603bc09e8187008206cc01c8023040e085420c85eb026506ce12881938af615d4663811d16b9061e1cf813f01de00d4002810d0c9a08bc14e8289030e080404c86d30046005400484b10af615d406381c7036504f60a58025006a193432e8669027a08bc14e823d0512251c47182010422008a09ec2510cd219d41cf8035008204f420c8207004615ec2ba8493198d052e01283cb0296231c0e288db047a137a0a5c251004a0e7c1e5813f037e06ac1c080350c9a052c4df898b00ca212c1518419083e081c4d78023051608f40d1828905aa0df423580fd08a2096a0a5c025006a052c33681c10832081c0e1414b8c9a064c4bc829d0512052c447419384a200d4002864d0ca6073402080651082106420f820712ce112c0c941cd853a08f4144814b112106fe05581be8393094401a8005004615ec2ba8cb3197e331c1b88493120903be01a800507b6104410380230af615d46598cbf08f22d72060c025073e04fc1e58035014606fc060841f0822143c1038023035203ba0dfc89d113e19a445140c1806a00b412880a3027e00d40d480ef124e244c48e844b18510096086864d004a088c20d8421037e08bc17e82f901820262077c57b0aea312a060c251002a030407741bf806a04343268499084210540b781be838f2f940908b5c838b237446d8653118d05ce0b980348327064c1b88c7283870c64011406d8a0601b2012c0350c9a068c0868013004a19340868013034600d424c8421082a06fe1038023037206fc0e08655059626920e0c8531346019446d41bf8cd6086c32f88e2837300d40d381b90b7a194409e41b992c619444b241b384a22d54657809d1aa5069e4af884100ca22c2009c0b7002619120d1c29d035906667cc81828327094463441918a3608dc14684a909fd034e0698c24831737f411a41898a5a13ea0c3c2df035d030600a80090181060612885850b1e189a04dc251013505fe79985b282f309b413c81ac82eb05d4036866d0cc2276a0bbc8dd118e19840c9417580da25ec329897882e715f401140ad836202b20b8c16d169d044e066857902262b9a0b6c4d5042900460eb8010825314640944167800a2c620afc66310990576125822f07ee0262081c19700c500960278024810b0e7c28d808502050326064816a80c3018417e827282b7099413781ac827f04fc0ad8c43027e056c0828bf91f5a0afa0adc1d701bd04fe09f8b2082ab22e44ac814f8532018a09fc00504b204fc01a814f163615e4089414f800a09640668034828b033458d4113842a135405c40ff855a0492055c04f0069010605580350082013c45f4041879602ac02080df805a00d2020c041012a0c1c10d8959029621e2055c0ab0796025401a80df032e0a7c03140df81be044c4098151108d037e06f811302b2053443f40ab879602ac4c5815712bd03660bd811a81570f2c1ce839f006a00140558959125e03644b0866f01fe05143488963041a23e40a7852712b605ec051414f996a33245af844b1d4903fe0558005006a0e7c06c896109e2257424e84fd12b503664978143042a2574011820d11f213a40c8895a81570e7c01a814f0156085449a80230432239c051821911ce05ec274893281570f2c0a789310cea00d40a189390156046c113821911ce05ec06c40ab829e00d40a1893907961a44347802d0432239c05580ff01b313f449940ab806a050c0cd83cb073a001402d82070402036423e830b0282046c031817102f20a7c20b80ab0b59053e01a8213005905160388691044d010634481450082257a0a2c211042622b20a1c19b0542018a09ec84300ca22d209cc8b10cda236a09bc5ff109504ce099866b130626e2099c83f00ca22ba098c4171eae057470f412b904e208410d8818824f09a413381c680c7018c0b9411b80c605b206ec1f101b904260fe8284820f14f43a3401b803600b2030c27500c103ee1eb80fa820707c47e540f583e209da072c03309e503866ce802c81b7036c01640d79bce00b2069c8d5007103466e3802c819f36bc01640cd991200b205ec04f1c7502e6027871c8167013c67740a78cf216ba052c1f10a0d02860f88920813f05fc0164081821a3eba03bc1311db101d602c81a280d707c42b24013876e004a02ec1351d09014e0198a5e809f06c4016404585fe0a640d6400f801e3a2a01bcf4508263d5a016c02d073e149401c8375004600cc02d8063021a0d04192802b040e085420280451f5e13340b7822700d600dc0458053082e02940b6805d118a12dc45d8ddb099e03544618655115900b6011802d042a135401c83750046016c022804f099a01dc7958075006e022c08e84170e82053a022c023040e1014019805b064a136426e8045010200dc099808b19e2387c32c408b82560282040c033064a0e7424f86ba808b008c103840500660c941148045020e046c1ce849f04760fa40df402d80460c941038215080a)))) (q (q (ReplayFast.packedGroup 6 0x175400b803503e2000c326858b015a189c14b806719fe17d40208093036e0a3417380df02c6050c130823100c901761288071000a001c001864d0bde189c1cf805d009101e610d825280e7227c4498213113101760b5803508f602ac011811b00b901c6128800d000e00d4001864d0b0e17042e185b70c420b9c03980a50db60aac1048135002a022c0f98499036e022403c8070814b05fc481892b0ce224a2039c25103e203dc0528124801b0944003800305c2003407b807300961704061829b00fa029600a8009018d01ce3268007006a146c05281ad053200b402ec04f07c9012e128864d02f2005c0f880030b16189c14b8cff0bde009405281a2801b19340bc800305ae005c002800700ba0124056800d0b6e01842c1400d84a2000c00380050c9a0b5c02e804902d207c4012800d052d012627f84cf0e9500961e5818e801b0944326800500063db416b805d02d203c406a817905c2005c01a82b50b820034097828105320a6c012804f114900960128049104623d4058891080930d5436886e1054a013c44b4025809e2252006c00305ae01740b480f105c2001c15a864d0096005410f807d04820a040068025103a051c4314025804a208c0a38866804b0d5436886e1054a21940a3881e801b21bc0a38828800f00d4016804f000a15f406b8319044a1b2c3538007023a0092003c00d00e6013c2be80490006035c18c80c1044a1b2c3538007000a03641ba8b4281b3094475682b681af15f4027800d00e6012406b80d9000f001c58f40d9839e001c61540d7964609440e7811d1889030645682e3113502de0bb800280cb028c09f812b00ca2264452865f113d01f6086807c816b00a4094404984a2039c326800500063db4006802b004605cc0d888d10092124c074407d8c9a01f2056c251000619342fe40878632072447e407d8512113404c407384a2000c32687430bde01cc2c48627073e147410b806880e7175c001864d0e86080c13785ef00e6028c310839f0a7208fc2d140738c9a000c10187430276016c01185ef1eea0a440068173036222ac44f820b116101c609f80ac804b09447568c68801b046c01a4003801a000c14c864d035a007c01a4003810e00d40028025000601c404b8fbd0045000e001803500e601f40064003804a021c01a807100460c6400280b50006063401a83711635009601a807100460c6415e8024816b021c01a807100460c64002809716ba15d44af4087823a009203ece7501b210da012c02500e301cc01a810d001a193402d805505e6004c13880b700fa01c2009c16f0276004a02ac1430429009601a8023063200947dd4003806a000c006864d00aa39a405a854080ab257c4b1866312c100960608251000a00d4011800d034a007402a8025063210dc04e857504a210dc001800d0c9a150447e82331cd205f404382f28183001401a8023001a069400e8055004a000c05ac1e5023501560eb8054803b094400e4073806a0014006864d079601041cf80711cd2050c10a802300da15ec18c897309da25d2036c097023a009612880ee803b1dbc59e400384a22bd400e83cb04a20074012800305e6106c2108e1d01690096012864d006a005c086800d00da0bcc2ea82a10206018c13a824280db04340364025893200760398025001a193401a801d00e101b605b801f84ea099c031401d8542179c031858704ea191a006c035001a0074027801f00da237c33888da80db199c33588d8803f007445988b50cc622c2006c06d003e003424c843480db007c01a801d0c9a0bfc1208101079601b406080d701ea019427b40f5803a232c33188c881af057c427406d803a01b406b866f0cd2237c032885681af007403681c10cca23640328850818304dc4c540ab80b603d4100407d88e6081a00fc00d003e01f43268f63006a0074117820102e606c4091407d806a193403e401f806a00b4326801f02d60fb400e8035036215f4091401f84a2007c58e8251003e003409f830f006a00b400280ab195a3ab435586cf01ae32dc10081ed0afa0882055c30f0021007e00f811d163d017e09f80d6803f007c01a802d023a017c590801d0af6030417f80ab02450306326824b01aa05e41208f6f0232006456f405f801a00d432681af027e04340ad81790132087c0f6844d048203046b886cb0e1e114c08c83db00be2b7a060c13f003a03040518b11035222844518663113d030608c8aed0262078a00fc00d006a193400f807d804608bc100401f84a2064c00f403b823a331a00fc035003a19347b1804f0245003601a801d003e000c006812300fa15f401d409796820dc45a5400d803e000c00e800d00ca01f2006c0030c9a0a2414d8095001a025c108802c812f20bc418864f1065000e04b864d08ee0f2c001401f809e007a036c5090cd219944d0401f803a0624128864d05fa007c144829b0496001403681350db6191c713845f085101b60a0847d084d018614e8288804b01b40ba401d8c9a04f40128061079616e4086801d0932099c05b406180c2030409c8034804b0094030813d018200d408581870273013c09c4187806a0f2c05d8559042a069a085c02500c204f40608035021a19341c083930bf2061c10b810b016e09cc0d3c42100460c640d34187804a0e0473a813f00c204f4060810d0c9a04e4698818711fa) (q (ReplayFast.packedGroup 6 0x4e04a885e800f1294187868d001e00d401180070616007c07981510013002410d82131151002649f820f118d001e1288007021a005c18784a51dc6090c01a86910bc21a34005800900c6046c02c81950086105c01385db015218e42d1822307063d840be817b19b20ba457a4009800e129418786910bc21a34771800b002e00242018639022e168c0b080748013020418784a5000e1a442f0868d000a088c1c1806b0c96165c264819e800f043400b830f094a3b8c121800f006a008c3488143033a002400a827b1a5a13940d88047002600640034009801e00d4011830f094a1a440a1819d0bc21a34771800b002e100c31d863908f6168c76984ab01760e7c00480198016028c021803c802b0c3c2528ee3002e0434121800f006a008c348814301220674005806f082e06c400980070102028a009c20b043222aa007c4a50016005c002830f00b6160410a820700560d742058405006a0e0c00785e10bca050c69a801300ee00543468ddd003208041858141027e023c20b8ef10356001c12240198612068200ac30f002e002c2528581042a00ac1038405001e0d741c185e5002601dc00285e11a6a00d40a1841908163b8c00a827500320254044401984a208542708d8100160c3c09f802d000e0b941bf80a2802b016c0058017021a0c3c13f81a109b601bc3078417035603ac003802c802707e415c400f84a21a3c348810f0bde08041858e7901ca04247c3862e801709440058005030900361038405094a005c084400b806a002c0168313001e00340718ade801b004c1ba802d005e033c34e86e9002a0464018834715c62b74258800c802b094458e401384a2004c06d805116a5004e01680e302262bb2007c2510dc5003630d888a801700040058aef00160944000811916ad002e005812100022ed2005c00104a231fa001c001000a31c2000c0030002193412f400384a2000c000864d021a18b41cf81fb0c5616dc6928035005a15f40d784f512bd0006128800b0002003c001864d001a189c2e080131e8a34da009c0130232003c56f401384a22c74007c25100061934005800d0c4e1704000811d020a04545d68f4517e90036128801301be0c64005800f001a043400181fb008217bc00a8035000a0b940e58019003a081c2088419106a030c5d6401d84a2000c301806d013a02d400e401984a2002c007810d000607ec1e5800d0bde00542f885f3002e0b74326818100ce028404a81bb011203f470f80f68027037c006810d000607ec1e583ea801f094400580010006193400985c30c4e17bc2f885f3001e16ac00680bb002b0f2c16240138002003c2f680030c9a005400c80130e850066005813f006a00040078183001a00641c183cb004a01540a18023051a021a00cc251001604fc086800d00061934010401584a2002c09f810d0002003c006864d0006005400c802183f602340524019800619342d58024802b0944005813f006a0434000800f0bda003432680030bde029c09d8645002a0f2c06f831911fe3ad447d40158bda060c00a8063053e006466d847103fe026200cc2e7011204d466c4015830617b40cb828301fe0b9a009c2711cfd003e0058003015a00141ec400d84a2002c056864d000606042c5800105c20b8c16b810d002e003400780130b7e02fc1c083cb027e03f4263818f009639a46c4815c802717b40c182d90131003e128800305c60b8400580010c9a17bc0228198801b094400b810d00060b8c170800b015a19340c0858b00020a240308299027e060c2df80bf0c4e17bc012400b8006002c170800103ca003412785ed00f90036005864d01aa056c0bc800100060b840f286210c2614ec29b8e73001a043401a823f020e05740a78d88801b05ac06480dc8017003400081e50006193408680170016004c00785d51cd234c469581070472362409380830131003e0078035005a0014128857d002a16a4768837506e608540de8b3a802b15f402784668027002c1c98f230001002e00081e5001a0e7c08680030c42193400580bb0a5614740098ccf04b9004e00081e50006060c19481d905b6026a007c39f006a005c08680030c9a175c3a182030026007c6c582390015003600081e500061884309864d02d6146c27f8017073e3a8c11c80dc801304fc003c07300f2174a000c251002e001400381f10006193400082e505ba00340b5851b0c2618841cf8ea300120f4c06285a3002a003c0a58019083a01a2007c251000e000c00082dd001a00140b5800907a60e7c28d80c50c423a8c00b86130b46005429e864d1dee157402b84af040a0084007401584a2146c01a82cf051a025401684d91e0e046c02780850afa126405b400984a2001c006816b1d460004001853d0c42146c16e82e5002e001401a8009002a0b3c05081bb007e061408d802d009e15f41ba88be807f005c70f80c2802b09440b581f1000619340a58ef70aba08b401f80f71f2a12ba004c251002a002404880f906bd00360518001801a04fc128800d000a001c0f880030c9a05ac27f851b0c423a8c258823301a604740248001029601ac00a8091095203ec69b4001800600d41cf864d012a3bdc0558001009e0442024c007000a0e7c0018621002e0644024400d800e1934006807100ba029403284ff0a360e7c0998d33051901961288007014a) (ReplayFast.packedGroup 5 0x81c2028215073e0d7403f841504ae00f401d84a9002e1512004c01b040e004c1ba800b073e143400484b109fa0d7420a8b0703aa00dc00f81e51af1006e00580130052004604f801b023a00ca003c0070021005e0868017017d00060008248807f0004113403d802e37ea01dc0171bf900de0038960800b09440028b3c806700041288cca8063001c1124029800231e2013c251168d00960008052804309440008c46803b001459f4019800a2d0a00ac0051669003e00280011689002e005805f04a2003c153800a801f001c005802d002a003c2b9813f01c1005612880010016005408e8cc8802b002c128800d1475003e128803b0017003c00281eb1682002c1288001000e005410a8b5f094a2d4c5ac848f009e22e40cd8154802b00141ba8b40801f00140f58b410056002e5a58097009e044409f8001000a001c5a0802f16be013402780b3017a1a8434d8b5d0d9e1bc4112821d09d20a541b081ed07e50026070800784a20004005830f000e097c004800f002a016c01982070056101401b80cb04a2005c086839f003218840c5401984aa03fc51740158002001c592811d04a2000401a80290012001c0028cb1199232ec00d80bd1995003e003800f00270004592400f823a00041288227006a001465884d1188d00260008007044e00d4002857900122d140668171017100261288001000e089c01a80051ac21aa43758d01023a32c2003c4a5001600d4057800f0046001c07685e5002a084c0098009052600640ac8941004e24b200cc82f004e20aa009c035001e008c25280070bca055c00c800b01da00d40578013109a0a4c01388368033002c01a80af02b205340098293012a22240138874802b002c00380ed094a006400e8159029a005200ec84b02a2025440b4019894a0c3c00385e50d22002c0768035001e008c0578009004a0a4c0ac8839004e2142003c00b006a003c011830f094a3b8c00b810d000e006400e80210d1e050c00f80630236016413d8195082e01bc2318031007a054c0ab884a807b10640da8381044500c60b2831106260c5c05782190426055c000894311d224f448c854d00f624b2010c00b003200740038035001e008c25280af0cf20082012c9bd127e009c105895312322472010c021123200940ab893f04162472012c2190426055c4744021804a084c010802702ae2502012c025004e055c4a94027800209340b2811a804b055c4de402182ae24b200ec1030069002601a800f004612940044019806a003c01184a5003200260ab8008803300d400780190045001e01a800f0046001c0818019894a055c009c1490026086c00ac095110d))) (q (ReplayFast.packedGroup 2 0x40038001000a000c10a84d50172003c006811f002900162bc8000800700040168007005a0004002802f0006009c027857909660dd40b68514800b00e400080070009000e1ac80230002001c002804d01a200060058081000600fc1ba80131c02000408e80208003006c00580130022009400481cb0002) (q (ReplayFast.packedGroup 1 0xc0a28000800700b400180010a4a04fa001c0050012002c0018001042a00ac26a804f017200c436486fd0dfe006400e848f0259002e00380008013) (ReplayFast.packedGroup 0 0x6a000c00081668007000c00580228003000c0118001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21192 : (runProg 6 (evenMask 217) (s21192,get4 s21192 0) p21192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h38 h52 h70 h72 h80 h85 h100 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4704,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1197 u85 85),(R Z6080 u70 70),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2194 u44 44),Z7334,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3155⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z5273 u100 100) u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1394,(R Z6728 u70 70),Z1394,Z1394⟩,⟨Z2430,(R (R Z7625 u21 21) u85 85),Z2430,Z2430⟩,Z3297⟩,⟨⟨Z670,Z5462,Z670,Z670⟩,⟨(R u91 Z1590 91),(R Z6931 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2660 52),Z3670⟩,⟨⟨Z930,Z5752,Z930,Z930⟩,⟨(R u101 Z1891 101),Z7128,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2924 57),Z4312⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4955,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1225 u8 8),Z6196,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2268 108),Z7395,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3202⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z5324,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u91 Z1429 91),Z6778,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2473 108),Z7691,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3357⟩,⟨⟨(R u14 Z689 14),Z5492,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1643,(R (R (R Z6968 u21 21) u70 70) u85 85),Z1643,Z1643⟩,(R u101 Z2738 101),Z3811⟩,⟨⟨(R u91 Z980 91),(R (R Z5783 u100 100) u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1936 101),(R (R Z7202 u21 21) u85 85),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2944 121),Z4460⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5008 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6410 u21 21) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),Z7552,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3257⟩,⟨⟨(R Z507 u78 78),(R Z5379 u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u14 Z1506 14),Z6845,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2584,Z7795,Z2584,Z2584⟩,Z3489⟩,⟨⟨(R Z773 u80 80),Z5569,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,(R Z6998 u70 70),Z1712,Z1712⟩,(R Z2801 u120 120),Z3868⟩,⟨⟨(R Z1037 u116 116),(R Z5849 u120 120),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1997 101),Z7236,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2978 121),Z4544⟩⟩,⟨⟨⟨Z139,(R Z5204 u120 120),Z139,Z139⟩,⟨Z1357,Z6654,Z1357,Z1357⟩,⟨(R Z2381 u78 78),(R (R Z7583 u21 21) u85 85),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3274⟩,⟨⟨(R u16 Z570 16),Z5416,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1539,(R Z6905 u70 70),Z1539,Z1539⟩,(R Z2642 u116 116),Z3589⟩,⟨⟨(R u65 Z872 65),(R Z5714 u100 100),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1789,(R Z7036 u70 70),Z1789,Z1789⟩,(R Z2853 u120 120),Z4120⟩,⟨⟨Z1134,Z5958,Z1134,Z1134⟩,⟨(R Z2143 u44 44),Z7284,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u108 Z3090 108),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4720 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,(R Z6098 u70 70),Z1201,Z1201⟩,⟨(R u108 Z2203 108),Z7343,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3181⟩,⟨⟨Z300,Z5295,Z300,Z300⟩,⟨(R u27 Z1398 27),Z6738,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2434,Z7640,Z2434,Z2434⟩,Z3309⟩,⟨⟨(R u16 (R u14 Z675 14) 16),(R (R Z5469 u100 100) u120 120),(R u16 (R u14 Z675 14) 16),(R u16 (R u14 Z675 14) 16)⟩,⟨(R u91 Z1597 91),(R Z6949 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2664 52),Z3718⟩,⟨⟨Z934,(R Z5767 u100 100),Z934,Z934⟩,⟨(R u101 Z1895 101),Z7143,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4965,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1229,Z6222,Z1229,Z1229⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z7495 u21 21) u85 85),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3206⟩,⟨⟨(R u65 Z441 65),Z5333,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,(R (R Z6807 u21 21) u85 85),Z1483,Z1483⟩,⟨(R u121 Z2516 121),Z7735,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩,⟨⟨(R u16 Z728 16),(R Z5505 u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1653 u80 80),(R Z6973 u70 70),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2766,Z3818⟩,⟨⟨Z1001,(R Z5787 u100 100),Z1001,Z1001⟩,⟨(R u37 Z1969 37),(R (R Z7217 u21 21) u85 85),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57),Z4480⟩⟩,⟨⟨⟨Z88,(R Z5020 u100 100),Z88,Z88⟩,⟨Z1329,Z6456,Z1329,Z1329⟩,⟨(R u14 Z2339 14),Z7558,(R u14 Z2339 14),(R u14 Z2339 14)⟩,Z3262⟩,⟨⟨(R Z511 u78 78),Z5400,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1513,Z6854,Z1513,Z1513⟩,⟨(R Z2588 u116 116),Z7841,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3545⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z5587,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1736,(R Z7004 u70 70),Z1736,Z1736⟩,Z2806,Z3881⟩,⟨⟨(R Z1041 u116 116),(R Z5853 u120 120),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z7245,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,(R u121 Z2982 121),(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5214,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1380 91),Z6682,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,(R (R Z7591 u21 21) u85 85),Z2392,Z2392⟩,Z3278⟩,⟨⟨Z605,Z5424,Z605,Z605⟩,⟨Z1548,(R Z6911 u70 70),Z1548,Z1548⟩,(R u52 Z2648 52),Z3633⟩,⟨⟨Z898,(R Z5728 u120 120),Z898,Z898⟩,⟨(R Z1814 u100 100),Z7056,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2857 u120 120),Z4226⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z6026,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z2150,Z7308,Z2150,Z2150⟩,(R u57 Z3110 57),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4926,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1208,Z6130,Z1208,Z1208⟩,⟨(R u108 Z2252 108),Z7364,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3192⟩,⟨⟨(R u72 Z331 72),(R Z5309 u120 120),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u91 Z1421 91),Z6752,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u16 Z2445 16),Z7650,(R u16 Z2445 16),(R u16 Z2445 16)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u14 Z679 14),Z5475,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u16 Z1614 16),(R Z6956 u70 70),(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R u52 Z2668 52),Z3750⟩,⟨⟨(R u27 Z945 27),(R Z5773 u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1899 101),(R (R Z7175 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2936 121),Z4360⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4977,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1238,Z6254,Z1238,Z1238⟩,⟨(R u37 Z2291 37),Z7502,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3210⟩,⟨⟨(R u14 Z471 14),(R Z5369 u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R Z1498 u85 85),(R (R Z6815 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2541,Z7758,Z2541,Z2541⟩,Z3384⟩,⟨⟨Z763,(R Z5544 u100 100),Z763,Z763⟩,⟨(R Z1657 u80 80),(R Z6980 u70 70),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2776 u38 38),Z3825⟩,⟨⟨(R u52 Z1008 52),Z5800,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1973 37),(R (R Z7224 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2954 57),(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5051 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1345,Z6534,Z1345,Z1345⟩,⟨(R u14 Z2348 14),(R (R Z7569 u21 21) u85 85),(R u14 Z2348 14),(R u14 Z2348 14)⟩,Z3266⟩,⟨⟨(R u91 Z544 91),(R Z5404 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u14 Z1520 14),Z6875,(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2592,Z3563⟩,⟨⟨(R u16 Z787 16),(R Z5616 u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1760 u100 100),(R Z7022 u70 70),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2824,Z4078⟩,⟨⟨Z1108,(R Z5863 u120 120),Z1108,Z1108⟩,⟨(R u121 Z2093 121),Z7255,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5224,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1384 91),(R Z6715 u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2411,(R (R Z7596 u21 21) u85 85),Z2411,Z2411⟩,Z3282⟩,⟨⟨Z618,Z5441,Z618,Z618⟩,⟨(R u27 Z1565 27),(R (R (R Z6919 u21 21) u70 70) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2652 52),Z3642⟩,⟨⟨Z910,Z5737,Z910,Z910⟩,⟨Z1822,Z7085,Z1822,Z1822⟩,(R u52 Z2864 52),Z4256⟩,⟨⟨(R Z1169 u21 21),(R Z6036 u70 70),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2157 108),(R (R Z7321 u21 21) u85 85),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3136 121),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4937,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1216,Z6162,Z1216,Z1216⟩,⟨(R u108 Z2259 108),Z7387,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3198⟩,⟨⟨Z352,Z5316,Z352,Z352⟩,⟨(R u91 Z1425 91),(R (R Z6766 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7675,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3341⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z5487,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u16 Z1626 16),(R (R (R Z6961 u21 21) u70 70) u85 85),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u37 Z2703 37),Z3757⟩,⟨⟨(R u91 Z970 91),(R Z5778 u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1904 101),Z7182,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2940 121),Z4412⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4987 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6282,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),Z7510,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3240⟩,⟨⟨Z488,(R Z5375 u100 100),Z488,Z488⟩,⟨Z1502,Z6823,Z1502,Z1502⟩,⟨Z2560,Z7785,Z2560,Z2560⟩,Z3390⟩,⟨⟨Z768,(R Z5548 u100 100),Z768,Z768⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6989 u70 70),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2788,Z3859⟩,⟨⟨Z1026,Z5841,Z1026,Z1026⟩,⟨(R u104 (R u101 Z1987 101) 104),Z7229,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2974 121),Z4528⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5194,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1352,Z6558,Z1352,Z1352⟩,⟨(R Z2377 u78 78),(R (R Z7577 u21 21) u85 85),(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3270⟩,⟨⟨(R u91 Z557 91),(R Z5412 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1531,(R Z6900 u70 70),Z1531,Z1531⟩,Z2632,Z3570⟩,⟨⟨(R u16 Z796 16),(R Z5710 u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1765,(R Z7028 u70 70),Z1765,Z1765⟩,Z2843,(R Z4106 u120 120)⟩,⟨⟨Z1112,(R Z5870 u120 120),Z1112,Z1112⟩,⟨Z2112,Z7264,Z2112,Z2112⟩,(R u121 (R u91 Z3040 91) 121),Z4596⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5258 u100 100),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1389 91),(R Z6721 u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2420,(R (R Z7604 u21 21) u85 85),Z2420,Z2420⟩,Z3291⟩,⟨⟨(R Z665 u78 78),(R Z5454 u100 100),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1580 91),(R Z6923 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2656 52),Z3651⟩,⟨⟨Z921,(R Z5748 u120 120),Z921,Z921⟩,⟨(R u37 Z1885 37),(R (R Z7101 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2872 52),Z4296⟩,⟨⟨Z1193,(R Z6058 u70 70),Z1193,Z1193⟩,⟨Z2162,(R (R Z7329 u21 21) u85 85),Z2162,Z2162⟩,(R u121 Z3143 121),Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1198 u85 85),(R Z6082 u70 70),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2197 108),Z7337,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3158⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5274 u100 100),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1395 27),(R Z6729 u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2431,(R (R Z7630 u21 21) u85 85),Z2431,Z2431⟩,Z3300⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z5463,(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨(R u91 Z1591 91),(R (R (R Z6946 u21 21) u70 70) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2661 52),Z3708⟩,⟨⟨Z931,(R Z5754 u100 100),Z931,Z931⟩,⟨(R u101 Z1892 101),Z7134,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2929 57),Z4320⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4957,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1226 u8 8),Z6210,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z7489 u21 21) u85 85),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3203⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u80 80),Z5325,(R (R u72 (R Z400 u70 70) 72) u80 80),(R (R u72 (R Z400 u70 70) 72) u80 80)⟩,⟨(R u91 Z1430 91),(R (R Z6793 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u104 Z2475 104),Z7699,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3359⟩,⟨⟨(R u14 Z691 14),Z5493,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1645,(R (R (R Z6969 u21 21) u70 70) u85 85),Z1645,Z1645⟩,(R u101 Z2740 101),Z3813⟩,⟨⟨Z985,(R (R Z5784 u100 100) u120 120),Z985,Z985⟩,⟨(R u101 Z1937 101),Z7209,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2945 121),Z4464⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6446 u21 21) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z7554,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3258⟩,⟨⟨(R Z508 u78 78),(R Z5380 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1507,Z6847,Z1507,Z1507⟩,⟨Z2585,Z7834,Z2585,Z2585⟩,Z3491⟩,⟨⟨(R Z774 u80 80),Z5571,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1726,(R Z6999 u70 70),Z1726,Z1726⟩,(R Z2802 u120 120),Z3875⟩,⟨⟨(R Z1038 u116 116),Z5850,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1998 101),Z7238,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2979 121),Z4548⟩⟩,⟨⟨⟨Z141,Z5209,Z141,Z141⟩,⟨(R u27 Z1377 27),Z6662,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,(R (R Z7585 u21 21) u85 85),Z2382,Z2382⟩,Z3275⟩,⟨⟨(R u16 Z576 16),Z5417,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1541,(R Z6906 u70 70),Z1541,Z1541⟩,(R Z2644 u116 116),Z3613⟩,⟨⟨(R Z878 u85 85),(R Z5715 u100 100),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1791,(R (R Z7040 u21 21) u85 85),Z1791,Z1791⟩,(R Z2854 u120 120),Z4204⟩,⟨⟨Z1136,(R (R Z5978 u21 21) u85 85),Z1136,Z1136⟩,⟨(R u108 Z2144 108),Z7286,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u108 Z3094 108),(R Z4636 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1203,(R Z6100 u70 70),Z1203,Z1203⟩,⟨(R u108 Z2205 108),Z7347,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3183⟩,⟨⟨(R Z322 u8 8),Z5297,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1399 27),Z6745,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,Z7643,Z2435,Z2435⟩,(R Z3311 u120 120)⟩,⟨⟨(R u14 Z676 14),(R Z5470 u100 100),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u91 Z1598 91),(R Z6950 u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2665 52),Z3722⟩,⟨⟨Z935,(R (R Z5770 u100 100) u120 120),Z935,Z935⟩,⟨(R u101 Z1896 101),Z7144,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121),Z4348⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4966,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u72 Z1230 72),Z6224,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2276,(R (R Z7496 u21 21) u85 85),Z2276,Z2276⟩,Z3207⟩,⟨⟨(R u65 Z450 65),(R Z5336 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1494 u85 85),(R (R Z6808 u21 21) u85 85),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2525 121),Z7740,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3378⟩,⟨⟨(R u16 Z733 16),Z5507,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1654,(R Z6976 u70 70),Z1654,Z1654⟩,Z2768,Z3820⟩,⟨⟨(R u52 Z1002 52),(R Z5788 u100 100),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1970 37),(R (R Z7218 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2951 57),(R Z4500 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5038 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1330,Z6472,Z1330,Z1330⟩,⟨Z2341,Z7564,Z2341,Z2341⟩,Z3263⟩,⟨⟨(R u27 Z518 27),Z5401,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1515,Z6855,Z1515,Z1515⟩,⟨(R Z2589 u116 116),Z7842,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3546⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z5596,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R Z1737 u38 38),(R Z7006 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2808,Z3883⟩,⟨⟨Z1095,Z5854,Z1095,Z1095⟩,⟨(R u104 (R u72 Z2052 72) 104),Z7246,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,Z2998,(R Z4572 u100 100)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5215,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1381 91),Z6686,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R (R Z7592 u21 21) u85 85),Z2401,Z2401⟩,Z3279⟩,⟨⟨(R u108 Z606 108),(R Z5427 u120 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1550 u78 78),(R Z6912 u70 70),(R Z1550 u78 78),(R Z1550 u78 78)⟩,(R u52 Z2649 52),Z3635⟩,⟨⟨Z905,(R Z5734 u120 120),Z905,Z905⟩,⟨(R Z1815 u100 100),Z7057,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u52 Z2860 52),(R Z4238 u120 120)⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z6028,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 Z2154 108),Z7317,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z3112 57),(R Z4660 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4927 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1210,Z6146,Z1210,Z1210⟩,⟨(R u108 Z2253 108),Z7368,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3193⟩,⟨⟨(R u72 Z332 72),Z5313,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1422 91),Z6754,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2451 16),Z7651,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3322⟩,⟨⟨(R u14 Z680 14),(R Z5477 u120 120),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u16 Z1620 16),(R Z6958 u70 70),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u52 Z2669 52),Z3752⟩,⟨⟨(R u27 Z954 27),(R Z5774 u100 100),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),Z7176,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2937 121),Z4364⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4978,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u72 Z1241 72),Z6256,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u101 Z2304 101),Z7506,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3211⟩,⟨⟨(R u14 Z472 14),Z5370,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1499 u85 85),(R (R Z6817 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2553 52),Z7766,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3385⟩,⟨⟨Z764,(R Z5545 u100 100),Z764,Z764⟩,⟨(R Z1658 u80 80),(R Z6981 u70 70),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2777 u38 38),Z3830⟩,⟨⟨(R u52 Z1009 52),Z5805,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1974 37),(R (R Z7225 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2955 57),Z4520⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5052 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1347,Z6536,Z1347,Z1347⟩,⟨(R Z2350 u38 38),(R (R Z7572 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3267⟩,⟨⟨(R u91 Z548 91),Z5405,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1527,Z6882,Z1527,Z1527⟩,(R Z2593 u116 116),Z3564⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z5634 u120 120),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1761 u100 100),(R Z7024 u70 70),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2827,Z4080⟩,⟨⟨Z1109,(R Z5864 u120 120),Z1109,Z1109⟩,⟨(R u121 Z2096 121),Z7259,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4585 u100 100)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5231 u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z1385 91),(R Z6717 u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2414,(R (R Z7599 u21 21) u85 85),Z2414,Z2414⟩,Z3283⟩,⟨⟨(R u14 Z621 14),Z5443,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u27 Z1566 27),(R Z6920 u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2653 52),Z3644⟩,⟨⟨Z911,(R Z5739 u120 120),Z911,Z911⟩,⟨(R u52 Z1828 52),Z7094,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u52 Z2866 52),Z4272⟩,⟨⟨Z1181,(R Z6038 u70 70),Z1181,Z1181⟩,⟨(R u108 Z2158 108),(R (R Z7322 u21 21) u85 85),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3137 121),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4948 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1219,Z6166,Z1219,Z1219⟩,⟨(R u108 Z2261 108),Z7389,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3199⟩,⟨⟨(R u72 Z385 72),(R Z5317 u100 100),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u91 Z1426 91),Z6767,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2467 108),Z7676,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3351⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z5488,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1634,(R (R (R Z6962 u21 21) u70 70) u85 85),Z1634,Z1634⟩,(R u101 Z2729 101),Z3763⟩,⟨⟨(R u91 Z971 91),(R (R Z5779 u100 100) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z7185,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R u121 Z2941 121),Z4424⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5002 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6389,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),Z7519,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3245⟩,⟨⟨Z499,(R Z5376 u100 100),Z499,Z499⟩,⟨(R u14 Z1503 14),Z6826,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2573,Z7786,Z2573,Z2573⟩,Z3432⟩,⟨⟨Z770,(R Z5550 u100 100),Z770,Z770⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6992 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2796,Z3861⟩,⟨⟨Z1027,(R Z5843 u120 120),Z1027,Z1027⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7232,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2975 121),Z4532⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5197,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,Z6564,Z1353,Z1353⟩,⟨(R Z2378 u78 78),(R (R Z7578 u21 21) u85 85),(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3271⟩,⟨⟨(R u91 Z558 91),(R Z5413 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1533,(R Z6901 u70 70),Z1533,Z1533⟩,Z2636,Z3572⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5711 u100 100),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1773,(R Z7030 u70 70),Z1773,Z1773⟩,Z2847,(R Z4108 u120 120)⟩,⟨⟨Z1114,(R Z5871 u120 120),Z1114,Z1114⟩,⟨Z2117,Z7278,Z2117,Z2117⟩,(R u121 (R u91 Z3041 91) 121),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5261,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u91 Z1390 91),(R Z6722 u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,(R (R Z7620 u21 21) u85 85),Z2424,Z2424⟩,Z3293⟩,⟨⟨(R Z666 u78 78),Z5457,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R u91 Z1584 91),(R Z6926 u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2657 52),Z3661⟩,⟨⟨Z922,(R Z5749 u120 120),Z922,Z922⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7104 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2874,(R Z4300 u120 120)⟩,⟨⟨Z1194,(R Z6062 u70 70),Z1194,Z1194⟩,⟨Z2168,(R (R Z7330 u21 21) u85 85),Z2168,Z2168⟩,(R u121 Z3144 121),Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4712 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1199,(R Z6090 u70 70),Z1199,Z1199⟩,⟨(R u108 Z2198 108),Z7340,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3172⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5276 u100 100),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1396 27),(R Z6730 u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2432,(R (R Z7631 u21 21) u85 85),Z2432,Z2432⟩,Z3302⟩,⟨⟨(R u16 (R u14 Z673 14) 16),(R Z5466 u100 100),(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨(R u91 Z1592 91),(R Z6947 u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2662 52),Z3713⟩,⟨⟨Z932,(R Z5759 u100 100),Z932,Z932⟩,⟨(R u101 Z1893 101),Z7140,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2930 121),Z4324⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4960,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1227 u8 8),Z6212,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z7491 u21 21) u85 85),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3204⟩,⟨⟨(R u65 Z434 65),Z5326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z6800,Z1470,Z1470⟩,⟨(R u108 (R u104 Z2478 104) 108),Z7720,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3372⟩,⟨⟨Z724,(R Z5503 u120 120),Z724,Z724⟩,⟨Z1647,(R (R (R Z6970 u21 21) u70 70) u85 85),Z1647,Z1647⟩,Z2753,Z3816⟩,⟨⟨Z989,(R (R Z5785 u100 100) u120 120),Z989,Z989⟩,⟨(R u101 Z1939 101),Z7212,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2946,Z4468⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5011,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,(R (R Z6448 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2325,Z7555,Z2325,Z2325⟩,Z3259⟩,⟨⟨Z509,(R Z5381 u100 100),Z509,Z509⟩,⟨Z1509,Z6850,Z1509,Z1509⟩,⟨Z2586,Z7836,Z2586,Z2586⟩,Z3495⟩,⟨⟨(R Z775 u80 80),(R Z5577 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1734 u38 38),(R Z7000 u70 70),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2803 u120 120),Z3878⟩,⟨⟨(R Z1039 u116 116),Z5851,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1999 101),Z7239,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2980 121),Z4552⟩⟩,⟨⟨⟨Z161,Z5210,Z161,Z161⟩,⟨(R u91 Z1378 91),Z6666,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,(R (R Z7586 u21 21) u85 85),Z2388,Z2388⟩,Z3276⟩,⟨⟨(R Z589 u44 44),Z5420,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1544,(R Z6907 u70 70),Z1544,Z1544⟩,(R Z2645 u116 116),Z3620⟩,⟨⟨Z883,(R Z5716 u100 100),Z883,Z883⟩,⟨(R Z1812 u100 100),Z7047,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2855 u120 120),Z4210⟩,⟨⟨Z1139,Z5990,Z1139,Z1139⟩,⟨(R u108 Z2145 108),Z7290,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u108 Z3097 108),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4728,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z6102,Z1205,Z1205⟩,⟨Z2222,Z7350,Z2222,Z2222⟩,Z3184⟩,⟨⟨(R Z323 u8 8),(R Z5303 u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1400 27),Z6750,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2438,Z7646,Z2438,Z2438⟩,(R Z3314 u120 120)⟩,⟨⟨(R u14 Z677 14),(R Z5472 u100 100),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1603,(R Z6953 u70 70),Z1603,Z1603⟩,(R u52 Z2666 52),Z3724⟩,⟨⟨Z936,(R Z5771 u100 100),Z936,Z936⟩,⟨(R u101 Z1897 101),Z7171,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2934 121),Z4352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4972,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1232,Z6230,Z1232,Z1232⟩,⟨(R u37 Z2278 37),(R (R Z7498 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3208⟩,⟨⟨Z455,(R Z5363 u100 100),Z455,Z455⟩,⟨(R Z1495 u85 85),(R (R Z6809 u21 21) u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2529 121),Z7756,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3380⟩,⟨⟨Z739,Z5514,Z739,Z739⟩,⟨(R Z1655 u80 80),(R Z6977 u70 70),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2771,Z3823⟩,⟨⟨(R u52 Z1005 52),Z5796,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1971 37),(R (R Z7221 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2952 57),Z4504⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5039,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1331,Z6494,Z1331,Z1331⟩,⟨(R u14 Z2342 14),(R (R Z7567 u21 21) u85 85),(R u14 Z2342 14),(R u14 Z2342 14)⟩,Z3264⟩,⟨⟨(R u27 Z522 27),Z5402,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1518,Z6871,Z1518,Z1518⟩,⟨(R Z2590 u116 116),Z7846,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3547⟩,⟨⟨(R u16 Z783 16),Z5599,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1755,(R Z7007 u70 70),Z1755,Z1755⟩,Z2811,Z3891⟩,⟨⟨Z1106,(R Z5857 u120 120),Z1106,Z1106⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),Z7251,(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4576 u100 100) u120 120)⟩⟩,⟨⟨⟨Z165,Z5216,Z165,Z165⟩,⟨(R u91 Z1382 91),Z6712,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2404,(R (R Z7594 u21 21) u85 85),Z2404,Z2404⟩,Z3280⟩,⟨⟨(R u108 Z607 108),Z5431,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1551 u78 78),(R Z6914 u70 70),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u52 Z2650 52),Z3639⟩,⟨⟨Z906,Z5735,Z906,Z906⟩,⟨Z1817,Z7062,Z1817,Z1817⟩,Z2861,(R Z4240 u120 120)⟩,⟨⟨Z1148,(R Z6030 u70 70),Z1148,Z1148⟩,⟨(R u108 Z2155 108),Z7318,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z3118 57),Z4664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4930,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1212,Z6150,Z1212,Z1212⟩,⟨(R u108 Z2255 108),Z7383,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3194⟩,⟨⟨(R u72 Z334 72),Z5314,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1423 91),Z6758,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2462 108),Z7654,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3326⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5479,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u16 Z1622 16),(R (R (R Z6959 u21 21) u70 70) u85 85),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u52 Z2670 52),Z3754⟩,⟨⟨(R u91 Z964 91),(R (R Z5775 u100 100) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1902 101),Z7177,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2938 121),Z4368⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4980,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z1244 72),Z6270,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u101 Z2307 101),Z7507,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3219⟩,⟨⟨Z475,Z5371,Z475,Z475⟩,⟨Z1500,Z6819,Z1500,Z1500⟩,⟨(R u52 Z2554 52),Z7767,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3386⟩,⟨⟨Z765,(R Z5546 u100 100),Z765,Z765⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6982 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2779 u38 38),Z3841⟩,⟨⟨Z1016,(R Z5819 u120 120),Z1016,Z1016⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z7226 u21 21) u85 85),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u57 Z2956 57),Z4524⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5053 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1350,Z6546,Z1350,Z1350⟩,⟨Z2367,(R (R Z7575 u21 21) u85 85),Z2367,Z2367⟩,Z3268⟩,⟨⟨(R u91 Z550 91),(R Z5408 u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1528,(R (R (R Z6888 u21 21) u70 70) u85 85),Z1528,Z1528⟩,Z2594,Z3566⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z5661,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R Z1762 u100 100),(R Z7025 u70 70),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2829,(R Z4084 u100 100)⟩,⟨⟨Z1110,(R Z5865 u120 120),Z1110,Z1110⟩,⟨(R u121 Z2100 121),Z7262,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4587 u100 100)⟩⟩,⟨⟨⟨Z175,Z5240,Z175,Z175⟩,⟨(R u91 Z1387 91),(R (R (R Z6718 u21 21) u70 70) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2416,(R (R Z7600 u21 21) u85 85),Z2416,Z2416⟩,Z3284⟩,⟨⟨Z656,Z5445,Z656,Z656⟩,⟨(R u27 Z1570 27),(R Z6921 u70 70),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2654 52),Z3645⟩,⟨⟨Z918,(R Z5743 u120 120),Z918,Z918⟩,⟨(R u52 Z1834 52),(R (R Z7096 u21 21) u85 85),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2868,(R Z4276 u100 100)⟩,⟨⟨Z1183,(R (R (R Z6050 u21 21) u70 70) u85 85),Z1183,Z1183⟩,⟨(R u108 Z2159 108),(R (R Z7326 u21 21) u85 85),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3138 121),(R Z4680 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4953,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1222 u8 8),Z6190,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2262 108),Z7390,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3200⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z5320,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u91 Z1427 91),Z6773,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 Z2469 104),Z7679,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3352⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z5490 u120 120),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨Z1636,(R (R (R Z6965 u21 21) u70 70) u85 85),Z1636,Z1636⟩,(R u101 Z2732 101),Z3799⟩,⟨⟨(R u91 Z977 91),(R Z5780 u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z7186,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,(R u121 Z2942 121),Z4428⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5003,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6390,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z7525,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3246⟩,⟨⟨Z501,(R Z5377 u100 100),Z501,Z501⟩,⟨Z1504,Z6833,Z1504,Z1504⟩,⟨Z2574,Z7789,Z2574,Z2574⟩,Z3469⟩,⟨⟨(R Z771 u80 80),Z5567,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6995 u70 70),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2797,Z3862⟩,⟨⟨Z1029,(R Z5847 u120 120),Z1029,Z1029⟩,⟨(R u101 Z1995 101),Z7233,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2976 121),Z4536⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5198 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,Z6582,Z1355,Z1355⟩,⟨(R Z2379 u78 78),(R (R Z7579 u21 21) u85 85),(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3272⟩,⟨⟨Z560,(R Z5414 u120 120),Z560,Z560⟩,⟨Z1535,(R Z6903 u70 70),Z1535,Z1535⟩,Z2639,Z3578⟩,⟨⟨(R u65 Z859 65),(R Z5712 u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1787,(R Z7034 u70 70),Z1787,Z1787⟩,Z2850,Z4112⟩,⟨⟨Z1115,Z5872,Z1115,Z1115⟩,⟨Z2135,Z7280,Z2135,Z2135⟩,Z3052,Z4612⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5264 u120 120),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1392 91),(R Z6725 u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2427,(R (R Z7621 u21 21) u85 85),Z2427,Z2427⟩,Z3294⟩,⟨⟨(R Z668 u78 78),(R Z5460 u120 120),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u91 Z1585 91),(R Z6927 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2658 52),Z3663⟩,⟨⟨Z924,Z5750,Z924,Z924⟩,⟨(R u101 Z1889 101),(R (R Z7105 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u52 Z2877 52),Z4304⟩,⟨⟨(R Z1195 u85 85),(R Z6064 u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2170,(R (R Z7331 u21 21) u85 85),Z2170,Z2170⟩,(R u121 Z3149 121),(R Z4696 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4716 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1200 u85 85),(R Z6094 u70 70),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2201 108),Z7341,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3178⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5294 u120 120),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1397 27),(R (R Z6735 u21 21) u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2433,(R (R Z7632 u21 21) u85 85),Z2433,Z2433⟩,Z3303⟩,⟨⟨(R u16 (R u14 Z674 14) 16),(R Z5467 u100 100),(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨(R u91 Z1596 91),(R Z6948 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2663 52),Z3716⟩,⟨⟨Z933,(R Z5760 u100 100),Z933,Z933⟩,⟨(R u101 Z1894 101),Z7142,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121),Z4328⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4962 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1228,Z6214,Z1228,Z1228⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z7492 u21 21) u85 85),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3205⟩,⟨⟨(R u65 Z437 65),(R Z5330 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1476,Z6803,Z1476,Z1476⟩,⟨(R u57 Z2493 57),Z7724,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3373⟩,⟨⟨(R u16 Z726 16),(R Z5504 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1650,(R Z6972 u70 70),Z1650,Z1650⟩,Z2764,Z3817⟩,⟨⟨(R u52 Z999 52),(R Z5786 u100 100),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1958,(R (R Z7215 u21 21) u85 85),Z1958,Z1958⟩,(R u57 Z2947 57),Z4472⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5014 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1328,Z6454,Z1328,Z1328⟩,⟨Z2329,Z7556,Z2329,Z2329⟩,Z3260⟩,⟨⟨(R Z510 u78 78),(R Z5399 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1511,Z6853,Z1511,Z1511⟩,⟨Z2587,Z7840,Z2587,Z2587⟩,Z3540⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z5586,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R Z1735 u38 38),(R Z7003 u70 70),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2805 u120 120),Z3879⟩,⟨⟨(R Z1040 u116 116),Z5852,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z2000 101),Z7242,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2981 121),(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5213,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z1379 91),Z6670,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,(R (R Z7587 u21 21) u85 85),Z2389,Z2389⟩,Z3277⟩,⟨⟨(R u108 Z595 108),(R Z5421 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1547 u78 78),(R Z6908 u70 70),(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2646,Z3632⟩,⟨⟨Z896,(R Z5721 u120 120),Z896,Z896⟩,⟨(R Z1813 u100 100),Z7050,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2856 u120 120),Z4220⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z6010,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u108 Z2147 108),Z7292,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3100 u116 116),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1206,Z6106,Z1206,Z1206⟩,⟨(R u108 Z2250 108),Z7356,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3188⟩,⟨⟨(R Z324 u8 8),(R Z5308 u120 120),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1402 27),(R (R Z6751 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u16 Z2439 16),Z7649,(R u16 Z2439 16),(R u16 Z2439 16)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u14 Z678 14),Z5474,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1606,(R Z6954 u70 70),Z1606,Z1606⟩,(R u52 Z2667 52),Z3743⟩,⟨⟨(R u27 Z941 27),(R Z5772 u100 100),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),Z7174,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2935 121),(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4976,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u72 Z1235 72),Z6250,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u37 Z2285 37),(R (R Z7499 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3209⟩,⟨⟨Z459,Z5366,Z459,Z459⟩,⟨Z1496,(R (R Z6812 u21 21) u85 85),Z1496,Z1496⟩,⟨Z2537,Z7757,Z2537,Z2537⟩,Z3382⟩,⟨⟨Z761,(R Z5532 u100 100),Z761,Z761⟩,⟨(R Z1656 u80 80),(R Z6979 u70 70),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2774 u38 38),Z3824⟩,⟨⟨(R u52 Z1007 52),(R Z5798 u120 120),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1972 37),(R (R Z7222 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2953 57),Z4512⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5040,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1344,Z6510,Z1344,Z1344⟩,⟨(R u14 Z2345 14),(R (R Z7568 u21 21) u85 85),(R u14 Z2345 14),(R u14 Z2345 14)⟩,Z3265⟩,⟨⟨(R u27 Z531 27),Z5403,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u14 Z1519 14),Z6873,(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R Z2591 u116 116),Z3550⟩,⟨⟨(R u16 Z784 16),Z5606,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1759 u100 100),(R Z7008 u70 70),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2817,Z4054⟩,⟨⟨Z1107,(R Z5858 u120 120),Z1107,Z1107⟩,⟨(R u57 Z2067 57),Z7254,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5221,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1383 91),(R Z6714 u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2406,(R (R Z7595 u21 21) u85 85),Z2406,Z2406⟩,Z3281⟩,⟨⟨(R Z612 u80 80),Z5432,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1554 27),(R Z6916 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2651 52),Z3641⟩,⟨⟨Z909,Z5736,Z909,Z909⟩,⟨(R u52 Z1821 52),(R (R Z7082 u21 21) u85 85),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2863,Z4244⟩,⟨⟨Z1158,(R Z6034 u70 70),Z1158,Z1158⟩,⟨(R u108 Z2156 108),(R (R Z7320 u21 21) u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z3132 121),Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4933 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1214,Z6158,Z1214,Z1214⟩,⟨(R u108 Z2256 108),Z7385,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3197⟩,⟨⟨(R u72 Z335 72),Z5315,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1424 91),Z6761,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u104 Z2463 104),Z7658,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3339⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z5481,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u16 Z1623 16),(R (R (R Z6960 u21 21) u70 70) u85 85),(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2700,Z3756⟩,⟨⟨(R u91 Z967 91),(R Z5776 u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),Z7178,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2939 121),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4984,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1249 u120 120),Z6274,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2310 101),Z7509,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3236⟩,⟨⟨(R u14 Z478 14),Z5372,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1501,Z6820,Z1501,Z1501⟩,⟨(R u52 Z2557 52),Z7784,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3388⟩,⟨⟨Z766,(R (R Z5547 u100 100) u120 120),Z766,Z766⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6986 u70 70),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2784,Z3854⟩,⟨⟨Z1018,(R Z5839 u120 120),Z1018,Z1018⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7228,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2973 121),Z4526⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5054,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1351,Z6550,Z1351,Z1351⟩,⟨Z2376,(R (R Z7576 u21 21) u85 85),Z2376,Z2376⟩,Z3269⟩,⟨⟨(R u91 Z554 91),Z5409,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1530,(R Z6895 u70 70),Z1530,Z1530⟩,(R u52 Z2600 52),Z3569⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z5671 u100 100),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1763,(R Z7026 u70 70),Z1763,Z1763⟩,Z2831,Z4094⟩,⟨⟨Z1111,(R Z5869 u120 120),Z1111,Z1111⟩,⟨(R u121 Z2106 121),Z7263,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5241,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u91 Z1388 91),(R Z6719 u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,(R (R Z7603 u21 21) u85 85),Z2418,Z2418⟩,Z3289⟩,⟨⟨Z660,Z5452,Z660,Z660⟩,⟨(R u27 Z1571 27),(R Z6922 u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u52 Z2655 52),Z3649⟩,⟨⟨Z920,(R Z5747 u120 120),Z920,Z920⟩,⟨(R u37 Z1880 37),(R (R Z7097 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u52 Z2870 52),Z4292⟩,⟨⟨Z1184,(R (R (R Z6052 u21 21) u70 70) u85 85),Z1184,Z1184⟩,⟨Z2161,(R (R Z7327 u21 21) u85 85),Z2161,Z2161⟩,(R u121 Z3142 121),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4954,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1224 u8 8),Z6194,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2265 108),Z7391,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3201⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R Z5323 u120 120),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u91 Z1428 91),Z6776,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7685,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3353⟩,⟨⟨(R u16 (R u14 Z687 14) 16),Z5491,(R u16 (R u14 Z687 14) 16),(R u16 (R u14 Z687 14) 16)⟩,⟨Z1641,(R (R (R Z6966 u21 21) u70 70) u85 85),Z1641,Z1641⟩,(R u101 Z2734 101),Z3810⟩,⟨⟨(R u91 Z979 91),(R Z5782 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z7187,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u121 Z2943 121),(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5005,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6402 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),Z7536,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3251⟩,⟨⟨(R Z506 u78 78),(R (R Z5378 u100 100) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1505,Z6836,Z1505,Z1505⟩,⟨Z2577,Z7794,Z2577,Z2577⟩,Z3488⟩,⟨⟨(R Z772 u80 80),(R Z5568 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6996 u70 70),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2800 u120 120),Z3866⟩,⟨⟨Z1036,(R Z5848 u120 120),Z1036,Z1036⟩,⟨(R u101 Z1996 101),Z7235,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2977 121),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5201,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,Z6600,Z1356,Z1356⟩,⟨(R Z2380 u78 78),(R (R Z7582 u21 21) u85 85),(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3273⟩,⟨⟨Z565,Z5415,Z565,Z565⟩,⟨Z1537,(R (R (R Z6904 u21 21) u70 70) u85 85),Z1537,Z1537⟩,(R Z2641 u116 116),Z3579⟩,⟨⟨(R u65 Z866 65),(R (R Z5713 u100 100) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1788,(R Z7035 u70 70),Z1788,Z1788⟩,Z2852,Z4116⟩,⟨⟨Z1132,(R Z5956 u70 70),Z1132,Z1132⟩,⟨(R Z2140 u44 44),Z7281,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z3075 u44 44),Z4616⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5270 u100 100),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1393 91),(R Z6726 u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,(R (R Z7622 u21 21) u85 85),Z2429,Z2429⟩,Z3296⟩,⟨⟨(R Z669 u78 78),Z5461,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u91 Z1586 91),(R Z6929 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2659 52),Z3665⟩,⟨⟨Z929,Z5751,Z929,Z929⟩,⟨(R u101 Z1890 101),Z7113,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2915 57),Z4308⟩,⟨⟨(R Z1196 u85 85),(R Z6078 u70 70),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2193 u44 44),Z7333,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3150 121),Z4700⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21192 ok21192)
