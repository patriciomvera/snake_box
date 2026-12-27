import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s40836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 90165322530852) (lf 57349)) (node (lf 1417261) (lf 1116999921246863400) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 8855274919476792344620) (lf 1925339) (lf 1925339)) (node (lf 13429788193594314407980) (lf 7305550241306580729868) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 122891) (lf 3408193) (lf 13288128554) (lf 122891)) (node (lf 132503030849709) (lf 1035935128759353396) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295802005) (lf 9150666030031676768320) (lf 14295802005) (lf 14295802005)) (node (lf 141303419347121) (lf 9445615748240659480588) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642887) (lf 3211631) (lf 122058944790596) (lf 14429642887)) (node (lf 8120639541) (lf 1008922874092453972) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 990890333842407438) (lf 16846119067) (lf 16846119067)) (node (lf 1693419988264583224) (lf 8117459183229922230286) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2886000675) (lf 1035911486507892760) (lf 2886000675) (lf 2886000675)) (node (lf 8657575999) (lf 1135043454868357240) (lf 8657575999) (lf 8657575999)) (node (lf 15772459235) (lf 1112497971423395888) (lf 15772459235) (lf 15772459235)) (node (lf 140204578693311) (lf 1062930883168305172) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1597575) (lf 3522835) (lf 882795692287361060) (lf 1597575)) (node (lf 11879686285) (lf 1008913530458210348) (lf 11879686285) (lf 11879686285)) (node (lf 5302181903) (lf 9298113870836938735660) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368016167084) (lf 8781316788803793485836) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745353871) (lf 3293515) (lf 15838576682) (lf 11745353871)) (node (lf 8855301943827497320616) (lf 1026922978950807610) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967038151) (lf 9298276015816687157320) (lf 14967038151) (lf 14967038151)) (node (lf 111830139851395718072385586) (lf 8781641047976964751372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 837756402512576650) (lf 3424633) (lf 8707854103567829532742) (lf 837756402512576650)) (node (lf 9150449853405299277976) (lf 1026938372113596502) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232471756) (lf 135799618797588) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980599003) (lf 140747018862606) (lf 16980599003) (lf 16980599003))) (node (node (lf 125906229436579) (lf 878300893987373086) (lf 125906229436579) (lf 125906229436579)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 13134604253569890156580) (lf 1062957276212330564) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70927023743041) (lf 738675006653104154) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1220741) (lf 3244331) (lf 1062939679261327396) (lf 1220741)) (node (lf 61026049810447) (lf 864786795295408174) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513271053890756680) (lf 9150666019036560490540) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 110620845065368920025317422) (lf 738667310071709708) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 3473751) (lf 990888681219424304) (lf 14161240211)) (node (lf 12416622741) (lf 1008911878976176192) (lf 12416622741) (lf 12416622741)) (node (lf 16711950549) (lf 9372063005305799114848) (lf 16711950549) (lf 16711950549)) (node (lf 8389599349) (lf 6051225688587089690638) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080595983) (lf 3441023) (lf 14898937936) (lf 2080595983)) (node (lf 16980123829) (lf 1080987063388209219) (lf 16980123829) (lf 16980123829)) (node (lf 140202833862815) (lf 12013748250) (lf 140202833862815) (lf 140202833862815)) (node (lf 14020102025498824900700) (lf 90169885884436) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6912598055) (lf 1080950781316562974) (lf 6912598055) (lf 6912598055)) (node (lf 56629748359175) (lf 6862963506918730334248) (lf 56629748359175) (lf 56629748359175)) (node (lf 13208400242012121219110) (lf 655411) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304359002305) (lf 8781442897289941483546) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1237127) (lf 3473717) (lf 96762392346666) (lf 1237127)) (node (lf 35737416622125) (lf 1135014320159031342) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045637) (lf 9298276001523035996206) (lf 64327672045637) (lf 64327672045637)) (node (lf 70926084202605) (lf 1152998479011069964) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230218758660702340) (lf 3391845) (lf 8117459212916736180292) (lf 7822230218758660702340)) (node (lf 1515671) (lf 1008916277022687304) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 1112497969007476748) (lf 6376104027) (lf 6376104027)) (node (lf 16980549813) (lf 9529802766) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552459918) (lf 783709907374686232) (lf 140752253354076) (lf 999903581552459918)) (node (lf 8523341883) (lf 1135032463510175844) (lf 8523341883) (lf 8523341883)) (node (lf 8657838175) (lf 1062947929356861476) (lf 8657838175) (lf 8657838175)) (node (lf 16980484317) (lf 8781442893991406600212) (lf 16980484317) (lf 16980484317))) (node (node (lf 1333096279248805924) (lf 864783496760524840) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1646789) (lf 9150449844055423057960) (lf 1646789) (lf 1646789)) (node (lf 7181459499) (lf 1071977665580089436) (lf 7181459499) (lf 7181459499)) (node (lf 141303419248833) (lf 1062934181703188506) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 286727) (lf 3522823) (lf 1071946878649974820) (lf 286727)) (node (lf 24741897609229) (lf 1144021519011135528) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 8412580083304722071596) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091627) (lf 78074720927756) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171595) (lf 3178821) (lf 120952453726250) (lf 1171595)) (node (lf 12953460911) (lf 1116999922052169780) (lf 12953460911) (lf 12953460911)) (node (lf 134704470204565) (lf 9372062987713613070400) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541424) (lf 8707754992490189996044) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10268893333) (lf 3441009) (lf 129755526299716) (lf 10268893333)) (node (lf 8120639529) (lf 1035944471856726100) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605909) (lf 1062947927880466446) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018041) (lf 9445624756539425865742) (lf 17249018041) (lf 17249018041))) (node (node (lf 1017911383462019235) (lf 1116976279800709144) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575601) (lf 1144052853146370172) (lf 12953575601) (lf 12953575601)) (node (lf 15772442787) (lf 12013928496) (lf 15772442787) (lf 15772442787)) (node (lf 9445881521099733975230) (lf 120956211920916) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3490073) (lf 8707745998485074772004) (lf 1335443)) (node (lf 15906218149) (lf 1080958477897957420) (lf 15906218149) (lf 15906218149)) (node (lf 14966972615) (lf 9371909854331165917228) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007367613317292) (lf 7305604284502109274124) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879440525) (lf 3244369) (lf 7305793455477668479024) (lf 11879440525)) (node (lf 417827) (lf 1080971125435793466) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 9150611997831264501844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 8781650055176219508748) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 3539321) (lf 8781650087062056714310) (lf 8043618172539877081226)) (node (lf 11585104751532957909018) (lf 1117010364661170262) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 1112518860265586708) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 6493947549655459119124) (lf 17114816699) (lf 17114816699))) (node (node (lf 125905424130181) (lf 900806796221415454) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 9297933719155262193694) (lf 1613893) (lf 1613893)) (node (lf 134706081079493) (lf 108863664291910) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889590849) (lf 9445471640749164757018) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 120957285662756) (lf 11074117765)) (node (lf 131404458762415) (lf 963877534318641198) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 9372062976718496792620) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735783) (lf 8707601870102859120652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3556941843) (lf 3391835) (lf 1071953475720052784) (lf 3556941843)) (node (lf 16443154581) (lf 1035933476740448320) (lf 16443154581) (lf 16443154581)) (node (lf 16711852185) (lf 9372081021903331885156) (lf 16711852185) (lf 16711852185)) (node (lf 8389566565) (lf 8781343811501069385742) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375596047) (lf 107213926793227) (lf 15838576720) (lf 6375596047)) (node (lf 1135012671697354924) (lf 1135030260728823904) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 9371954918371161194702) (lf 882803944261713956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139105067180253) (lf 81369229508628) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15503532199) (lf 1134993976845107230) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768159698950) (lf 8412490009113151242280) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 129749620490291) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358904033) (lf 8191237158922709663770) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 1062946276330831914) (lf 13355901063)) (node (lf 62126769446959) (lf 864790093830291508) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308434414017740820) (lf 9371846811632964010042) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926084202545) (lf 8117360102938608271372) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 2080579607) (lf 3408231) (lf 8781541999571487998020) (lf 2080579607)) (node (lf 1466519) (lf 1035937878545055816) (lf 1466519) (lf 1466519)) (node (lf 6376087635) (lf 1112511163147206668) (lf 6376087635) (lf 6376087635)) (node (lf 9298276040562678857908) (lf 792711605111881742) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 532511) (lf 837753102903230488) (lf 140752387571806) (lf 532511)) (node (lf 12953575611) (lf 1117019160754192486) (lf 12953575611) (lf 12953575611)) (node (lf 8657838161) (lf 135802974158890) (lf 8657838161) (lf 8657838161)) (node (lf 70927023726655) (lf 8191237155624174780436) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 12416524453) (lf 954870334661230632) (lf 12416524453) (lf 12416524453)) (node (lf 12175328519692063621130) (lf 9298113868637915480104) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16846266603) (lf 1112519964743286878) (lf 16846266603) (lf 16846266603)) (node (lf 9482770506746634698944) (lf 8707854079378573721626) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 792723699739787300) (lf 1106053)) (node (lf 59926672416805) (lf 837764098019508268) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738445) (lf 9150485875051465343020) (lf 14832738445) (lf 14832738445)) (node (lf 132507057823917) (lf 5682263784414951669772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 3293509) (lf 130849266335786) (lf 13758734477)) (node (lf 132503030833321) (lf 1144021519816441908) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232641372183) (lf 9371900862525073948744) (lf 52232641372183) (lf 52232641372183)) (node (lf 958547) (lf 999876089399083020) (lf 958547) (lf 958547))) (node (node (lf 1253525) (lf 3391859) (lf 9445804930211334963268) (lf 1253525)) (node (lf 12416622745) (lf 1117009265149542484) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 1112479277846396948) (lf 8389369941) (lf 8389369941)) (node (lf 8389615723) (lf 8191345238716696985614) (lf 8389615723) (lf 8389615723))) (node (node (lf 55528894308389) (lf 1143997877564981272) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559289) (lf 8855337958876459368472) (lf 17248559289) (lf 17248559289)) (node (lf 59930162520101) (lf 1112497972765573188) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023841401) (lf 122055723565076) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1089541) (lf 3309861) (lf 8117459195324550135844) (lf 1089541)) (node (lf 1433647) (lf 1116999921515298860) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 9298167914032467279916) (lf 14966972559) (lf 14966972559)) (node (lf 69826572574823) (lf 84671790792716) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 3375445) (lf 107763951239216) (lf 1204243)) (node (lf 1466531) (lf 1135014320964337722) (lf 1466531) (lf 1466531)) (node (lf 14430150809) (lf 8855464099248444571744) (lf 14430150809) (lf 14430150809)) (node (lf 2023635) (lf 8781713105571002810380) (lf 2023635) (lf 2023635))) (node (node (lf 1812111373) (lf 3391869) (lf 8781713137456840015942) (lf 1812111373)) (node (lf 1126004372998078618) (lf 1144031962425442390) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 98416625795098) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889607277) (lf 8191048004439824875540) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8412526040113757855906) (lf 963857191004717086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940565910645915652) (lf 9297942726354516951070) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008066820260036) (lf 13289021510) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 70926621089889) (lf 990876586591207450) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 122056797306916) (lf 13221798021)) (node (lf 855780697969049742) (lf 1026927929101942830) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698586323) (lf 9371846805035894243374) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 882782497342308364) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704687637) (lf 3162463) (lf 8781641067768174051376) (lf 5704687637)) (node (lf 417831) (lf 1116998270033264704) (lf 417831) (lf 417831)) (node (lf 16711753881) (lf 9372081032898448162936) (lf 16711753881) (lf 16711753881)) (node (lf 7852564533) (lf 7305649321597894688782) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014032031887) (lf 125357412614155) (lf 1153051255569743952) (lf 105014032031887)) (node (lf 138551351476396) (lf 1035953267949748324) (lf 138551351476396) (lf 138551351476396)) (node (lf 9371954918370892693662) (lf 1112497970618089508) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719069) (lf 1153002877057581076) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503515783) (lf 774711504212951080) (lf 15503515783) (lf 15503515783)) (node (lf 8486466154191170060422) (lf 9371720700947792756776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 130853897093200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751841) (lf 891797393983979546) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11342651527) (lf 3522871) (lf 990899676335603754) (lf 11342651527)) (node (lf 62126769446953) (lf 954862086377865268) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 8265042170506912530496) (lf 14295916741) (lf 14295916741)) (node (lf 62129722499121) (lf 8781442889593360089100) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838659591) (lf 3539303) (lf 13153992772) (lf 5838659591)) (node (lf 1368215) (lf 1135017066589290568) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 16577036300) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 8707655914397899292686) (lf 974935) (lf 974935))) (node (node (lf 6510092319) (lf 954846693215076376) (lf 140753327095916) (lf 6510092319)) (node (lf 12819325103) (lf 1144040762276560998) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 120958292295722) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711701987074490430) (lf 891794095449096212) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 58827026571307) (lf 1008913530189774888) (lf 58827026571307) (lf 58827026571307)) (node (lf 1925325) (lf 9298185926231953539112) (lf 1925325) (lf 1925325)) (node (lf 62129722712165) (lf 16577839214) (lf 62129722712165) (lf 62129722712165)) (node (lf 3195139) (lf 8781650062872800903194) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 8707655926492527198244) (lf 1597573)) (node (lf 11068532859376786243596) (lf 954857688331354156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 8265096202707324796972) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590605) (lf 8117234002149041668108) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593097067773902854) (lf 3457353) (lf 1062970465587003434) (lf 9961593097067773902854)) (node (lf 12953460905) (lf 954870335869190202) (lf 12953460905) (lf 12953460905)) (node (lf 12618104422856248573974) (lf 9371954905720602493000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007667) (lf 1152998479011381260) (lf 1007667) (lf 1007667))) (node (node (lf 3959676955) (lf 3539315) (lf 1062958370958999622) (lf 3959676955)) (node (lf 16711688377) (lf 1144030862913814612) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329612) (lf 882803943187972116) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 8523833435) (lf 122055320911886) (lf 8523833435) (lf 8523833435))) (node (node (lf 88255274414894044026257412) (lf 774706006654812190) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 6346436652957855711262) (lf 1597507) (lf 1597507)) (node (lf 59930162274341) (lf 13153894451) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023808625) (lf 9445795896623801139220) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2483200005) (lf 3457321) (lf 9445624768634053771300) (lf 2483200005)) (node (lf 26941189316623) (lf 1144021519279570988) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716473473078771784) (lf 9298185928430976794668) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826438324271) (lf 738667307521572876) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403094675) (lf 3539285) (lf 8117459201921619902512) (lf 10403094675)) (node (lf 11363716797751741530148) (lf 954868683447631936) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711868617) (lf 9150666047623862812768) (lf 16711868617) (lf 16711868617)) (node (lf 1859795) (lf 7231790287708884205582) (lf 1859795) (lf 1859795))) (node (node (lf 761877) (lf 3539325) (lf 14764703824) (lf 761877)) (node (lf 12550840493) (lf 1035951068926492768) (lf 12550840493) (lf 12550840493)) (node (lf 105785658223678075989245982) (lf 1112497969947000858) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 14020102025499227619436) (lf 7231862348601457147924) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8412526040113757855876) (lf 1026907585788018718) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670170696942895236) (lf 8855464062964560855070) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 1153057307581481030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 116061638510497148122693696) (lf 792718202181648410) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 4764852231) (lf 3326257) (lf 140748495257636) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 1080971124630487086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 8855446057362144362542) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762365821102) (lf 999876089398771724) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136316053) (lf 3342687) (lf 130853695766576) (lf 117110136316053)) (node (lf 93696104730989123072213014) (lf 1144019867797536832) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117010369560772760) (lf 1112479277309526028) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114389) (lf 792711602964348942) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592719) (lf 756688309610414104) (lf 8781650099156684619868) (lf 122608365592719)) (node (lf 4362592287) (lf 1080989267981631588) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329693) (lf 11006271524) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249050845) (lf 8117360107336654782484) (lf 17249050845) (lf 17249050845))) (node (node (lf 10920724719606218145828) (lf 810740301231980584) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 180325276262468) (lf 8412553059507934543912) (lf 180325276262468) (lf 180325276262468)) (node (lf 8255283307) (lf 14765416540) (lf 8255283307) (lf 8255283307)) (node (lf 141304224555201) (lf 9445624763136495632410) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1646761) (lf 3473723) (lf 1071964470836232234) (lf 1646761)) (node (lf 11216124835161333678120) (lf 1008913530995081268) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832804037) (lf 9150593972437638709312) (lf 14832804037) (lf 14832804037)) (node (lf 13577380161132188794928) (lf 8191237151226128269324) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14429659287) (lf 3260781) (lf 8191345268403510935620) (lf 14429659287)) (node (lf 1515577) (lf 1144024264971190339) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 1112479277443743758) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 8191237152325639897102) (lf 2023639) (lf 2023639))) (node (node (lf 6510092313) (lf 1008889888743620632) (lf 6510092313) (lf 6510092313)) (node (lf 17114325167) (lf 1135039060579942512) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 129754385449002) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 8781541973183208931348) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 90068884478223274941366282) (lf 1035935127954047016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925327) (lf 9150368781461153497132) (lf 1925327) (lf 1925327)) (node (lf 68727060930605) (lf 6051171644292049518604) (lf 68727060930605) (lf 68727060930605)) (node (lf 3416479) (lf 9445795899922336022554) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3358983) (lf 990882084149346340) (lf 286725)) (node (lf 26941055131685) (lf 1134999474403246120) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794187) (lf 9150422824656682041388) (lf 1794187) (lf 1794187)) (node (lf 13429788191944845590572) (lf 639588118269378572) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 221195) (lf 3440961) (lf 1062958370958917674) (lf 221195)) (node (lf 106114751783081) (lf 1080962875944468532) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416725) (lf 9298239982621621616704) (lf 16443416725) (lf 16443416725)) (node (lf 140753663541484) (lf 891789697402585100) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 8707863109667572662340) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 1008922877850550356) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 9529876494) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693423836756623416) (lf 108861181181966) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 11208532131) (lf 1035935126880305176) (lf 11208532131) (lf 11208532131)) (node (lf 4362543153) (lf 1135043458626453624) (lf 4362543153) (lf 4362543153)) (node (lf 15369789603) (lf 135801497845808) (lf 15369789603) (lf 15369789603)) (node (lf 140203773386943) (lf 1071938082557263892) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3277077) (lf 8117450188125295378468) (lf 1204363)) (node (lf 15906250925) (lf 1026915282369413164) (lf 15906250925) (lf 15906250925)) (node (lf 7449862223) (lf 9371900847131911159852) (lf 7449862223) (lf 7449862223)) (node (lf 8855504637150434525356) (lf 9445399575458545303564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13892837519) (lf 3342667) (lf 15972810794) (lf 13892837519)) (node (lf 1466419) (lf 1026927929907249210) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 9372081006510169096264) (lf 14967038103) (lf 14967038103)) (node (lf 2023669) (lf 9445723834631716569100) (lf 2023669) (lf 2023669))) (node (node (lf 981871590588432522) (lf 3449251) (lf 9445723866517553774662) (lf 981871590588432522)) (node (lf 1531963) (lf 1026938375871692886) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1112510064172433428) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 8781713106670514438158) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413531813) (lf 837756401438113822) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 8412490003615593103390) (lf 1630403) (lf 1630403)) (node (lf 130307497681093) (lf 1112518863486812228) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023611969) (lf 8117306067439661121562) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1351813) (lf 3309867) (lf 1071946878650286116) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 878307492130979886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 9298239971626505338924) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567638062) (lf 8117306059743079727116) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 999895880608383024) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1008913531800387648) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239449) (lf 9372081019704308629600) (lf 15101239449) (lf 15101239449)) (node (lf 8121131109) (lf 7231817309306648477710) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375596059) (lf 3473791) (lf 1062971565098647632) (lf 6375596059)) (node (lf 16980123821) (lf 1080987068958376032) (lf 16980123821) (lf 16980123821)) (node (lf 140202699612319) (lf 16577151002) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224768237) (lf 8707601874500905631764) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11342766243) (lf 1080971123556745246) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768226848834) (lf 7379472340983537303592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13208400238163494748198) (lf 1466448) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141304358969585) (lf 7305793443383040573466) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1368199) (lf 3506485) (lf 990888681219162154) (lf 1368199)) (node (lf 62125695688749) (lf 1144021519413788718) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995510293) (lf 9371846808334429126708) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856946257) (lf 7231916387398939181068) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954862087049461892) (lf 3457381) (lf 8191246189211708604484) (lf 954862087049461892)) (node (lf 2023609) (lf 1008916280780783688) (lf 2023609) (lf 2023609)) (node (lf 6241869907) (lf 98415686582284) (lf 6241869907) (lf 6241869907)) (node (lf 16443547861) (lf 1062927584633110542) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552427150) (lf 878297595049787416) (lf 9445795936206219739228) (lf 999903581552427150)) (node (lf 4228243487) (lf 1144039659006836836) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313297) (lf 107764152565802) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345131228) (lf 7305793440084505690132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11342766245) (lf 878307491728326696) (lf 11342766245) (lf 11342766245)) (node (lf 745551) (lf 9371810772940340330536) (lf 745551) (lf 745551)) (node (lf 8255266859) (lf 1153057309057876060) (lf 8255266859) (lf 8255266859)) (node (lf 9482770506747171700960) (lf 1071941381092147226) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 1153011673150603300) (lf 548871)) (node (lf 59926403964965) (lf 878297596391964716) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480325) (lf 9150449846254446313516) (lf 15906480325) (lf 15906480325)) (node (lf 130307900350637) (lf 8707502790911056789516) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1269899) (lf 3195205) (lf 122052099571754) (lf 1269899)) (node (lf 132504104607919) (lf 1135006071473012788) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 9372081002112122585152) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663525040) (lf 8781541968785162420236) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10268893333) (lf 3457393) (lf 130855037943876) (lf 10268893333)) (node (lf 8120639513) (lf 1035944475614822484) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 806229005626982420) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 990869989521752078) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1351717) (lf 1116999920173121560) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 1144052856904466556) (lf 17248559295) (lf 17248559295)) (node (lf 8634112179769926238370) (lf 16577331248) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881518900173848766) (lf 8707854076080038838292) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597587) (lf 3277089) (lf 8781532974780047196196) (lf 1597587)) (node (lf 130303739076749) (lf 1080958476085649452) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 8412724198492798189612) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 693631313797922828) (lf 1957999) (lf 1957999))) (node (node (lf 1450127) (lf 3293521) (lf 882802289357127728) (lf 1450127)) (node (lf 417811) (lf 1116994971498381370) (lf 417811) (lf 417811)) (node (lf 15101255893) (lf 9298185950421209350228) (lf 15101255893) (lf 15101255893)) (node (lf 2007219) (lf 129751768203276) (lf 2007219) (lf 2007219))) (node (node (lf 221205) (lf 3187075) (lf 129755660517446) (lf 221205)) (node (lf 16845889723) (lf 1117010368419266646) (lf 16845889723) (lf 16845889723)) (node (lf 69825364451415) (lf 1153057304226037780) (lf 69825364451415) (lf 69825364451415)) (node (lf 16846119099) (lf 7231817312605183361044) (lf 16846119099) (lf 16846119099))) (node (node (lf 125906229502117) (lf 900827138461597726) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 9371720695450234617886) (lf 55531042054213) (lf 55531042054213)) (node (lf 134706081079461) (lf 135802974240838) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889525345) (lf 792718200034115610) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 8707854084876131860516) (lf 13221601413)) (node (lf 131403519221903) (lf 1008901983371526190) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151123) (lf 9372080991117006307372) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058031) (lf 8781388846397831544844) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3556974613) (lf 3539291) (lf 8191345257408394657840) (lf 3556974613)) (node (lf 134702322458773) (lf 1035935129564659776) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711950537) (lf 9298276037806919712880) (lf 16711950537) (lf 16711950537)) (node (lf 8389566549) (lf 9445426598155821203470) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375858207) (lf 107214061027339) (lf 15972810832) (lf 6375858207)) (node (lf 138551351525556) (lf 1135030264486920288) (lf 138551351525556) (lf 138551351525556)) (node (lf 8265145767599913156766) (lf 1112496871106445348) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980599021) (lf 990873288056324116) (lf 16980599021) (lf 16980599021))) (node (node (lf 11745419427) (lf 1135014319085289502) (lf 11745419427) (lf 11745419427)) (node (lf 8486466157489772093634) (lf 8855211866882985787432) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1108016365720846534) (lf 129754385449040) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304358904001) (lf 107762474844186) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 1071953475719790634) (lf 13356032135)) (node (lf 35737416605737) (lf 878307492533633076) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 8855446063959214129210) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856716849) (lf 8191147079233580695564) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5838675991) (lf 3424615) (lf 9445624786226239815748) (lf 5838675991)) (node (lf 1564839) (lf 1080973874818842696) (lf 1564839) (lf 1564839)) (node (lf 8255168603) (lf 9395658764) (lf 8255168603) (lf 8255168603)) (node (lf 991351) (lf 8117360104038119899150) (lf 991351) (lf 991351))) (node (node (lf 794655) (lf 864774700667502616) (lf 8781713150650979549278) (lf 794655)) (node (lf 12953575599) (lf 1117019164512288870) (lf 12953575599) (lf 12953575599)) (node (lf 12987084341976450695248) (lf 5369126954) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138711704186634747998) (lf 107762072190996) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12416589993) (lf 963862688562855976) (lf 12416589993) (lf 12416589993)) (node (lf 1695949) (lf 8412724196293774934056) (lf 1695949) (lf 1695949)) (node (lf 16040943843) (lf 15839158380) (lf 16040943843) (lf 16040943843)) (node (lf 9482770504547611443392) (lf 9445723842328297963546) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 8117360116132747804708) (lf 1138821)) (node (lf 59926672416781) (lf 864785695783780396) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 9298059827641410191404) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091597) (lf 6051198665889813790732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 3342661) (lf 140746078945322) (lf 918828891447050372)) (node (lf 12953460909) (lf 864793392365174842) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672326) (lf 9371909869724328706120) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 958515) (lf 9395896332) (lf 958515) (lf 958515))) (node (node (lf 12416393365) (lf 3424627) (lf 990900775847329862) (lf 12416393365)) (node (lf 16711622837) (lf 1117009268907638868) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 81367283351572) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615707) (lf 120955809267726) (lf 8389615707) (lf 8389615707))) (node (node (lf 55528894341157) (lf 1144021517937393688) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559281) (lf 9371846792941266337816) (lf 17248559281) (lf 17248559281)) (node (lf 55531981545509) (lf 107764152664132) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023841393) (lf 129752305074196) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 108862657576996) (lf 1409392645)) (node (lf 34637904994347) (lf 1135001673426501676) (lf 34637904994347) (lf 34637904994347)) (node (lf 16040714383) (lf 9371954890327439704108) (lf 16040714383) (lf 16040714383)) (node (lf 62129856897071) (lf 8707556834106585333772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 3391829) (lf 8707746005082144538672) (lf 1812111379)) (node (lf 1466515) (lf 1144021520219095098) (lf 1466515) (lf 1466515)) (node (lf 15101255881) (lf 9150612004428334268512) (lf 15101255881) (lf 15101255881)) (node (lf 2023603) (lf 9445795892225754628108) (lf 2023603) (lf 2023603))) (node (node (lf 6241345557) (lf 3416479) (lf 9445795924111591833670) (lf 6241345557)) (node (lf 12953542837) (lf 1144031966183538774) (lf 12953542837) (lf 12953542837)) (node (lf 105784551419033653416149022) (lf 792718200235491354) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727732019293) (lf 84672327663636) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8412490009117514285188) (lf 963877533244899358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 8855337962174994251806) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099008066820260004) (lf 16577511494) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926621089857) (lf 10335109146) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1105927) (lf 3178801) (lf 8707863092075386617892) (lf 1105927)) (node (lf 1071961176731410598) (lf 1035923581135798318) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 8265096203806836424750) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017742) (lf 891789696731267084) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980840614172431630340) (lf 3211615) (lf 122057602613296) (lf 83418980840614172431630340)) (node (lf 417815) (lf 1116999922857476160) (lf 417815) (lf 417815)) (node (lf 1117015867253227720) (lf 129754385539180) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 7852433461) (lf 8117306060842591354894) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076303) (lf 125353654517827) (lf 1153052355081388112) (lf 122606218076303)) (node (lf 1564735) (lf 1035953271707844708) (lf 1564735) (lf 1564735)) (node (lf 9371950412022486253726) (lf 98417297195044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 17249050869) (lf 7231916391796985692180) (lf 17249050869) (lf 17249050869))) (node (node (lf 8486285992611741450374) (lf 878296496611885096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 9297942731852075089960) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 135805658841168) (lf 1925227) (lf 1925227)) (node (lf 141304224751809) (lf 8117459189826991996954) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1253509) (lf 3359035) (lf 999906875724562474) (lf 1253509)) (node (lf 11215908654132681343016) (lf 954870335466537012) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916693) (lf 8855337980866691924032) (lf 14295916693) (lf 14295916693)) (node (lf 70926083956785) (lf 7305793435686459179020) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10268893331) (lf 3178861) (lf 1062957271447371844) (lf 10268893331)) (node (lf 2023591) (lf 1135017070347386952) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 1153057303689166860) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 8781442890692871716878) (lf 2040055) (lf 2040055))) (node (node (lf 532505) (lf 954870333587488792) (lf 140753461313646) (lf 532505)) (node (lf 12819325087) (lf 1117024658312331376) (lf 12819325087) (lf 12819325087)) (node (lf 17248821469) (lf 122057803939882) (lf 17248821469) (lf 17248821469)) (node (lf 141304358985967) (lf 8117459186528457113620) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 58827831877675) (lf 1026913083346157608) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679499) (lf 9298275998224501112872) (lf 1679499) (lf 1679499)) (node (lf 68727060930667) (lf 1153057310265835630) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227907) (lf 129752707727386) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3260687) (lf 8781442902787499622436) (lf 1138823)) (node (lf 11879686309) (lf 954870334929666092) (lf 11879686309) (lf 11879686309)) (node (lf 5436465167) (lf 8412670155297269645356) (lf 5436465167) (lf 5436465167)) (node (lf 139104127590573) (lf 8191020978444014092300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105863866925062) (lf 3162443) (lf 1071977664975962154) (lf 9961593105863866925062)) (node (lf 132504104607913) (lf 963872584167505978) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038163) (lf 9371972920119112007752) (lf 14967038163) (lf 14967038163)) (node (lf 811091) (lf 8191345237617185357836) (lf 811091) (lf 811091))) (node (node (lf 6107160603) (lf 3252619) (lf 1071965570347958342) (lf 6107160603)) (node (lf 12416524441) (lf 1144030866671910996) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 1112496870032703508) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523833403) (lf 8781650056275731136526) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044227608580) (lf 878296495940796446) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 565315) (lf 8855193846986918133790) (lf 565315) (lf 565315)) (node (lf 64328208785445) (lf 13154803780) (lf 64328208785445) (lf 64328208785445)) (node (lf 70927023808609) (lf 6493992588950267789338) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630683653) (lf 3522857) (lf 990882084149657636) (lf 4630683653)) (node (lf 61026184060943) (lf 810743599766863918) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791076936) (lf 9371972904725949218860) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69826438291503) (lf 6493992581253686394892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161191059) (lf 3359063) (lf 108863462883376) (lf 14161191059)) (node (lf 11363716797751741530132) (lf 954870336271843392) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430052505) (lf 9298240000213807661152) (lf 14430052505) (lf 14430052505)) (node (lf 1859763) (lf 8117234003248553295886) (lf 1859763) (lf 1859763))) (node (node (lf 761869) (lf 3359103) (lf 1062970465587003472) (lf 761869)) (node (lf 16980074677) (lf 1035951072684589152) (lf 16980074677) (lf 16980074677)) (node (lf 140202833862871) (lf 98416626106394) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020102025499227619420) (lf 7305649324896429572116) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1368103) (lf 1026927928028200990) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 9298194927933650157598) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820014244) (lf 120952453726259) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304359002361) (lf 8117360110635189665818) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 9445795905419894161444) (lf 4764917767)) (node (lf 1071961176664227982) (lf 1116988374428614702) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 9298167915131978907694) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762097385646) (lf 9395585036) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 810731505810817156) (lf 3490145) (lf 140749300564016) (lf 810731505810817156)) (node (lf 1515699) (lf 1144021520621748288) (lf 1515699) (lf 1515699)) (node (lf 1117015867253129368) (lf 1112496869495832588) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114357) (lf 882783596853936142) (lf 16712114357) (lf 16712114357))) (node (node (lf 855771350710796430) (lf 878294296514854936) (lf 9445732885811436437596) (lf 855771350710796430)) (node (lf 8523358271) (lf 1117018061242564708) (lf 8523358271) (lf 8523358271)) (node (lf 6510338141) (lf 12013830180) (lf 6510338141) (lf 6510338141)) (node (lf 139104664527069) (lf 8191147083631627206676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1333091880732508196) (lf 878300894658461736) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13490512069) (lf 9297996775047603634216) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 14764925020) (lf 7315742763) (lf 7315742763)) (node (lf 141303956250849) (lf 990876586591518746) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 900812294652477572) (lf 3522875) (lf 1153029265336860714) (lf 900812294652477572)) (node (lf 11216124835161333661736) (lf 1026919680415924276) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16443482325) (lf 9298167925027583557696) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363565) (lf 107761535320076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 3309933) (lf 120959433146436) (lf 10671546515)) (node (lf 4362543157) (lf 1144024269602144328) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 98415820488718) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 107761669537806) (lf 2039929) (lf 2039929))) (node (node (lf 1297089473536049176) (lf 1008913529116033048) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325151) (lf 1144046256076603504) (lf 17114325151) (lf 17114325151)) (node (lf 7181475939) (lf 130853897093162) (lf 7181475939) (lf 7181475939)) (node (lf 141304358756543) (lf 9445624759837960749076) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 90068884532267570048622602) (lf 1080956278874701864) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695883) (lf 7822257251347178405932) (lf 1695883) (lf 1695883)) (node (lf 68726792429613) (lf 639588115719241740) (lf 68726792429613) (lf 68726792429613)) (node (lf 3449251) (lf 792723697592254500) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 11006197796) (lf 548869)) (node (lf 26941055131661) (lf 1135014319756378152) (lf 26941055131661) (lf 26941055131661)) (node (lf 1925259) (lf 9297996777246626889772) (lf 1925259) (lf 1925259)) (node (lf 13429788193594314358828) (lf 8117206980551277395980) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 352267) (lf 3522881) (lf 1071965570347876394) (lf 352267)) (node (lf 11879702697) (lf 1080971125033140276) (lf 11879702697) (lf 11879702697)) (node (lf 121510330671253) (lf 9372026958916594040896) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990128) (lf 8117459182130410602508) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1253401) (lf 3309935) (lf 8781650085962545086532) (lf 1253401)) (node (lf 4362543129) (lf 1026937272601968724) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 12013649934) (lf 1810525) (lf 1810525)) (node (lf 17249018101) (lf 8707754993589701623822) (lf 17249018101) (lf 17249018101))) (node (node (lf 15235063971) (lf 1080947482781679640) (lf 15235063971) (lf 15235063971)) (node (lf 8657575985) (lf 1144050654123114616) (lf 8657575985) (lf 8657575985)) (node (lf 15772475619) (lf 990888681219186736) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099734106334) (lf 1153002877057892372) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3375385) (lf 8191237164420267802660) (lf 1335435)) (node (lf 130304007577741) (lf 1026927928967725100) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989263) (lf 8265105209906579554348) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368015970476) (lf 6051225687487578062860) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7600842271574514024582) (lf 3178833) (lf 17180917802) (lf 7600842271574514024582)) (node (lf 434227) (lf 1035930178205564986) (lf 434227) (lf 434227)) (node (lf 14430036119) (lf 8412724220483030745172) (lf 14430036119) (lf 14430036119)) (node (lf 2056437) (lf 122055186694156) (lf 2056437) (lf 2056437))) (node (node (lf 981886983952621706) (lf 3473785) (lf 122059079008326) (lf 981886983952621706)) (node (lf 67623924883483) (lf 1035945575126450262) (lf 67623924883483) (lf 67623924883483)) (node (lf 69825498701911) (lf 16577101844) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 6051225691885624573972) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692598437) (lf 864777999202385950) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 8855211861385427648542) (lf 1728707) (lf 1728707)) (node (lf 130307497681061) (lf 1112519962998456388) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590897) (lf 90170288537626) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1613957) (lf 3326251) (lf 1153011673150914596) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 900827139535339566) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107603027) (lf 9372026947921477763116) (lf 6107603027) (lf 6107603027)) (node (lf 110621361578709332299202606) (lf 8191093036038052151308) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1220629) (lf 3539287) (lf 11811815472) (lf 1220629)) (node (lf 12148056213) (lf 1026926277485690944) (lf 12148056213) (lf 12148056213)) (node (lf 16711852233) (lf 9298276031209849946212) (lf 16711852233) (lf 16711852233)) (node (lf 8121131093) (lf 84671925010446) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080563215) (lf 3506559) (lf 1071978764487606352) (lf 2080563215)) (node (lf 16980025517) (lf 1117015862219309152) (lf 16980025517) (lf 16980025517)) (node (lf 140202699579551) (lf 1062947928685772826) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768221) (lf 882786895388819476) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 11745435815) (lf 1116979578335592478) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 7822194198753371848744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012120989734) (lf 974928) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 141304358969569) (lf 882790194729222170) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1630343) (lf 3522869) (lf 999895880608120874) (lf 1630343)) (node (lf 35737416622121) (lf 837768496066019380) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879364) (lf 8855446060660679245876) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129856946225) (lf 7305703363693911605260) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087250813060) (lf 3539301) (lf 108864805060676) (lf 954862087250813060)) (node (lf 1564851) (lf 1026930675532202056) (lf 1564851) (lf 1564851)) (node (lf 8255152219) (lf 135799081926668) (lf 8255152219) (lf 8255152219)) (node (lf 16443547829) (lf 7231916388498450808846) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 810731505138958360) (lf 129757271130206) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 1144039662764933220) (lf 8523341871) (lf 8523341871)) (node (lf 6510321745) (lf 108856349188138) (lf 6510321745) (lf 6510321745)) (node (lf 2089087) (lf 882786896194338836) (lf 2089087) (lf 2089087))) (node (node (lf 11879653543) (lf 900827139132686376) (lf 11879653543) (lf 11879653543)) (node (lf 876623) (lf 9371846801737359360040) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 14898937907) (lf 16040960235) (lf 16040960235)) (node (lf 9482770506747171700928) (lf 8191345245313766752282) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 7231916400593078714404) (lf 548899)) (node (lf 59926403964941) (lf 810742500255236140) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758931085) (lf 9298023798844391161900) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091621) (lf 8781289767206029213708) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3227973) (lf 655402) (lf 1155085)) (node (lf 16174686383) (lf 1135014320561684532) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 8265096218100487585864) (lf 1761367) (lf 1761367)) (node (lf 1007733) (lf 9445624755439914237964) (lf 1007733) (lf 1007733))) (node (node (lf 1253527) (lf 3482023) (lf 140750642741316) (lf 1253527)) (node (lf 12953526453) (lf 1080980468130512980) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 1112473780288176148) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 9530114062) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 1134990678310223896) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744817) (lf 8412490000317058220056) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 1112519961656279088) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 8781641052375011262484) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3195173) (lf 9445615761434799013924) (lf 1597603)) (node (lf 15906218125) (lf 1080971124496269356) (lf 15906218125) (lf 15906218125)) (node (lf 13893165199) (lf 8855446056262632734764) (lf 13893165199) (lf 13893165199)) (node (lf 69826572574827) (lf 8117261023746805940236) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1450125) (lf 3342673) (lf 8117450194722365145136) (lf 1450125)) (node (lf 1482931) (lf 1116999922454822970) (lf 1482931) (lf 1482931)) (node (lf 14430150857) (lf 9298276022413756923988) (lf 14430150857) (lf 14430150857)) (node (lf 2056439) (lf 130851279847436) (lf 2056439) (lf 2056439))) (node (node (lf 221197) (lf 3219847) (lf 130855172161606) (lf 221197)) (node (lf 16845856923) (lf 1135024763170685014) (lf 16845856923) (lf 16845856923)) (node (lf 69825364451359) (lf 806234503587856410) (lf 69825364451359) (lf 69825364451359)) (node (lf 9372081034554964132026) (lf 693635711844433940) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229436549) (lf 954849991749959710) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953868501719538221060) (lf 8264925058224903012382) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130307497435301) (lf 1112510067527876678) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926889525313) (lf 882790193923702810) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 8781641061171104284708) (lf 11074183301)) (node (lf 131403384938639) (lf 1008913530592428078) (lf 131403384938639) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 8412553062806469427246) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203907735759) (lf 9445471633052583362572) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5704458261) (lf 3195229) (lf 120958090969136) (lf 5704458261)) (node (lf 9002839869819446395028) (lf 1080969473014235200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101141145) (lf 9372063014101892137072) (lf 15101141145) (lf 15101141145)) (node (lf 8389566517) (lf 6493992582353198022670) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 107215269134347) (lf 17180917840) (lf 52228882915343)) (node (lf 138551351525548) (lf 1144037459983581280) (lf 138551351525548) (lf 138551351525548)) (node (lf 9371954918371161194654) (lf 891802890870874148) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980599005) (lf 9932455956) (lf 16980599005) (lf 16980599005))) (node (node (lf 15503515811) (lf 1144001176099864606) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 9150359772062875484200) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846502) (lf 129750358917200) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304358772929) (lf 8707745992987516633114) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1253511) (lf 3473719) (lf 891820483057057834) (lf 1253511)) (node (lf 62125695672361) (lf 900818890849321012) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308438262509764628) (lf 9150611983537613340730) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926084186193) (lf 96766418878476) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838659603) (lf 3457383) (lf 990899676335702084) (lf 5838659603)) (node (lf 1564823) (lf 1117002668079775816) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 12013633548) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 8191147080333092323342) (lf 1040503) (lf 1040503))) (node (node (lf 4362330137) (lf 878307490654584856) (lf 9445804944504986124382) (lf 4362330137)) (node (lf 12953575583) (lf 1135033559263707238) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 16576544810) (lf 15101321437) (lf 15101321437)) (node (lf 115457138711704186634747966) (lf 8781532965983954173972) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 828759099802173604) (lf 963877533915988008) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1679555) (lf 8855446054063609479208) (lf 1679555) (lf 1679555)) (node (lf 16846282987) (lf 16577822828) (lf 16846282987) (lf 16846282987)) (node (lf 9482761497348356702400) (lf 122056126218266) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 8191147092427720228900) (lf 1204357)) (node (lf 59926403915789) (lf 878307491996762156) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465223) (lf 9371846803936382615596) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091565) (lf 7231790286609372577804) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3162439) (lf 999920069864292394) (lf 1171471)) (node (lf 132504104607917) (lf 878307492936286266) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 9150593976835685220424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007715) (lf 1062926485121794060) (lf 1007715) (lf 1007715))) (node (node (lf 1515673) (lf 3473779) (lf 999907975236288582) (lf 1515673)) (node (lf 12953526441) (lf 1135023663659057236) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 98416223141908) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 8707854072781503954958) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414894044227608610) (lf 756691608145297438) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197695665) (lf 8855446045267516456984) (lf 141300197695665) (lf 141300197695665)) (node (lf 64328745918533) (lf 990899676335603763) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841377) (lf 130851816718356) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483134469) (lf 3408169) (lf 8707755005684329529380) (lf 2483134469)) (node (lf 26941189349391) (lf 1135014320024813612) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434569) (lf 8855464070661142249516) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574767) (lf 8781343810401557757964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82814444134824463330082835) (lf 3424597) (lf 8781532981377116962864) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 900825487919087680) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 9298185957018279116896) (lf 16711950551) (lf 16711950551)) (node (lf 2056419) (lf 6051198666989325418510) (lf 2056419) (lf 2056419))) (node (node (lf 6241345549) (lf 3441021) (lf 9445804931310846591046) (lf 6241345549)) (node (lf 12953542829) (lf 1026943869671735392) (lf 12953542829) (lf 12953542829)) (node (lf 105785658228184424664121374) (lf 882803943590625306) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492573) (lf 8707556838504631844884) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8412526037914533249156) (lf 1008893187278503966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 9371846796239801221150) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062975421309026468) (lf 1062958375723958342) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 70926620958785) (lf 1071941381091835930) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 129753378816036) (lf 1543626759)) (node (lf 1071953480082833550) (lf 1035935128356700206) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698602707) (lf 9298113871936450363438) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017710) (lf 76971182997516) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516071190675) (lf 3277151) (lf 8781650074967428808752) (lf 99516071190675)) (node (lf 516135) (lf 1135012668542779456) (lf 516135) (lf 516135)) (node (lf 1008923978503880856) (lf 1112470481216372748) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980582645) (lf 8191093037137563779086) (lf 16980582645) (lf 16980582645))) (node (node (lf 122608365592731) (lf 711652313336627224) (lf 122060555403356) (lf 122608365592731)) (node (lf 4362592315) (lf 1080989264223535204) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 135800692539428) (lf 1843297) (lf 1843297)) (node (lf 141304224653533) (lf 7305703368091958116372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1384489) (lf 783718703467708456) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9371729708147047514152) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 140754065293392) (lf 7449976939) (lf 7449976939)) (node (lf 141304224686305) (lf 108861986488346) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1384601) (lf 3391803) (lf 13153894442) (lf 1384601)) (node (lf 11216124826914795126824) (lf 963869285632622644) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510330785941) (lf 9371846814931498893376) (lf 121510330785941) (lf 121510330785941)) (node (lf 13577380161132323242032) (lf 882782498147827724) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10671562903) (lf 3195245) (lf 1071964470836330564) (lf 10671562903)) (node (lf 2023575) (lf 1144024264971190283) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 806225706689396750) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 7305793436785970806798) (lf 2089207) (lf 2089207))) (node (node (lf 794649) (lf 963853892469833752) (lf 794649) (lf 794649)) (node (lf 17114325179) (lf 1117024662070427760) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668572) (lf 417834) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358985951) (lf 108861583835156) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 58827831894059) (lf 1026927928699289640) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695939) (lf 9372080988917983051816) (lf 1695939) (lf 1695939)) (node (lf 68727060930661) (lf 5460875833932270125068) (lf 68727060930661) (lf 68727060930661)) (node (lf 3252619) (lf 130852219371546) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 9445525689442251440164) (lf 1204359)) (node (lf 97318390243469) (lf 963877534184423468) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 8855392013067104190508) (lf 6375989319) (lf 6375989319)) (node (lf 130307497500845) (lf 81373255860236) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961593105864873598986) (lf 3195211) (lf 14898937898) (lf 9961593105864873598986)) (node (lf 16174686377) (lf 1008908580441292858) (lf 16174686377) (lf 16174686377)) (node (lf 14430134471) (lf 9371981927318366765128) (lf 14430134471) (lf 14430134471)) (node (lf 811059) (lf 120955675049996) (lf 811059) (lf 811059))) (node (node (lf 6107389979) (lf 3375481) (lf 8191345269503022563398) (lf 6107389979)) (node (lf 16711622825) (lf 1008923973604081750) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520908) (lf 891811142442729492) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114833147) (lf 129751902421006) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517145063587) (lf 783713205909569566) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 7822194193255813709854) (lf 581699) (lf 581699)) (node (lf 13134604257418382426180) (lf 13154312260) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70927023808577) (lf 7231862351899992031258) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 999889283538616356) (lf 4630814725)) (node (lf 25841409253391) (lf 878300895061114926) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271052884099144) (lf 8855473077860397006892) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 61029808201775) (lf 7231862344203410636812) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10403111059) (lf 3408215) (lf 8707755012281399296048) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 963875882702389312) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868569) (lf 9372026976508780085344) (lf 16711868569) (lf 16711868569)) (node (lf 9224480056518695862450) (lf 81373390077966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241296397) (lf 3383707) (lf 1071977664975962192) (lf 6241296397)) (node (lf 16980074669) (lf 1080987063388209163) (lf 16980074669) (lf 16980074669)) (node (lf 123710025162911) (lf 990876586591281178) (lf 123710025162911) (lf 123710025162911)) (node (lf 14020102025499227553884) (lf 738671708118220820) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3154452519) (lf 1035914785042776094) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 9298239963929923944478) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 120954265763920) (lf 1892455) (lf 1892455)) (node (lf 141304359002353) (lf 96767358402586) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9666409167489918418951) (lf 3391797) (lf 882802288551657514) (lf 9666409167489918418951)) (node (lf 1450033) (lf 1116999921649516590) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9150611976940543574062) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 1062926485121482764) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954846693886673028) (lf 3514795) (lf 8781713125362212110384) (lf 954846693886673028)) (node (lf 1564857) (lf 954873085252239432) (lf 1564857) (lf 1564857)) (node (lf 1117015867118911640) (lf 891789696731340812) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980549861) (lf 78070694625294) (lf 16980549861) (lf 16980549861))) (node (node (lf 999886538786652302) (lf 774702708119928856) (lf 129757136912476) (lf 999886538786652302)) (node (lf 4228341807) (lf 1117018065000661092) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329681) (lf 11006828580) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980549869) (lf 96766955749396) (lf 16980549869) (lf 16980549869))) (node (node (lf 1333096278779019300) (lf 837761898996252712) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 13490512069) (lf 9371783751342576058408) (lf 13490512069) (lf 13490512069)) (node (lf 8255299691) (lf 16577691740) (lf 8255299691) (lf 8255299691)) (node (lf 141303956250817) (lf 999883785980477466) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1138699) (lf 3350935) (lf 108857020432426) (lf 1138699)) (node (lf 106114751783085) (lf 1026927929504596020) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803989) (lf 9371954901322555981888) (lf 14832803989) (lf 14832803989)) (node (lf 132507192107185) (lf 8707745985290935238668) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 3342701) (lf 8707854102468317904964) (lf 14429642899)) (node (lf 3825639465) (lf 963886877818667092) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 882803942785318926) (lf 14967070875) (lf 14967070875)) (node (lf 1693423836756623476) (lf 8781532962685419290638) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1335331) (lf 1026904287253135384) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 1144046255204073539) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 140749501890602) (lf 7181492323) (lf 7181492323)) (node (lf 140204578824415) (lf 990873288056635412) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 90068884532266470469812234) (lf 1080971124227833896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794243) (lf 7896044227642150830124) (lf 1794243) (lf 1794243)) (node (lf 13429788193594314408036) (lf 6493893502061884063756) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3482023) (lf 882795691481841700) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3424519) (lf 1062939679261016100) (lf 90119)) (node (lf 59926672416811) (lf 1144006673658003496) (lf 59926672416811) (lf 59926672416811)) (node (lf 8634058124478226382986) (lf 9371783753541599313964) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507057873125) (lf 8190993956846249820172) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1155211) (lf 3547567) (lf 1153030364848504874) (lf 1155211)) (node (lf 132503030849705) (lf 1116991672963498036) (lf 132503030849705) (lf 132503030849705)) (node (lf 134705007206549) (lf 9298276011418640646208) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011731837104) (lf 108861046964236) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1261038683667218452) (lf 3342703) (lf 9445732872617296904260) (lf 1261038683667218452)) (node (lf 8120705081) (lf 1026937276360065108) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 16577052686) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114361) (lf 8781541969884674048014) (lf 16712114361) (lf 16712114361))) (node (node (lf 15235080355) (lf 1080971123154092056) (lf 15235080355) (lf 15235080355)) (node (lf 11806492703664705568816) (lf 1144050657881211000) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15504007331) (lf 11811577904) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 8191345242015231868948) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3408153) (lf 107763145932836) (lf 1597579)) (node (lf 11611185293) (lf 1035935128222482476) (lf 11611185293) (lf 11611185293)) (node (lf 7449731087) (lf 9150548925446248644652) (lf 7449731087) (lf 7449731087)) (node (lf 9298226494919463764140) (lf 7231817308207136849932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171597) (lf 3211601) (lf 1071986461069115434) (lf 1171597)) (node (lf 483379) (lf 1080966174479351866) (lf 483379) (lf 483379)) (node (lf 118211661586583) (lf 8855446078252865290324) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 8707863078881247084556) (lf 2007267) (lf 2007267))) (node (node (lf 981886983751221386) (lf 3506553) (lf 8707863110767084290118) (lf 981886983751221386)) (node (lf 11585104751532957909034) (lf 1080981571400237142) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690001951) (lf 1062947928283119636) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 693635709294297108) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229469349) (lf 878307491057238046) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 9150359766565317345310) (lf 1859779) (lf 1859779)) (node (lf 125909316706469) (lf 1153057307447263300) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926889590881) (lf 8707601877799440515098) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 8191345250811324891172) (lf 10000375941)) (node (lf 131403519221927) (lf 954870335063883822) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933395) (lf 9298276000423524368428) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735787) (lf 90169349013516) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677893651) (lf 3359067) (lf 1062946276331094064) (lf 1677893651)) (node (lf 16443154597) (lf 1026927930309902400) (lf 16443154597) (lf 16443154597)) (node (lf 14295834777) (lf 9372063007504822370404) (lf 14295834777) (lf 14295834777)) (node (lf 8121131061) (lf 8707556835206096961550) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228112399) (lf 3309953) (lf 1153043558988234832) (lf 4228112399)) (node (lf 105565599989932) (lf 1117015865977405536) (lf 105565599989932) (lf 105565599989932)) (node (lf 140202699514015) (lf 1153006175593095194) (lf 140202699514015) (lf 140202699514015)) (node (lf 17249050875) (lf 891794094777778196) (lf 17249050875) (lf 17249050875))) (node (node (lf 11342766215) (lf 1116999920575774750) (lf 11342766215) (lf 11342766215)) (node (lf 98531217785703672605851654) (lf 8264916056523206393896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 2023504) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969537) (lf 8117450182627737239578) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 11811553322) (lf 13355835527)) (node (lf 62125695688745) (lf 878304193998700596) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308438262509879316) (lf 9150666023434607001652) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084202577) (lf 792710505600253964) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1237015) (lf 3359079) (lf 8707755023276515573828) (lf 1237015)) (node (lf 1466535) (lf 1026930679290298440) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 1112510063635562508) (lf 6241869851) (lf 6241869851)) (node (lf 16443416757) (lf 7305703364793423233038) (lf 16443416757) (lf 16443416757))) (node (node (lf 253977) (lf 878300893584719896) (lf 130856782774366) (lf 253977)) (node (lf 8523341855) (lf 1080990367493259366) (lf 8523341855) (lf 8523341855)) (node (lf 8657838173) (lf 108863664209962) (lf 8657838173) (lf 8657838173)) (node (lf 70927023726687) (lf 8117450179329202356244) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11879653541) (lf 954855489308098600) (lf 11879653541) (lf 11879653541)) (node (lf 876635) (lf 8265096200508301541416) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 16577708126) (lf 15906726115) (lf 15906726115)) (node (lf 9482770506747171569856) (lf 120956614574106) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 878300894926897196) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906611405) (lf 9371810775139363586092) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 9445372553860781031436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1206988890263601156) (lf 3260741) (lf 129749620490282) (lf 1206988890263601156)) (node (lf 11879686313) (lf 1144013270727770164) (lf 11879686313) (lf 11879686313)) (node (lf 52232641470535) (lf 9298113886230101524552) (lf 52232641470535) (lf 52232641470535)) (node (lf 958563) (lf 990868890010124300) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 3359091) (lf 9445795923012080205892) (lf 12416393365)) (node (lf 12416622761) (lf 1080980471888609364) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 806234503185203220) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 1152999578523009038) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528357437477) (lf 1135014318682636312) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953526449) (lf 9150395792063801491480) (lf 12953526449) (lf 12953526449)) (node (lf 59930162520133) (lf 891820490371940420) (lf 59930162520133) (lf 59930162520133)) (node (lf 2105473) (lf 9445723839029763080212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 891802891542118436) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 1116987274916986924) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 9150593961442522431532) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929839) (lf 8191048000041778364428) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11812323468) (lf 3162451) (lf 8191237171017337569328) (lf 11812323468)) (node (lf 1532083) (lf 1135009370007896122) (lf 1532083) (lf 1532083)) (node (lf 16711868629) (lf 8855446079352376918102) (lf 16711868629) (lf 16711868629)) (node (lf 2023651) (lf 140746884644876) (lf 2023651) (lf 2023651))) (node (node (lf 761883) (lf 3375485) (lf 140750776959046) (lf 761883)) (node (lf 138001528610971) (lf 1135024766928781398) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 84665818234906) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 8117261028144852451348) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 954870333990141982) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 8855220868584682405918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134705543946405) (lf 1112511167039520838) (lf 134705543946405) (lf 134705543946405)) (node (lf 70926889394241) (lf 84667764391962) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 9445723847825856102436) (lf 13221666949)) (node (lf 131404458745999) (lf 1026916381881040942) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 9298059828740921819182) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735727) (lf 792710503452721164) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 3277149) (lf 8707854091473201627184) (lf 46732801155093)) (node (lf 516147) (lf 1080971125838446656) (lf 516147) (lf 516147)) (node (lf 16711950489) (lf 9372081028500401651824) (lf 16711950489) (lf 16711950489)) (node (lf 7852564565) (lf 7231862345302922264590) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421577519247) (lf 109964249595915) (lf 1071986461069115472) (lf 87421577519247)) (node (lf 138550948823212) (lf 1144037463741677664) (lf 138550948823212) (lf 138550948823212)) (node (lf 9371954918371161129118) (lf 891811143516471332) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224719085) (lf 1062930883167993876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503581351) (lf 1144021518340046878) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 9297933724652820332584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 135805524607056) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304224751857) (lf 8781532969282489057306) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1384583) (lf 3506487) (lf 107757508788266) (lf 1384583)) (node (lf 62126769446957) (lf 900827139937992756) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832804051) (lf 9298239979323086733370) (lf 14832804051) (lf 14832804051)) (node (lf 70926084186161) (lf 8707655913298387664908) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5838725143) (lf 3506535) (lf 999906875724660804) (lf 5838725143)) (node (lf 2023615) (lf 1117002671837872200) (lf 2023615) (lf 2023615)) (node (lf 104576584825608357357961242) (lf 9396215820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974951) (lf 96766553096206) (lf 974951) (lf 974951))) (node (node (lf 6509813785) (lf 900827138058944536) (lf 130857722298476) (lf 6509813785)) (node (lf 17114341567) (lf 1135033563021803622) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490653) (lf 120952453488682) (lf 141302345490653) (lf 141302345490653)) (node (lf 115457138711704186634616894) (lf 9445615752638705991700) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32438747504683) (lf 1008898684836642856) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794253) (lf 9298167911833444024360) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 15972810803) (lf 1941613) (lf 1941613)) (node (lf 3162371) (lf 8707863086577828479002) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 96768029491236) (lf 1335429)) (node (lf 11068262641749675245580) (lf 900827139401121836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 7896161321232462676012) (lf 6376005711) (lf 6376005711)) (node (lf 132507057627309) (lf 666609716033650700) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961448981879698046982) (lf 3227975) (lf 14764703786) (lf 9961448981879698046982)) (node (lf 16174686381) (lf 900827140340645946) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419007622332438) (lf 9298167929425630068808) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007699) (lf 1071933684510752780) (lf 1007699) (lf 1007699))) (node (node (lf 1269787) (lf 3506547) (lf 13288210502) (lf 1269787)) (node (lf 12953526425) (lf 1135023667417153620) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344076) (lf 792714901700608020) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833451) (lf 8781641049076476379150) (lf 8523833451) (lf 8523833451))) (node (node (lf 88255274378863047984037892) (lf 878294296917508126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 9298185917435860516888) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 64328745918501) (lf 999906881429028932) (lf 64328745918501) (lf 64328745918501)) (node (lf 70927023841345) (lf 140747421515796) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630618117) (lf 3424553) (lf 8781541981979301953572) (lf 4630618117)) (node (lf 61026184060971) (lf 1144008872681259052) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192777) (lf 9150611975841031946284) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438324327) (lf 9445426597056309575692) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 3490133) (lf 891809488611885104) (lf 10134659219)) (node (lf 64324987297813) (lf 900827140743299136) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101255833) (lf 8855473106447699329120) (lf 15101255833) (lf 15101255833)) (node (lf 2056403) (lf 6493920524759159963662) (lf 2056403) (lf 2056403))) (node (node (lf 172045) (lf 3506557) (lf 999920069864292432) (lf 172045)) (node (lf 16980123835) (lf 1026943873429831776) (lf 16980123835) (lf 16980123835)) (node (lf 105785658228184424395685918) (lf 1112496870435356698) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792889672658419804) (lf 6493992585651732906004) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8412526040113556504708) (lf 1008913529518686238) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8855446048566051340318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 1153030368271532102) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 70926084087873) (lf 7231916395095520575514) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 2617368583) (lf 3309873) (lf 130852890460196) (lf 2617368583)) (node (lf 1071961176731410574) (lf 1080959577409585198) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430134419) (lf 8412724199592309817390) (lf 14430134419) (lf 14430134419)) (node (lf 8855513644349823500462) (lf 990868890009813004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190661) (lf 3318163) (lf 129754184122416) (lf 99516071190661)) (node (lf 319511) (lf 1135014321366990912) (lf 319511) (lf 319511)) (node (lf 1117015867253227672) (lf 1112473779751305228) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114405) (lf 90169483231246) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218043535) (lf 878288798956634136) (lf 8707863122861712195676) (lf 122606218043535)) (node (lf 4362592303) (lf 1080989262411497539) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051153) (lf 1112510065246175268) (lf 53332690051153) (lf 53332690051153)) (node (lf 17249050861) (lf 792714903646765076) (lf 17249050861) (lf 17249050861))) (node (node (lf 31339370061861) (lf 878297596123529256) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453701) (lf 7084360464600666636328) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742819) (lf 14764703795) (lf 7315742819) (lf 7315742819)) (node (lf 141304224686273) (lf 8707755000186771390490) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1646745) (lf 3440955) (lf 1062957271447273514) (lf 1646745)) (node (lf 11216124835161333678124) (lf 1008905281906409524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 117112149942421) (lf 8855446067257749012544) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577380161132323012656) (lf 8117450174931155845132) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10268893319) (lf 3244397) (lf 1153029265336959044) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 1144024265844047944) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 806234502782550030) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 8117450176030667472910) (lf 2023655) (lf 2023655))) (node (node (lf 794689) (lf 963877532842246168) (lf 794689) (lf 794689)) (node (lf 12819226783) (lf 1135039056821846128) (lf 12819226783) (lf 12819226783)) (node (lf 1859683) (lf 2023466) (lf 1859683) (lf 1859683)) (node (lf 141304358887647) (lf 8707754996888236507156) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 90067113590792198824411146) (lf 1035920282600914984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1794255) (lf 8264925065921484406828) (lf 1794255) (lf 1794255)) (node (lf 62129722662957) (lf 5682236762817187397644) (lf 62129722662957) (lf 62129722662957)) (node (lf 3318163) (lf 140747824168986) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 7305793448880598712356) (lf 1335431)) (node (lf 130304007577765) (lf 1008900883859898412) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 9150539918246993887276) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368016167116) (lf 8707529812508821061644) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81605370723245044522893318) (lf 3244363) (lf 1153043558988234794) (lf 81605370723245044522893318)) (node (lf 16174817457) (lf 1008913531397734458) (lf 16174817457) (lf 16174817457)) (node (lf 14430134423) (lf 9372026963314640552008) (lf 14430134423) (lf 14430134423)) (node (lf 679987) (lf 8707854071681992327180) (lf 679987) (lf 679987))) (node (node (lf 120407194820755) (lf 3408249) (lf 120959567364166) (lf 120407194820755)) (node (lf 16711622809) (lf 1008923977362178134) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703500) (lf 98416223453204) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16980599019) (lf 130851414065166) (lf 16980599019) (lf 16980599019))) (node (node (lf 125905424130211) (lf 810734803673841694) (lf 125905424130211) (lf 125905424130211)) (node (lf 680003) (lf 7895981169550786134046) (lf 680003) (lf 680003)) (node (lf 13134604257418382426148) (lf 16577495108) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70927023743073) (lf 7305649328194964455450) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1155205) (lf 3195179) (lf 11006509092) (lf 1155205)) (node (lf 34637770743823) (lf 837765197531136046) (lf 34637770743823) (lf 34637770743823)) (node (lf 1513271053890756686) (lf 9150620983040286703660) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110621361578709332567834702) (lf 7305649320498383061004) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161207443) (lf 3424599) (lf 8781541988576371720240) (lf 14161207443)) (node (lf 12416622757) (lf 963877535526600768) (lf 12416622757) (lf 12416622757)) (node (lf 15101239497) (lf 9298276029010826690656) (lf 15101239497) (lf 15101239497)) (node (lf 2007157) (lf 8707529813608332689422) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 3408255) (lf 1153042459476590672) (lf 1302559)) (node (lf 12953493677) (lf 1080987065200279648) (lf 12953493677) (lf 12953493677)) (node (lf 123710025097375) (lf 10335182874) (lf 123710025097375) (lf 123710025097375)) (node (lf 14020088513050675347548) (lf 8117306064141126238228) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6912548903) (lf 1035935127282958366) (lf 6912548903) (lf 6912548903)) (node (lf 56630687899719) (lf 9372080983420424912926) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 135804450734160) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002337) (lf 8707655920994969059354) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1171591) (lf 3424565) (lf 891809487940616234) (lf 1171591)) (node (lf 26941189365801) (lf 1135002772938129454) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 9298185929530488422446) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 1071933684510441484) (lf 1974385) (lf 1974385))) (node (node (lf 954862087250813074) (lf 3375461) (lf 891820483728162884) (lf 954862087250813074)) (node (lf 1515687) (lf 963880284506996808) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 891789700019830796) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 990869989521440782) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581552459926) (lf 878296495538143256) (lf 130856648556636) (lf 999903581552459926)) (node (lf 4228341791) (lf 1135032459752079460) (lf 4228341791) (lf 4228341791)) (node (lf 6510338129) (lf 16577232932) (lf 6510338129) (lf 6510338129)) (node (lf 16980549853) (lf 8707655917696434176020) (lf 16980549853) (lf 16980549853))) (node (node (lf 1333096279248805926) (lf 878304193193394216) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1646791) (lf 8265006128515753967656) (lf 1646791) (lf 1646791)) (node (lf 7449960491) (lf 1112518865097424988) (lf 7449960491) (lf 7449960491)) (node (lf 141303956119745) (lf 10335420442) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 106507) (lf 3375425) (lf 990900775847247914) (lf 106507)) (node (lf 11879702701) (lf 1035926879670681652) (lf 11879702701) (lf 11879702701)) (node (lf 16443416773) (lf 9298185939426093072448) (lf 16443416773) (lf 16443416773)) (node (lf 141303419363505) (lf 8781532961585907662860) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429708439) (lf 3162479) (lf 8781641078763290329156) (lf 14429708439)) (node (lf 3825639449) (lf 963886881576763476) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 891811142040076302) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259515448) (lf 9445615749340171108366) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2885984291) (lf 1026927927625547800) (lf 2885984291) (lf 2885984291)) (node (lf 4362592305) (lf 1144046259834699888) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 1112496871911751728) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824383) (lf 9932767252) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 90068884532267569981440010) (lf 1116985075893731368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925315) (lf 8412553061706957799468) (lf 1925315) (lf 1925315)) (node (lf 13429734148749317144620) (lf 7231763265011608305676) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3514795) (lf 891802890870800420) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p40836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ac38582db05ba0c645348afd0f6e1e8c5418a8f0e3a1af43c386490b1547ae37886f30d4a1b5457e8a8b0f561e545418a8f06de1e1c3c4862b0c92148c53f918f037e45d48eac8c1161324344764a6d93fe29ec01383f300260eec53b8a710de6100c26a8a6d063e0eac38586d51516145c57bc50b21f52b8637986d724260b7c38549ff8de61b6c189870a91e3006c0099203004a0ad400986f324161c2c36b81b50db21b5435f86a513ce0bf415289eb0de2475457089ff162a2c143d5879503222c3458c836f0f0e18ac3248b09057206fc478886493ff279c4f586f324161c2c35f86d70daa1b6401282b5002606d457091d507e6100c28b802707761a9417e848d004627fc5af87ab0f2a2d545b1836f0f1246dc070897d23d6476c578c295072d27fe1f984030a2e12343798191243627fc2688af10f2a2bdc1b791f893ff064417e82b50046004c07089ff23d70a9437880eb019e0af479f885b0ab2201490c4ae187e6009c00983bb056a008c5808b350322486c57084d101c248544bc51d5804e0fcc00983bb056a008c8f58b01166a064490d8ae109a203848ea9215819e3d028f5d215004e0fcc00983bb0f5e47ac5af819102f247542688af124370eac81348279266209a90ac3f30806145c013801307760ad40118ab915822b1456a81910a16408c1d58ab509a203848ea80cf1e7d482e4f382b513d61234379840307f6022c044802300260b741708319063e482c26584c501c2485455c8ac112d6033c90d8ad923e62ae4560840307e6145c56a850b1f11486e246840307f61d9429285491f214856246802300260ad407082e105ba485407581791602033c36982fd054a1bc4045808905763af4799885b100a22ec8c78523029a05944da490f900a243c35052199176463a90bd1c51049485620183fb011602248ea89790f4626448f9c71d23e61e22909c57f0b9d4846499885ca41f0b8416e808b0112056a906c7290f11480675e814d1e6529d6402886705b127ae379801b002629d4385831f24021bcc53a870b063e0c6490684b913d548363798a750e16482e18f92098036004c03d4837924620da903c17112a947fe49e88e6a3d72c543d78ab895fb2a2c3d78a6894eb006c00986db15fa47ac53a4afd8026006c57e91eb897212f403d49ff93fe26328ebc02500361e1c3c4864f0c92128c8f54afd804a1b6c00986d7036a1b6436a89e708060fcc57e8b21165a06449028b1d0a2e27fe285904893d72af44ba81791639279e4ff86f3240a27bc4f389e123ae1b54385831f02f225624f3d20513de47fc4fd86f30116009400d83190e161a9435586bf0dae1b5436c86db13e6280c4f389d90f2a0a94503836f0f121e1c19885230c9e19244ee89f703a61c54377857905ee039c25189eb2343110c8d0918ea40b006c0099202a3ff006c00991ff13de480e2679201899601ea8ffc6f30f6e1eac4f08a03063247f636a870a9217243448551fb86de1c748fcd1b70f1123c68ba880111e147de58e8b39077e2b828dbc40307f6022c0448027004a006c009854b236e056a8fac6e5059947ce0ad854aa3e31c741118762a3df2b443db8b44a3db040c17b51eb83a60bda8f4c023002603728f3c13b1c214796096812f1c313de61df8f78a3c71ffc41451e18a8a05928efcb4508060fec56891bb0f5e1bd48ef5189855e46228efcb810e3a1e143c3837b0a95477615786f50e521af28edd1db031e063453d51db9446064450651d9958a063c50942cd855a0b328ebca0313c21ebc4f751d592f226343d7896aa3a742cc39a90aca3a3006c0099069822201ea80cc087203239be7379069042a393a737c209041639ba8e7c35d03de473638a8327854e0c9a8c4c729231140660438e3ba03238ec1068ffaa397022404380aea393063c0ec51c7841a176c30051c5927a22ea12bc71d0f0d095612a82eb04ad2f8e0c181d29047223c481882297c313dc0914bd7860e0c045eb45bb8dee07342c385cc8b6b16d435385ba97bf2f8c5ef879b17c1470e63e8cbd0f663302665cc8119961e5c66651c18dc616c28dfc7cd06de1e221cac395071a0bda8dec4a1079923de47b888d9236223224cc6f1093146160259184848b091416c884f124621aa1e7c3a3079d46ee5c28b450f462b428dcc94310a3243442851b781ea03cc2a58403005d46d62bf85cca36700d4107808f04ea2034496885483f302140fc483d925620f23fac08f101e1fd444683ae919f240c46748438736166401e83ae8fef1fdc42151b18bca101a8d7c8911063235c41851ad89f21af241fc92d107d46ae11d809aa32b465441f51a989fa101a417c035105e023e03f808ea34f177c11b81f88137020404d51a5862e0e5a8d1c49523431a8445e8933122122564958894a33f19942ff519d8bb617fa8cdc2d910b624f44335199907a24ac405519780b2026a8c6c37b0e3a463240ac92b102946564968816a32723ec46b8810905f065c407891b105d464628586cb0e75236e46e88daa31f110c24a518d8dea15043df8788a3171bdc0e482f6a3130dd41985187886602920d4c19f035200ba8c2c40d076d194637a86512307073c2e851818c660704121517f839217328bec4a901f213728bdc5790b3d45e617d9177854a064c15c51758af2170237ec6eb0df92e3e17d8305171d) (ReplayFast.packedGroup 6 0x276250cc0eb01d226c2508ca570f4a297a4ccc11323e629fc4cc89ef12f2287c1848a11163a2864249922f246e292c0de8b490d82124c375833f066a2da454e82a501960d748cd82ba9433287c508897913de009401180130e3a0d0c56087b3167e18543b1920b0dba29dc06d81b5166a032c0c88f24942348e45a68343243d266653f81130f4e1e6c8fd89d113322e241a18a3693a3280c1a189d09333044c3d3899902ea2632506c0eb01d22cb44f589c8933347ec08987b114fe26641a18a28933347ec38e8a7f23e6044c37d80250046004c4cc84d70dbe0d043b183430c1a036c4ae81af141a476c0658f40933347ec38e8a7f23e6006c00989eb14222664256807a94230dbc37a82ad061a475a4ccc023002603840458337068628645088999141a034428681191e5d47ee8fd811294ff044c53f921f240648ee56c87b51699480e53f91f323a2480a91ac88323bf248c49051d18226124c10087b10f6a2b344f091d115fa29a28e8c3090e3a1bd4375840307f60ab437087630bde18348ec8ac50d861c0448f87f911c2167c2bb85790d7a2b2432487870f0a0dec24d854a94ff044c53f91df23a248e41869234963b03ac0748b1d13d626d291ccb89169a1e445a44b898f4e1e6c5c45235a46a48ba91bc0890516487291ac36f2461393e045808704be07bc8318fab026a393a919c0250036192432781d2a4630a7c1cb522fa45e2cfc3d38b76a45f1e943d88b48a4572abc3d28aa694ff044c8f98201004a004c1a08337035e48ac9178a7f15fa2992917c0130046036c918879b12f248bc53b523193222a3c917c0cb031a3c9253fc6f506de1c743c3884d95fa18ac18486eb14ee1ec454186490c9e29fc51d81bf04be07bc1ae8243109a213c40287fb123a23ac916c7010d1e1702792c08b010e3cfc79281351c2548ae009802323e60d0406d895913b32764914c0cb14b5489e59f8799169948960b689b4a44705bc4d25221a3c6249a8f9d1f30225487e3cd879d158148763278254a437077c38092159072243449251f3a3ce47cc4ac817513dd47ce375830923e6482c90a8a7712f20a9436380cb057621743fc891f0e0148563da91f9068605d44ae520b86820d1450987b5143d47ce8f9834123f6480e4bc8173158147ee3da91f982ea25aa8f9d1f315fa29da8f9cafd02ea25928f3c40323cb0fcc28e51df93de1e9c50151d195fa2da653b87a715152bf618486eb054a1b1c0c689e78e020ae4478d211123d124e2498b490f522b02249c7a70f6a2b520b0c0f506f6056a089c11309260584011801308fa038a0b0c8f10226124c4f3808b0112058457e8b4502ea05ac0bb8989138a2b4407a836d02b52ca62618a2f897e01ea0b0ca8708060fcc0458089010e00940098b110a3203442b6815d138a05a456880af052628bc0d7818d1e8105760ae82ed02c129b614b868a822723c42498a8723a2044c52d80cb1312130c5a2808b010e159c8f94a5b8116021c8f391f88227279c478849323a24794089840307f6022c04480270046006c00980db098612c40858b45079a47ec2588b2909862b448f791df23762dcc32786490e3a296c5b4826514d947ee5c0854902ba46de0b589c497031bd48fd41138046004c5c080db098612c40898b450f2a1eac3d78b8516e62b4437a836f236e0e5c3c482950e520d3a8f2d1d10926008c00984c701b547464788493150e008c0098b1123a2038c068920323f147464788493150e2c448e8808b010e03448f28f3295db1b7430685b10d6a1d8a536c4c70dbe2bb43b183bf0cfa42ea4f5c37b14d922164008884892723c42498aed13d62c4420183f30116021c0118013241603742668b450a321434902520b91e2124c57689eb08060fcc90585190a3e133490a8988a4330a7c057521582e60d04568520b91e2124c57689eb1622022c043920323e647e6045808723f1480e04580870a1a2d142668989019a479e8f291e6a3f34794797449391e227ac588840307e60f548e88493168a146428691f8a3c30dbc1cb449391e2279c4f591e1131204341ea801b23a20c440138b1107f612dc59483cd0886472c2498b8108060fcc901449384ba1bc40458089004a004c37082cd0316086c1a081b315a20c0c0f08833100a22ec0b489c502ba056c29182eb05de124c90983bf16d148167f3812d1d39480e28f851123f3022c0438f8923e73f9c0988e9ca3d715fc2d851e180260f5400d810500f527ae4f58afd89862aae25f920893d723c45a289eb165212c44c48aab02f22b42555c8f113d62ca42588989168a0d045c08795170a0dbc536816f138929b6045808901fe47824f5c8f114da2dcc5a289eb0dea2e1457e91ba94db2d143d58aab23dd27ae4788b4513d629b45c28afd8f2a2aae1a08b8094db29b44c48175168929b61b7848d07f6009c00d84c7236e2bb41e6878b067e0ccc324864f145e2aac5b48a5b03de0efc84049eb891a2d141fd802700362b448dd91df0f5e19243278b8116d20f4c52d89eb1312131c576834506760efc5178aab03de42024f5c179168923c600d801311e21314264807a91e327fc47889eb091a1bcc4f3840307f6022c044920514ee29b436b870b05ba0b8418c8a6915fa1e8c8f98a8e94db27fc53b8a71091a009c011840308b61bcc202802514f629b4268896501d6)) (q (ReplayFast.packedGroup 6 0xfec0458089004a006c1cb815b052a0d3c15682f703a648cc3c587870a961ad425085ca8217042c3fdc7fb14b5263637a840307f61a94355878923ae152a4c0c7ff23cd25860de91f290cb0dd459648019002219215dc2a505751ffe3ff896092d31bd438e878492c31a4408984c3096e0444375808b0112296c282856d02ba25944ca89ad13620c24362896092cb022c04389651c3604b4798496581160224900496188861c04233895d923e20a649988b28fff1a44095808b01121fec2b6815d0986004c1f98027099a0ed425b83fb00360f3404381371c5e37dc7148e2b1c4e05241eb89a88ff7022c04388ec8d23044c00d801313321fec34887ff105225743c88a2f08060fcc58a851f16d125763ff801b002628bc58c80cd08060fcc28f8a5a92b34884083495595fa28da414c9990046004c55580dc8fff26343c889908d23044c34887ff068225944ac834312b91ffe348802300261ffc1a080da8fff2664348811306161ffc1a08829020e022c044801b0026296c2b6807b02ba12cc50c48299332022c0448087105205742b688ed826e04ac09c8e2c9053032c4cf47ff82260c2c37588290ffe249c47686c50e0123b634887fb022623b458c8799161a0224043921891db2aac4cc48258dee484a348c7fb1332044c37588ed12aa03148f484ab09021a443d9879d060e2dec4c88b3101d6041c41487ff124e1c043618aed16c51a4656c896b06161bac045808909562af40758107104a20a440287ff1176249c3808691092a148c297815d13492556476801b002625544b58a5b019a28bc55c49558f3a05cc4c848ed811602242b6815d11da1e744c8816d139923b6045808902ba25ac0b389a48ff7266408986f511da1c743fd89610ada2d348df895513461ecc4b449618226266447687fb12c215044c0899d13c225640118013068227624cec113133223b43fd89610a8226044ce89551347059c4b5499d933a0d041a1896512bb2bf44ae499d8036004c5178023002603741a0922916d229c24c0c37d0f6625544b4c16d1309258638e86f5237e1e243c2835306ea0dec1bc862b12aa25a44b0896b0f6626124b4c9e10f6627ea4b0c0e906161bac04589610dba1d8c30d82a112d21ecc5538a5714520a9c0de826503de09147d5814d20c925a65498a411c9e284a4b0c6eb12d21ecc5498a4112c22b124b4c6eb154e295c5aa8961854e06f43618a9c92ab26943d989c090cf0a5c11747fb8ff62d34433896b02d22552433c16702e626923fdcb4d0e3a1cbc37a86eb0112021c1b791bf246e2cb43c385230ada14ec315864912c20c2c50c896910ce27444ee89d513ee07bc153835d03820b6443587fb109e090c4bac25d015d219e37a91bf0a7648dc1b78b2d0a461e1c324896114320c2c315886705460a945a4830d12e9219e375886714a62a940de835d1539219e37581bf0e02247440288671176239c16c85c10d36125454d835f136125d63758a3b14ca06f41ae82a7153925c649e891c92d31afc36186c70ec60d043068a7a92c31bac4ac895512c225a44ba8309037a0d7415380ef05b2219c43788050ffe247446187010d221252476c6f51332044c3758a3306de25c4596856d169a46fc3c586b70e1a18ac50892370c9223b4360899d12b225544b0898112d20c240de835d054e1c0448e880510ce239c16c85c501ce03bc1de84a912e926763758a3f132a26744de89a3140606f41ae82a7100a283447380e7143217141de84a8947f1bac0748a5f13ba28fc5528a03037a0d8c4028a0d11ce1a742e04a5f81d20c2c37582a706be28344ea89f703822a72506c30b0dd6280c402886705b206fc0de8a5294070c2c4e4c6eb14fd23b63758a03131a283452f8aaf13922db418482a706be0b64433886d100a1ff448e88ed24592846089922b15162ddc0898f9b1332006c0098a11037a099c03d91f3097e1b145c44a8b854e3e6c18486eb0112021c3d28985138203a41af8a11015e06f414982d9145221a40f787f910ea0c9a519c11314662a2c3d487a515992a2e5bb87b315a928ce4cc8113151628cc8da898d15aa05b45a689c894bf02240dd81bf037a2db452f91d98c920de412d51b5822602243d486c113c246d412e825f243a29028dac3090dd61c0449287fd10721bd48f981e1037606fc8ec8ac90c9246d28f9c3090dd6486a8edd21503bd466e486883885030224140921c951702240438297015d28ce50987a9146525c60898089010e25c45458a330f4a48645144a8b86de044c5458a109f37280c3d289fa97132c543d28b0c942302240438b89243228425c4c08905120e5c16f825095170dbc596811315160c2c3758b890cbe1e94131922b14062834153835d037a3c9616c8867100a20cc0ef4b8993322a2c9048089010e12fc057829f161a47a45b4c0cd14b52d3604580890a8205725a4c6f50046006c3c3878923ae48cc2a091ec965b022c58ec2af0e520cc2545c97106de044c4c687a5130a48dc4b0895d12b2097c14f895d12b2022c044802500260e5c186920f035e25944aa818d1d9a05047cd49719332008c00d8013067e036c545896514b6034451789709517004c011833f01b6044c58e922915161e945414b1d8026008c19f80db06de0a541cb920f2452267e0b3899e953b0b64433880514ff247438049d981b6) (q (ReplayFast.packedGroup 6 0x1e4c31a876c942305fc41748a391460fa2506c88b114d281e01b808f0876280e409887d115925c622e8516927725c449d49fb902e27de49688f48d231e3c3484995811602244ca492191061bac360892312421bfa4f7c18d1ff525e6045808906da03fc0ad496b92d625e4560496b93de481c4b549ef82f2488a4f5c4db09aa1f0c4f3c6d9050127861b787cb072d277625b855293b304ec7dd4329854e046419449d5825e27461538328939b0b8416e815a938b24f449d49c185da0e5a4dec99d011d269640b888b925a222a4cec81310fa224a4cac37704a20bc40ad4985912e246c40c498191a224ac452485f9246217a4b2c0cf057521ce49e88728e071bac38148bb86ee094242ec1351e551a460858691053a472a3ffd0c521760f5c85847f9853a02ba385c1c90b9d1a46348870b0ff22b343ff84c109862dcc4c2879d16f646340b689c08fff1c2c34887f9159a022c044885d0ada05743ff485d8e161a443fc8acd0046004c3fd80dd099e2dcc3ce8b7b231a1ffe0b489c08ff31ffc586808b0112008c009834101c62a0c06887fb0ada05744b289c08e171a4438587f90fff130c28a87fe900b0dac4de47ff8046004c1a080db0ff51fe6085870b062a1fe41b78299072d1fe6085870b0d2225541a0808b0112008c00980e30ff215b40ae87ff0f3226044b289cc8fff022c044815d16222a1c4e280d112c91fe601180130ff11ff670a812d1e551c2e385869102160fcc01380230026255456886eb0f322b6437a871d231a26943ff86a70d7e1b7c37086dd157229a41dd8ac506021c0448e8805117621743c487fd05d6173c1de8867157a12cc25b8ab512d603841d580cf1ed5219e0778443092d2176291853b132a2af23ffd18d134a2194549871d0dea1ffc16e899d0f111ffe4328a930e3a1bd420283f30116009c00987ff156a26743c487fd05ca0bac42e83b710ce2b1428a8ab902320eac7e5499d8ada26724d1c8f1057526760458087023238c409d8fe68fff13344d1470b8d22042c3d987ff0e15219e38e899d0ec51ffe37a88670ffd2676311822923e207b242ec3fb004e006c2bf92130d7a12741e647ff969a05a44e247fd8e3a1bd420283fb10b91c2e3d087b3021625545c2469182161c2c34889550ffd1a46385810b062a267436e81130ffa2dcc4e886908ffb042c18a899d0dba044c38589d10d221ff24e8c6dd068210141fd8089004e008c00d80130dea1c741b7878904ae26f432b81c90afe484c8de84a107b62e042d880db0ec21fea4dec1c5050609424cec70b133a042a4dac6730cde19a48a7499d8686004c1a08025036e0c544ce829903d926c637991fc933b10141fd82eb05e607140e4865704ae1a448fe8b730ffb2e143cf8b448e171c2c1a0834302160a6c18a802500261ff430681b7132307b4175839693130a9436389908ffb042c385829b0d151c2e4c4810b12aa1c2c3fe837b133926b6250854a933b2674560816b134926763da816913691ff6012802707e6100c202810b12aa1c2c38e86f50f0e19243c483fb133a152c24d89ad13121ff425889b10f6a25e69128978936347e456049ad8e3a1bd415686e1135a1af4306858a935b1c7437a82ad0dc21af43b1858b0a3211e40d385b4933b042c4aa870b0e3a1bd43c38865011602244f5815b05c20bc407a84d70dbe26c44ce867d0ec611f41a381e70599267608589b1004a004c0f6868b0ec218340db82c50ff526260858955011602245a2899d0e162b444d689c506f6056c07a8179131126c630a82910d1526b60858955168a26740b88ad0935311bc35e499f8dba18343b1499d8216255418a829b168a0e5c1b691b693330c548f049918dd60c044f3498d88fa14624aac6f310cf0c748fe485d8f1225a4426c3790cad1ffe3ff8b3f16e61ed456647ffa3de1ffc3d88ac08fff1ecc3da8b3e8ffb100c1f98023002614643fcc0e30ff51c2e4c891ba8d23489c3d8879b16f50a06379831d0e15044e379870a8217042c08987ff0ffa264438e86f505021ed44f087b1159a1a4420183fb07e6021c01380250036004c3fc8a69055a1b84188920b068a474428c846f08fa12c426386bd059a2af41e68ab5036615fc56483bf1eea04dc74347f986121bac04382a50d8e2bf43808a13123e18543fc885d0572062c43347fd82260a043cd87b102161ffc3fe89fb16f61bd41b7871d165a1e1c55383430682213451447fd82260a0408587ff0d221ff41a0879b140e2a3c1a1895491cf1bac362918f0e0220e64b888ba8ffb0c5c20183f30dea2e041b7871d096227ac3c38397131a146433e87628503042c3ff811305021ff4085834105011ff64f78a7706862bf450f428182261ffc4f7830902161a44375808713222b0437a871d0f662cfc4cc828111ce1c0449287fd107207640c5899d14ee2bf450f861510cd26760c5840307e61b84188899d01b2482c28c818f0ec6183459a48e786121bac34786bf0d861b143638b35160229dc30684b1098e0ab418880d9133a1d8c0c5846f03b21af4419857f100a2ce48fb88e70b850a06132826b14960a0450f499d8dc20b324ccc089037606fc0de8b3923b2292a4cac0ef231d264690f923a93032a3c0688b188927009400982cd067e06ca085c6911302044c3ff810b092648bc91c836f165a48dc37a83170806) (ReplayFast.packedGroup 6 0x1694913522989fe1af2714c75b0e923e6c71486bca44f3e6c28e85190e9226a2900c5e5043e48028a7c0510b5a453a912c40f0eaa187a48bc81110161fdc40a8916a447002404d522188160f7490fc5ad2375486e23183aca43301442d683baa4270dd4394878ca41b15fc2e6520b846a465a904c3eb07f2188a903d19903f1480e24083baa40319f431151fd88e211fc35e51fb912a0f1a8fcc0450902474204bc009012d47de00181f8a3e31ddc2a451ef902e026204fc09f232a07e28f4c6e30915479e39a866f0c0947860bf81f8a35310bc8d451d9876a475e37185b2a3a30f841da51bd80ca00ba8d3c7350cde18028c7c4b1079945f611a9175102e026a8bac83f0102176c11a886d001a07e2832c1f9108a228a5bbc8d711d12db612081f8879319742a685bd091a0f22568c42d00ce08c40524aa7830600ba519c4770d79251e22e80dc927b169c2d786bc92671b5c2bf85b292632414320492d8172048a495c42b0799248e21680670149246e05c80dc923308ec8cb41eb8baa08ec32141e583ca07ac17b4917813600240fc46ad8d5a2db23fac0370fe9245637c917c89270c34249491387364192488c43316ed219e3788866921b1bbc51948ff885246f20fbc08503ed07f604281fc91c71bbc8ba45c38dde170a2e2c6ef0b89170637785c0875b0e6c1d641ff810a07fa0fdc08503f5237604291a687630e6c1d843af87360eba24ac6f1092922d6378918e8dff1bac37f47018dd61c0224bc6f1092d1dbe376876e8ee31bb43b8476b8dda1daa3b6c6ed0ed90f261ce83c887870e741e143c7873a0f1a04ec08101390ae615282b8857b0a9415e40978102025a04fc081013d02660408098878b0e741e248b395a210544594887885e2a9a05ac88701691fc644387f090f7221c43d483b910e20ea44fc923113d20264918808900f248c403487d924622d2422c87d1089207e43e881e90db24b4436400f925a003a416c92d1059230e46e88c2916f237445b48e1921a238a425c90d10952266486889891af24cc488486f926621ba468c9331261232e49988e090eb24cc43a48499266212244dc93d1135017649e805c9193235c4a347f392361fca44bc91b112d1136495844c90d324ac43447ef92561fba463c92b11fd22be49588d08d43246435048a1922e1a8244fc9130d41227648a86a089df232c277489b918e13ba437c8c909dd1136457844c87d3227c1f4486d913a0fa2435c8a107d121a644d83e885b321bc16c482190da0b62404c86b05b1200e43482d8816b208405a405d90060172403c80700b91fc6404805c801f1fc400747f38fe6003a3f7c7ef001d46fe045808902b9465e2108081232d46ee02283b694330e8450c4a2f810e28ba509c36514251c2e37b870a84af1bd412b4551874215428c3c6f5237d2f860458be097af0c245eb412581160492090c08b0241049e04581268253022c09443d387460f4a1e5c3a30795460e0449186814b022405247858dea1e125c7c307171d0cc615783308f1b1bd43c647878dea1e1a091c08b0245116e1d2845a8127021c04943b587420ed23c5c6f50f15030e15980c28b9f1bdc2e7517f8dee460a2e8c6f70ba1172e37b85caa2f31b448bc4a7f8dee45fa2e6c6f70b990f461d183d0879b0e8c1e6458b874e162a1ddc3a107750ee61d083b8876f0e841db418985620622254c6f909511ace3598a7ea30b1f3c4aa410b8f1e042a481c3a12309235648188d4a36f10ac2034f9b89ea3e6a55cc409157126b621489aca36b1cbc28d490591ae24128a7c409074211e41dd51298ece190a88dc04508120e8423c83e10769419601b82150b321fd27fdc06100c60bda0dcc8f70bfd06c60dc801703613eae0a782f69f3713cc35e4ad195a2107420f914490e30b6444388709e632504727d1df0df92036496880c9c530e942034df788ba1372549c08b15252e265618adb0f362b4a5c2c7270f112e065f98bef0f362fd25bdcf9308c644225bbc779049e19625b9c9d3142a09945054b6d8d6a17b42e7865c91d7248c475485990fa21625b4c44f0d7926362b6898c922324443504b4d808e02e40714b49803e06ca5a2c01f035d2cfe397851c967313c428e4b31919a229a47ac8f5125a229a596c45d0a3d2c6689284251e052c5637486bc917f248c45f4b11838a094a557c777155d2c362b9851c9603101c576c5ed0bd61af2555c08915552b661d0804507c20eda56ac2c305ed2b46459911b08464452459c419082e44a2413c82711652b36015840695931ddc32c4ac1874e1af255ec83d11e5204e43e8812957311e428c482b920620aa55ac85504ed233649688cc955f15c42a74aab80be0292553c4f10eee15bc2a74aa5811602e45f04a9b870a09da549c0b909fa048a547c857115528ee1f28a3a95171be437a8552950f0fbc1f58a838df21bd42a44a7f85ce1aec2e64a77840a4252538c47d0a3529a633f865894cb011403d4a5f8e8e1d4c35e4a5b80ca0f741e74a5784a2197251dca3b011d294e24080dc9497120405c804f01b929061f683f3147f0acc158802e9477464c300485791ae215a51bc023002a104c0494a33837e45d247dc8d711f528be20680928aa301441dc454d8aa20fdc2a64a298c9a191c2034a1f8dea0dd490647898dea1e2250cc04507c20ee2509c70f0dda)))) (q (q (ReplayFast.packedGroup 6 0x166475553998ea21b8c28d5397938a1bb41b293370d3229d29cac70f26561cec9c9c8d1127d4e4640a938f883602729c6c41b08794e2e506843ca71300ec1d65387887a00ec9a653858d8e4aba484d1df12114e0e439892ea70300dc4de83aca6ff105421e537d88020fdc9bdc6f70dea194a9bcc04d01b51fd61cd87f4934b26948cb53779f7a19c47ef53759ff601ea9b9c5d5083221a29b8c671087d29a63bb8a68a6df04fc2468536a6db084c3328600a6d704fc2a552a3a6ae0f5c453888b2435214e951885320914a8e1f783eb027204ec0978f411c8e3e94209840d125a4154813903f027e0e6c2b29005010a176c951905109c2105c9b488a711a64be49ab853307aa40cc246806507994a8e96c8ed708364a8c8dac3d723694da6270841710d94d9e80292bf810a4afa951c85320924a8c9acc12f1f494a8e429904925f2229c445921b1e82229440a92d91dae4d6402c91b591fe40ca538c13b2091214e2078411081240fc82a8e47204e29c482c866d236a4a8c81f840f20aa29c482c866d0812409c2088e47006e0f5c81988ff20a2157421f8853114d4a8e81f83ed0836105c20a8ed720a240cc03392a3207e103c82a8a7120b219b42049027082246d47234a718822391c1f785730eb229c49a4c1371e8146d69a491b4a6cb12bc1e65363901e203444688a7075a10ec22e85550a35148602c83c68a37146c1f7852090a720349a4808e812f081c11a827710aa214c41f8815012e4ada9b0c23520094d7e3b38534a6bb01641e2535b940610fa9acc09924c204fc5499050a6af0f5c97c5355821e0b0406d5353840a07da9a8c811103a023c0008098a69f176c0fe51b5806e023c40688a7101e22341f783ad088210f422e8555236a28ea9a6ca0d07594d2e008801d09ee049c049833d0a394d261069004913b466c44e534787be01ec25e83cca68b06fc0ee534393fe06ba314c6c30df9188631083f10c514d0632581cf0b994cfe29d9186a67b07140f6533b89fa0492390c02f147e072c17b471f8e3e1c842035269809e0f6c93453398142058a99bc3650ed94cd6008801f036d4cce1eb843aa6631b1c380532f8e362742996c6cb0a221cea995c70f0ed94ca6365830512c9095e3de83790c9e095a993c6c50f3a4c2a992c3e5115210f2991c41b087a4bf404d53218bca189298fc71d0f114c76040814d09da4b6c04c531b89e210bc2035319806a4c5e10a808ea5574aac49a52f58ae64bd259fc4df167d4c5647588bf0b821a6c24a5313830207040fc5311a3362182950d2a112594c3e2008622a61b13dc28c530b8dfe4c2691a8386a60f15bc8f85305808e024a519c46f08f648ea244c48914654c0e191930189ee049a8f8c42f23e14ac641f880d00fe176c106886d011e137c00192b1024d047641f880d00fe176c106886d011e047400181fca5ff05fc00752fd903e22b28f7c8691149087610e8092816702cc8f752fb8282026297cc565087531be39a8c6ea5ef1ddc2a64a118412284297ac7550a2d49c62d69270832f05fc0cb52f3912e22a2978ca03011d4bbe273886ca5db00cc04752eba4861af2974c81510a54b9e212814901394b9611a8815107a46ac971c009256d2c061d18b00a5c3007403d52df89fa058a96ec5e50cb14b6e40f88a2a5b3054c54952d787ee028c4964931926221aa96ad2330a654b4e8d78196a5a30d741225237883e48da967c57f0d794b3627d84f90b454b2e2ed82070bfe23ec43552c990e224a2963c03d0b320ec2962c5db10d14b0e02c842101314b0625283cc931b13c44c652bf8bb621b295ec48125294aee299848d07992c062158b00a57308ec04e52b78bb6081c0fc52b5846a4ace2ed81f8a5630c8c0fe48ff80ca0e8c1ef88fea357109c8d552af86021bfa956c241232d4aae41b81dea5530bc412952a78b0a0f4a952c51d0a321b7c38f86bc86eb1ca41ba8786a5470f5447f52a186e6049a90dc03b24354a7e4688738a53b140427f85a2a53717ac8fe45a38b4616a435e529996da46548cb529788f24a561ed83b4a3df020c1ce80590282003c8f75293839a161c0c452918b32467a947c56d0a2d467e2ea919ea51b045408682f6a51716ac91d528989da108c434528787562b1a942c24d049e0bda941c4752475055e0ab815905ed4a0605c8126a4ff0684017527d93a221ec350527b8ae6145a93cc24f155549de2ef81f8a4a3102c928527580a20fbc28084ff127a0eea7d5c1511f5549ce23388b7114149c610f81b0a4df48ec203526d888612542338829117949ae0279269881612041da447788ee24f2933d1950139492e1d1924aa0d301048345265808601ec0f380aea4c701ac17b5261884a052404c525f81724976020925b88fa496608880dca4af126c22d525588f20ed23adc40f0eb6121c28f52538bca46a604591a8a4a316b4900524f8ab2144a926c41304560124049524b8bca46da924c20f011d491e91f9196a48b022c05c80db033b0674017524381b61b9c06e5241811e26764ce83aea47f205c91ec80d011d48ee2f485e70d79034e01480b1035e0ad40695239878e08c42de865696db177c0bf8b6ca46f177c436523390da234a917c3a10816101a916c49d08b5294e0278a52a43f102c90f522b805206ca072c3c7130a465a06fc0e5002a037a913c40f0b56) (q (ReplayFast.packedGroup 6 0x15c444091bf1372254c43f89c50eda51ac315852f04aa2c8412e84ab096a2c149938b5a92a7006c440878f010e02244b5435396c601f4562835b00361e3c043808906a622044a9896b92ea0e1a4a9c01b0f1e220c43f91df138a284c5aa87db28fe2d6a440c307060a2d6c267897c86a72cd41a9807d158a05e43f9c07512f90fee00d807d0e5e1f9c59a8b63158a0d6c3c783fb160a0e1c5b1870f00361e3c44088d123210fee20183fb095e13243f9435380fa100c1fd83530d821b2c5ad8b05095e132426087f38a9225aa1a9c9f300fa2b14132830306a62d6c5b1835b0e1e006c3c7838710fe22044e288d114261cec5aa850f0fb62cd21a9cb6300fa2b141ad801b0f1e4c2a03ec01b0726472a00dc4050026006c1fd8023011201f4085869116be0d4c5b187970f221e545628b5b166a201418a89ff099e132c26084b5149e29ec089897d15ca2c140708b21079a1a9c067870b16a2197431d8f7886a701f40858353062a0dbc1cb807d02160a641a9c86500fa1a445af810b158a1eb43d48b5516b6472c4ff829106910ade0b489b880fb472c1a98a23043601f2064c17912f901f61a98a2300fa0a4c562407d80fa0d541ad947680fb032403e8a7b214a0d4c5119479110223441a2833916be2a84192811913724cb45828173241e5202064c07d214a0d4c511808b010e3ea471b8223006a05fc7fc81991062204498b407d86fa097485283531446254c045808700fa022415282fb070e220c43f885f10e60adc6a38fa91c6e3b2c111803502fe01547fc85db0fe62d7c301833d11e62a843f789d101921a3415d47f3856a1cbc366834b05760c8c06487f2856f097417d83871106477c42f8087025a393415b82bb255e03440658b5b160a13244be42b7856a021c00980230d8e1b4c15b8b5b160a388ca42c4c901b5402e439885a86a74294100840507e6022c043900b0c4e5214a439489149e07bc550833b0e460cc453d833705ba0d4c56289b105f62d6ca32c3870d8e5192a44d00b07e610141008623010e5214a43828d21b5521e10282031c995216100840507e6402c3138623010e009400981b703660cec55081ef149e0a1c86d82051d5d402e100808b010e00940099485201606dca438eb31ff20b140988f98a90f00940098201036e06cc10390db290e2d7c19d8aa103de0a1452754878bf20a745aa54858412082c759500b810e416c805820d1c9926564ca89b8a9070dc4128548181ee25f2a3fc6c10dfd51f60de81d8a8f71b3415d547984ba0a3c1c3830313e551de550886516c551d636382b8a8e73f6c0988f7ca8e32714995546f8e2a2742a36c3790f1551ae3cb94698e1e1dbaa33c3710661519691a92aea8c71bfc39d946191a2247a933c42724ce2db2a12c4272849517e506843ea8bb147ca2dc58d08ba0ec2a2cc7590a39096e178825aa8af1c6c3b753b38cfa4ecaa2ac30f0dca069c166405580aa015c404496ba37e25aa91cc4212471514e1148626a8a30d1428f544f91ea1802a26c9c51065512e3b08624a827504c29948d9903e2362a24c1c903d9496e02092e124b5511e04e92e904ed51165478276a887010c15f81e9035d51062aa854ea87f09d41818276a87b05fc46e5249806a4922a14c751285150ee3af86bca873019c0175437894a172417b5435846a5034a19d2e904e950ae024942aa8631af457683a7263550be2b2843ea85b0ffc32e542b844e024aa14c7450d79509e11a9076a813019c4559409120a0f9c31f5425a83e026a9f0c4a127c1508e1ff802ea3df47bc21c47f38fe621040fe542180aa051404c4b4980222d22a0fc81d120a190aa0ec01f0b760f3aa0dc64128332114483541780ca0f3aa0ac57f0b95504e46c881f0131504616281aea81f078c0c181aea81b08d404d540b8b56169435e5409885a22ac4528905115e14d4298813f091a02941e982310b7a1912a03c557280b105c21f530f87de4c3a1dcc04507710af618082bca8070a9c1af8870a80315e42e153ff8866019c2e383cea7fb1064331843e959b022c280832d15994fee210935ca7f3081404753f792821dba91cc059102a225491c809aa7eb06cc0d88185058e1af28e8c03f081a47429f9c2070ce2176c21f93f191ea17fa9b5c03707594aee27088af102a156c930814900a64aea9aec895102a01649ae8099091a4daa989d31311c5182620784010c12147a9f7c213011d28ee1098a3aa7db1d5c31052f5881e4bd29f5c0ef116911b628586cb08d9498e387876a80d301a493153e9881a0ed29f3c9290e014f968a493e387ae44aa9f0c4f1085215221ddc04b07754f7e08884dca7bb245426953db8052005c07053d983b2485438053d78886119a8dbc3a3236d4f5603393d3885a0f32566cacd024d4f4620c866b08794f3e47882bca79b4bcc21e53cb923a1bfa9e4c04d01c200a40da53c7881201141dd53c588424d729e1c41b08754f063b0875f0b614efe36286fea77b145436f8762a77715049dcc37b0f154ede76b8efb0b323c729dac41101254ece10f9320a597021496553b18a4e49b29cfcdc707ae36ca07bc0d9273d03ce07b80f3005d4ebe01b808ea75b106c04d53ab8eb2146a9d4c8a508794e9e2cc8e7aa74b19ec99053a381fa00ba9d0c40107ee1bdc37a865ca73f1b9c166539d9efe0f5c7ba539b9c8e) (ReplayFast.packedGroup 6 0x197c21f8dc08d3308046b58d2f006e0e6c03f82a90556023c40587ef00a613dc5aa851d08ba4e041ea83d71aca12ac9e9469380ba088c6c3405d80ba504229cc55512e10b4e05c804d058a038a167c5012451046e200851c80bb0b3c6898dc10ec2103c282858d1a06046c34f82d305560b4434982a9006e0e6c03f85390fe21a64405880f0fde22341d883af07ae017469f88b10262119a34cc0370d311fc62c68761081e00dc5aa845d0762224c4098699a7f235d229ccd3316aa11f468b42cf9a7a344ca35858d1a06046c34f82d305561a6416882cf054e0aa401b839b00fe3614a4788111016203c3fb88af0fde223402983af07ae201c3f88941118a125c6ba8205233223740fb83e507ce37bc1188433014a04fc0a98de50a6614e42ae876ca91f00dc9fc813b1add361609d8d84a80b157ca02548d875a283650684409a27340c947840f0ec2189c2e98d131a664664697c12d1a5d34ce0968d329a271d842078b5508fa345c8cc81371a25466615382a9006e08148cc93f89a2f04dc68b548b87de100431348ad914e501a422c8451159522600c802d035d521e21880a4a9030afc0d8547f8d4a1ad42db547988de147aa3bc6f901fe0bda69ec13b025a34f2a3ac8c7114944a62119128a8d704ec6dd54578dba16da681c11b0156340aa25c03707ae4aec9bf5413875e283421d54118236340aa07c2c5036118e61f2863892d700f44b5531d884a4c72059c421016549160269244a2eb081c8ba43fb92d20fea15bc6d3056d09863648260a4cf0904933534b88224d2a9abc41526ad4d1e0329346a46f021491b41eb8cca07aa43fc30110fd4fa63649176a6a71e94a3f53398d861c02998c04126a94cbe18e933c889b0ddc99c40b5855602d21cfc39f08994c9e1809474a62f010ca07530d86b651aa290c4210a414af61b09456857b1b1c15e529586024cc292bc361265d406627c9256931b10444c6404f809e4af20dcc1b9075d37f62089304965b1044a1548df80964fa21ddc40d077503de18880f691371b5c140469d87f2189208dc11b1aea37f46c3411b854e0aa4111928f081e1d8494a85d3080217946f7811b0c42163434e90191ae91a7601b8841111a2cb208dd2950bca37bc21384010ba61d8420785ef027600dc1cd80810d3e1a64349869d054e0aa432f8d75048207fc42087f7107e2234408881d10d62404047809d0c86082408d852d0a3e226c22e88df0b3e0ec294ac761081e088c01b839b01020a9c15486270c4a163433e8def084e35d412085df03fe21043fb888d103a21ac1d8809d02364a520fec5df03f94c2e2aa851c965b2cb41d852e3a57610f2969c40f289546668cc81fca57728341d752af84820524933529781ea058a94ac45d16aa34fa948c72f0a3d37f601b8dfd23324fe2947c13b1bad49ce1868396a4b71d845aa52198cca1902901c4e10a6546fe31a85348c7313842ab862f0c72501c4c08534a03309040ff4ff98ab24d7a7d4c6e50b61213642686529ef301041d1808b017250740174a7f8afe29fa765c3df20d1393e02694109c9b158c21f4dfd854e0aa411a9352945f012c5174d4787ba46ea5b1c21125212d7e207876116aa057c5adc4f1251d2d5627b851e96a34a3403d4b358222496a2f8c5f110d12c862148406960b0f5c4214ae5914a2054453883f046a4b8ca064ad581aa00ba21dc4170aae10ea4a9c41712a5124e2498ad4958b243c497873a95830e94560471788861c5c9394aa78456189a550c3e3087529ee20c86630879293e1ce84e1083a21a2511c5410f11284e027920293e7109495d49b9881648624cac045252925f6204929692eb1044986496ba5a60eba4a9c55f08752486025847927d122060a484250ab61384a09465b88364be232ac65b07f2195243fd47511e24e12432c41301251fce05c812089270e8c0358aa687670ecc2d8840f09150fee3c58a1f06de0d321a9c7150e750c1629393ea856f034428693d68523070431988e284c317ec39c425b8dce036424941658d86032618486fe80fb0c2c9df401b86121c0a009c0c916be006c3c7807d158a004c5b188650f762a845ad8305060e220c8ef87028027006c0648b5f0e8e01f4562808b00262a841988373056d004e03e8ac506b6006c3c7808b01120c1438d887f10e6271499794570eda148c3158013149e050c4dc837704b60592009c71b00361e3c03e8ac506b60c1443f89c50eda21cc193888323be004c0648b5f0c6a07bc5aa8a230f9e0a441a28b5b14f62f5c36386fe802703245af801b0eb201f4562878f010e02240098aa106aa0c1443f8873138a09845b1871b265e0c9c3b6862b04aa293c12082371bfa04d4775426180fa2b140098aa1060a220c8ef80c916be006c3c787bb16b60c1c381401381922d7c00d808b004a004c19e833b0e460cc451181b70eae0dc480c8261149d0c161aa895302ee2cd2064c01b0f1e0c140648ac50f8e2d6c36083531c9e24d21a9c3050036032456287c716b61b043e68b3510ca2a8438a878f02c3143c39d40c986a62cd40648353166a0c14045808902e205844dc4353860a2194550835500361e3c3e2888112a624845ad430580fa2b141a98303060a1fcc4f9435392d62cd41a98a4f00fa2b141fd825d02e226524b5c353149e2d8c03e8ac506b61c3c00d878f0112))) (q (ReplayFast.packedGroup 6 0x548e2ea8640aa43123409f9202aa3f08dc2ef817f20c910ee453843aaa3b21b448052c5810a4b12a8dd2bf1cb5546647a8604aa2f0ebc47b8602aa2b44e409c8f7eaa27175420f886ca347118422f91a2aa23080c847550f86de1e2a80cc473203152de23e94b689270134249550da716210a948c41109ee4a44049550b882e434aa18c7450ea250c2989c8b523aa4c4aa84c5172a0f12bc3f1501981764062a82c4e126cd540e1a280dea52308049488600aa0304e47a654ff891a527aa7ec5db040e1802a7dc49b23e153e609c915ca9ef0e143b387b8a9eb175430054f38822147aa78c16529df2c2449253258ce24c92462c083118927268ff89c88a57029c295490f921e2472295ccf1014e14aaa76c665229553ae2cc94b0a9d3020c2769233293d14ae2958e92a9cf529421c52a985da4aa2a72c83d256d538e35c85b0a9c3485437f41b9807a166410881b8a9bf48540ee54dd855a0ac40da54db8b32405a835c5db0baa41aaa6cc5652195535e2b291548a57029c29540b78082042405b80dca9ab19cc54d410f821e0b0406f43c580020f12295c52b1d55534e0f481e305ed53461008e4ea99f176c44954cd890e1af28fdc2c5036934be46188b4916329d441981dc8a5714ac736489d914a00048fd452b913a14ac69786711c8e3a1c4218415111a22a434c452b913a3a1c20a86710d32229444a88ab114e34bca658ceb19de062c72d8905111620fc4fb839b010a176c8ce886d0c0222c411b94b311ba190c004852b0789532e1038e5aa993176c72d48b18e26081c2c7859511620eb400083c5078e11245bb931291631c4c1038509088a235c44f890f11d221dc458931308ce0f1c00492b7269e08cca63c12b13a12276053889ca98b176c10591e0a91f082c8335325908600f42cc8211111a4c940dc489d913a523c723489d814e2272a61c66321b1530633690daa97f19ac8b7489d913a39b272ec37104a5227644e842d00be34bc1ef88ff079a0f3c753848d0b7a105c2af89531156229448288af293e38cc8c58eb10cd63974a35c5df28d5462e216805f07be0f3c2e483cd094a0e8c944804324f201ec0f4918b1f5652b2a5ec5450fcd0b0e02181e9058552ee09f8ad0a97300a40d754b7858a037aa56c24f1245124e0448aa50172038c0a781510925227644e88ab29592276a5b8e5b07be10b402f83cf0b7a23fc6778ceb1d4a227475654b79cb610b402f83df079e172442b88fb07464a2402188ff0ce20e6c04285db040e46743008cef19d63a94a5685950b1e105c45388a5112621a49b48e3109d213ac93c890f00f624bc0ea827b070a1cea8adc42d22b552c610888fb0bb652c48ce54b5a07e2d8c8a5519d840e4672a59c6650baa241442b88fb040e08dc30086430c8209d413b943f261a51349a254b18fee20c40cb826723c152be1eb8e86a95b39b447f94ab8ce250147525451846e190a5a6cb4d082213dca288dfc82b3093c0ac9182a953093c126928ca94308442ed94a0a94f15cc9d54ac58b2a2b12273c08309ce50bca52d3731149528e2b6841109e21462a20c5d5114e24049fe86430eca5102a50d4a1292149e608a928d1f5649e2161c2c3035d241e11b8207120d528655e91e0a93f050c2768532a93b27dc42a480390ea200aa4dc0b926f1526627b8124a92712ac28f52d589c2156c96a49318ae64f4a449c0831125241e6998abd16c5227611b8207010a1754332839b084624c432084e909d6240448389f7107e21645b185ff11ba50fc13a85950b1e060444e81dca923166410885fea8d708dc3204d2f9a5e10b4a354d2f9a5e51aea3583d7014e3a1a697cd2f28d6523e0c580a71cb639b4755939b11fe082ca494d2fa91e0f5403383cf0b7a0f341cd80a728d6396c7368eab19de33ac47f80850ce2081c2ed8ea5280a524420b855f114e229431585c710d24fcc9b488af09d213ac1d585950b1e3a7446b893f292e4d043458d2f0f1e15cc99b8bf6a92f30b42558c1ca92b0e1413d54938ce2176c75293f1a7e25012a48ce931d5a396c7368eab11fe199420c82370bbe3a9432094752809523e100806707aa0f341cd80a7045e010ca358e5b1cda3aac6778ceb11fe021433885db1d4a105c2af940527e6229c45585950b1e27dc9b4886d10ae180427484eb11ae227c41a89350e761e3c1c2868b04f609dc0ea81bd03ba01ec9a38309096e32e2a35c0a71d251d7e9e985190ebe3e6aa08d3d30ea23e6a9e9c51d0a3611ec7cd528f89ee4a02944c08900be010c51f4f2f826e04b409d8f2ea4ff06b493f522b802a48aa93bc2ad056206da00ec15323060074094519987de1004312515b8dee1be403383d28c13103c31086090c4d370684082092065361e20c841722b136161eb911e9aeb088c3b086209ad74bc421e4d658a82151426b411b881e1d8408d8d3c9a7f1bdc1e94d3d84464b4a699c17f24ed34be03383cd26de248a68bc40f0c3e100428b469d87d61a72689d2bb12a5340e846914b1fbe177c9444971a07e082484648c5882e224e2768868900f0ab4157834e8fe30acc15781268d3f157c2b4915a80bb0174a08469987ae10f2349c3d726fd017602e928f081e1d8434c86932332174c1f2869f025a34fa34fc05d040200dc047880d114e203c4468761081e13dc5aa851d08ba15541d8858d0c3e) (q (ReplayFast.packedGroup 6 0x35aa911c20d042a40128fdcebd027a3c4a8cfc42b0fda1fa4384877900d20f34a1b83cea3171d643f44fbf8baa198c3004fab8baa198c2ff4d03884e090448bc917011d30261678128971b106c5bbc08f1022202c3fb881524464aca568c71916ed2a6e9a6843c8be301fc20d85f1271926a623d89a894771bb4377863e933b13dc28e46b3858a526a069c01501a514ae33184192715110633184191ad510d62c6899c803b13f400e414f886a053c862424d9efe04c47ef414f8a56053c1ef88ff086a09347df803722924fbc40888fb296a53b401b93ef1022215c109842d00be0f3c359915b008601ec0ea81e303d209d4568803727de202c03f839b1f56340c8a0424d8a5610d47df852b088210d40a7824d24f20ea42da821307be10b402f83cf0b92023451d83df045e2e3454d81ed062a05cc6044a9ba0d23dfa51dc1370a5509368ad918b18e507ee1d38185005d05ee2b0838502f5053e220824d029e044429584351ef1053e291852b006e4fbc40888fb1016084c21a807f073607ec8a594b51166445c6e38dc30baa467c527889322723f7c0a78aa51ef1053e02f814f02a2534c54d41fb8a5600dc9f788110fee202c109805f086a01fc1cd8a3b23f6460c88b8231083a42342ed81fb112621a41918fdf09be049251dc52b006e4fbc4088435147549e62cc903ea3f700dc9f7880f111a202c02f839b008647ec1d783d500f6078c0f49279222e423420e94cea4f3370c6e38fab1fbd47ee01b93ef1016017c1cd91171b8e370c20e8a9b03c607a47d58fdf112637de2ed908c95371634021803727de203c446807b07aa4dac22e81371efe0b149e445bf8cde2a6a126c52b088210d46fb91171b8e45046e18431155608c42df914b049e093494691fa8b7f00dc9f78811120a215c47d82130baa199420f8b630c864db4a1f82770c8209d498685bf289a07728fdc2310a5600dc9f7880f111a20443fb88570426017c21a824f211a531495b903f02fa010c93c807b07aa0ebc2c691fb1ef149e66e18dc703aa534c13a84a30cde45342b892f69f7f04447bcc1371efd37de29584352282054c639c12d1fbd28ee81f94eb211911068a484358a56110421a8c7307aa28ec86b8df7085a017c20b83cd091a0e6c86c85d50abe04dca748f5d1ef23ef26fbc8ff21a531ce21a844107aa14ac86b8a3b247a23fc86984171b1210cc02f83cf0b920f34246915b006e157c047880b101e2034457888d114e527ca028fbd0cbe530409d918b24f231cc86694db0ae637dc1d84a3b886a11041eb90ba886b3efc22083d5147619c447f9165086a10dc339865f0a5600dc97894bea9531b742dc52f1885a017c1e6849d091a0f3c8ad93ff22e217246f58c7325e2202c457949f1fe649e4a548573296704ec8ae54a99bd6137409d915d08f61af43b987450fc54bc69fc90a09f7f28ec3388fbe86430afc190501b8832548a51dc52b1476406c97888ff006e4fbc40688a710225014828859929624272978c52b006e28ec9f7880d114e501480d818b11fe20449789167083252cc84e52f18a5600dc51d93ef101a229ca02901b11fe456c8c5812d1fd9407608894b6a03714ac01b8a3b27de204422083d7203640cc2cc94b12101406e1eb803727de20344539405224a10c46d98db100be204442b821307aa010c80d8aab0462407413a841903aa44b4a54807aa03b229c1eb843f285e15a46c2912f09e2221ca20912ca037054c80ac12d1fa93efe9f18440947711041eb852b006e28ec047880d114e44ac47f940522c93d3e978937e98e71274252842d00ce12e43848705079e2bb42e4891105ed2ece7c981311fe52e4618682f69477081485044418a563d3c2208fbf1476530c2958f4f088200dc47f8fbf1476244c1ef842d00be0f3c2de807f07362e4480d9015083217542af8953291a5024453845d0ece4da480e94a720252e462958f4f088223fc7df8a3b085a0f7c02f83cd094a456c1d192890d0a50745c888a7087a254c20c90d4947710b41ef805f079a123447f915b07362ecc8c58a3b26ee419c86985db082e157ca744bb3922600dca6d8d13202928ee47f915b2316542c1cd843d20ce3ef408e88a688833d3c29580372a5219c410993ef2702203422e88a7087a110451d84170a161cbc2aa88ff0a3645525c8c043006e2034445808f075e08042c681b329a601d45c8817302ce31cc1b68bb2aa533d3c47f852b22ca105ca944f4f8a563d3c096813702763ef47ae925f219948f610690669f7f04b409b813b1f7e3d7c92f90ce9e9f14ac01b8f4f0ce2084c9f79381101a1174453937f087a110451d872f0a16155428d911e9e9f14ac01b923d1e9e44c4a9893d09e9f48f4295812d006e52fc7f9937f114e20344458f4f26d6010405c89478222251a91ec52b006e54ac91e8fd72a5e54c6453880d27f2420aa97c43312a6449c0a984fd155e44cc339952d8ad2110291ed52b24793d3e9fc81371e9d48f6295952d082a3fcca9484330a5648f40a984fd00ea2abc345952f1722059c5d9552d882a01e47f99529247b10cc01b815309fa2abca97937f2a5a229c803923caa5f19cc8b8552d806e512c9bf858d114e2034091808f040248aaa95c12d0a55401e1078205200d54a68509165040a157c503552780124acaa92c42311250b2e24182cb01c1) (ReplayFast.packedGroup 6 0x120446f55bfab8604b4adf55c787ae0422ae2c13f025213f46b955c3a5be3502ae0c03f237956fe0568cecab7b05fc01c80b2ab7722949fe55b387ae446c67e52df85ca0ba415782b302424b7c3f84d97855e0acc09f8141029234d4ad98d96900f1d8440355b9881e492a6ecc13b1bb156de3bb85710fd156d66c495b5015235040968cecab6b3624ad68dd9015204ec67651bd85620acc1d191bcab6713f409455b18d9a0d4aad7c22d10c956b627b87f0a3271d8411688069fa704b47e94fab842a4c648c98faaab57157c8804007800e002c9b955a981720cb409355a789e256962b68ab8ab4704e474e55a18aca567e2af8e9aa927524c28e45858b0a1732acec6e50d79566e4539404ab3304e473b5597896e146a9c6c49d271910ee436843a89df21c42775595825a3f1aac9c3f70a3d284e2d6840b14255646106808eab1f44e409d8e92ab1b17a4198538d81824e32ac5d22b024d56262a784ab0aa556063409580ab0f1a0468bc5730eaa103c68b8a330c3d56162079548ab071d845ad55818eaa1882abfce7b2afb04dc7b5557b8ad2199c21f5579828614d2abbc4fd02a6048aabac46f16a955ce39a85fcaae30cc41a6556f81724ac2ab6c8f31f5555ae2b4843eaad3199c886541b8bbe506c69955678416396aab2ce7b042a409aab1ca0f03222892ab0c19110fd557e01a80331e714bde47a8faa9a534bdc81f4d279a52349c17b555d87ae44b2295c52b1085515e1d383ed07fe1894a2b8622aab70f9c29a54afa95e3a4aaacc0ad1d39555e20c84171d51251e09d8946aaab1be426b55518ec2103caa85553806e222c304555196aa12fcaa4554f8ae61d543f453db8b6e1b9437193daaa9b0dcc19855498ec22672a1dc7550a3950de3a6943aa06b40d410a820d1ffd1a7e2b2869ea26f159c89b4dc1a6b6023a4b8c97107ae37029d5d2df024d4e36237845aa62706c49159436935b13c44d6411b88fa4eaa084c11b02123de609b813b1f11046e0848f792626046c9c655479eea23fc7c8411b8446046a9c6c109266704dc75e4609875e0eb42c6845d0c114c4e0848441026e3e4a6e3cd031f19371620a9332886b103c8cc851c821300dc0848dc7086a490402e8037011e4e04408880b101e1fdc40a8895111a0ebcaa4938d1b8a44e48468d032296553488b842100b214849e29313284249842bc9546aa9b23fc1ef842b13e645029c6c037011e203445393c30cb6447c4a9938caa9355246ba554b91de238aaa4c0370cbe19f493c914b1a064232aa3c5e3234510d608484351e263c342b28a07082e1054a9dcf1911fe3c0a21ac1091b8e3c3401b8223011e10d4a9d554584464fb2aa0c4010a3d3c6e20c8f1a9b8f04242208dc72292110401b808f2786203489588a711fe254c8b253c3806e023c407888d075e2034453880b112a20549c092792a824f0a681c5df1a05371e2208f1c954b08c48f04947825a3fa2084c109154a251c6e39535827644e26e3c40f0ec2371c6e18201025a3f7c4b884f7251e2d540f38e4f0eb60cb423a934d0b061af29c6c8ff22a9251e100811b027600dc0968fe7128e222444688151152254c9e1915502d64b0c47f911e928f02e402089470759046e01b953b0b1a0ebc44688a927864e342aa865f02352a962208aa5088208041d4952b2a69550e19d80e2a10704443595035a106082481a5541aa660c12a9fc2c51c9e00a4683c11101b52a960f395348213080401b8f0d1a0a341c77082091dae079c162934d1c9e4c5c2c680291a263c64096813b26624de47628f1302122a940aa82f6941b28341d7553b8ec2103c6ba935f23f6197c200845d26165232a9ad05527170824850535f8ec2103c3135223884e13b40a6935ea3f71d84304518b82924b0a765c0651d950c1629093c52586465c0e088e323aa0c125e1c36f0cb12e361239534888302ac22045f1824e0cf45aa4441a4460974a9d804303ce086c8c587f50b1a06cc0be8441006e023c4058895102a20443fb87f50b2a4e0484685db1a064acc989914b047a445c1ef842b17864d1c8f98c10888354ec0f3821b2446462c3fa8037011e2034453880b102a0e6c4a992792716106c2f893c30882197c26f855523f60e4c1508231171a465ca9ed09d26bb23fc84051fba2d245cc21788ff26ba44ba8c5cf0d244654ec0f387f50b1a4d348fd8037011e203445389530882542c78c8f1f1e421ddc2b7867f0726462aa9dd2232a75340e01b8d02aa7700dc489808f27023b5c81f880d08ba4e2c20d88a720b2281c97c855527564122a9cc2ad056206ba911d223041a54de09b8f4ca447488c0f382010bde0ea4a95553584920bdaa99d1970c661482989c42100b214849e292ad284249849895531827604dc79f4b91855a2e42a97c1371f2954b62b891f0aa570134162934d1c9e00a40c291c101c554a64e2876eaa470e4c150550b8cda54b26d8cdc307ae36c2a75c503080d53a60df93d986124f6280dd01b120a22ac53d54db8b32545aa67c42510d14db639a936ca983086c15054b780ca0f422fec5d50cc217f2a5ac7350bf9529637a8654a9371384289544da94a29eaa1bc33b024d005e014801701c523be69788eea7933e1409e913ea71719b493c536d8cc253d29a6c21b281d49062c69240a5ef0f5c81952f18de61bd43f552798836))))) (q (q (q (ReplayFast.packedGroup 6 0x194c4268b84a07f109c95c502787ae4daa80bc2ed04a1401e1099006a00b194c12a4fa5827a43ea4c2c98527893d0610891e69daf193c1bc87869c8f4e9c71e4b11850e2c426bccccf199633466678cd0990735e46658ccf190535e63cc87a10f26321a12cc37704b133463d68cd0999f1ecc3ce8cce99071e643c88c82999f1ea46674d5d86ee51da6acc79518f133de3c8879b18f52c36a19809a94e30a1c99e40ed81da40fa429c5012b5114fe02284851af22d52076c85301da3e9453884f71e82391c05690170a7e19c4339905520b222c63aa8b0c8a7f14fc8288f411c8e029c76b8853007e024c10080ad202e33dc6ac8d5d280a22ac4528857102a4d844584f4181da3e94538925f269129c653888531e8247e4813839b209214fc82880ad202e4c9482a8671234e566a7a0d04902723d02076c0ed025a391a076d00520aa00fc42980eca00b14fc8289057114e50143389004a0af14fc82884ed19ee214c0958f4123f2415c81351a78a7e414467b9504a0af0e6c9b35033845a28ba6cbc22d0c4914fe29f90171b2e02ac76b4d97a066412429f9017015a365a819d03f20ae46d48195057a0ae391c04a853f202e042481950578a7e401605690168d9f01148dd83b50dc616042d9453f8d9e391c29f80a71dad14fe29f9055234e415c332900525ca23cca7e872f19ee2b9492a904909e2214c81f930b087d469e802853f20aa33dc5729255209240fc33891a6a4f310bc32e86570eee1a2a92ad03f0d9e391c29f905519ee19c4a1780a724f11b3e29f905519ee214c109903f0ce24d9481380450d9e2034453843d285e0f5492a90488d9f1b3c76b853f20aa084c09692ed1f4a4b647a046cf8a7e4154109903f0ce24d94813804510a64d8436783d5076a4f9c976813b1e82121482453e78a7e4154109903f0ce24d94813885326c21b3c1ea91bb0b1a204447d919d20094d9667b8037236a35aa458d4210136027413a943f00ae051c4584b77842608d45bb536389fa2aba538ca711c8d2c8627e808b07462c8229fd363209214fc6af8e46a4df08b49da4d5f845a356e01f93b48a7f4d8c82484f110a6357c6ad8137025a3d047d2875b0ec224b4ad4808b2a922b045aa853f08ea49ba9b1d3251b2d4d663358815114a50ba992c22d10a604e404980471e814a8e22e8b5aa3e315bc27891f10eee126ca189508a4f33b5c5729004a34f13c481f8cf7087e10f42aa856920b247c42508d292067446c8134dd98eae4e926dac207046a469ca4e85be9b270e1404b4cf799ee3b5c20d903e99ef364c67b903f0832415c4298a8f204e36841ee93fe9b43351c8eb899499ef33dc6c9cd93206533de67b9051082e40fa6cbc13b1c8d33de81f885301120e8c20c905719ee41242f291a926b1364e20a903e9b1f02a40a74d898cd6106421f4d7d80be521a2c3c1cd0b0e173a6bdc141258535e605c9543251d35ce101951e9ae303a4a0193e69acf1f740894d638f5221fa6b0c2b9262207726a7c69d0cb135266a48d4f18f21e846604d4f8f3e1edc6444d498f661ec43cc8c7c9a8b013416281b68b17179c2c54d41898a4d92681c20d1a0534be6978e9d1a6304dc7c44d2f827204ec70e4d2d8e360c9a693c40f0eaa4e92557c42f155d03f622b80fd01850876024821c9a3b15cca2c4d1580de364a687c03524f104764069591000a0472685c067085a0f3a684c5bd28d534069e8866b114e35ac41f88dd8006237267fc47d01bd33f6055810899f710bc5644cf78bca4c6a67ad2fd25590ac604482b105660e8ca1c4cd38bca103c98d4a8f8156053a367d323000249e2172c095015d01be03786cf2b5a0b923c6c78d0fc5228602f91828d9f376403746bb951e5352223c5cf0cb90f8e1f1942e85cb04b46a0409f806e4d8c047406f99da57040378d89013e358c6b382e5014e33ea172c3d7082a097417382e5012a016412884471032205444b88a50a421a644a993d10b7a197c3398d731af619543bb8d7c888f0abc15984468bc30f5c9924447a4c20264ae295b4813f00fcad7809e85d31054951409f9b1201bc04f80a72b82111c6a48d4f1ac233dc1eb805905d1111e01f86bb0d560ac415682272b65027e04f82a3882600fc076c22d0125027eae0806f1b1203b46d08d8f0bb6105404f80a719f9027e101817f046a365c02c809e81db3624101817f010a0974151839b007a053c67a8cd31b6a342402c83d7241608d440b8819102a20fc445800f112e22948f083ad075e111c9e289530bc6178436788a101da34ba67ac671264a52841eb823519fd28fe11a94a085d319c411a932280df0ac41568a3f00960ba4113806f035d0ba60258a3f00be4b7c67a82e91a1e04ac6964cf5855a0acc03680da85d328fc02f92df2b8228bc11695bf1b12014c1748d01000600e468a8d1d19ea342c2ed8415046a050404f42e985ce0b9416d82e91af2349c6da8d092b7a3512680cd89147e017cae080531a02359c67f841b046a5034682d195298934066c48a3f00be340496f911b1a6134063388a3f00be014c680858d1a0a240c11a83d52645340620a867129624fcc40e88ab0aca50346804d319ae204bc69855bf840228baadad40d013205046984d019a0210f2ad9c5b1036d36266c495b52b7d3406ad98d00ab83021cae04a3f810e0e840258a3eab87) (q (ReplayFast.packedGroup 6 0x4dc7b340d7826e3e2a06ac07102760b2406a80d7011a0ccc18882ad1bba481404587f324520db40c35613951e02ba232c925123e238441485a10d361192b07c71506524e0c1a94c5b872627fa629d5ef059930fe0c780ec9833081c8384bf997f2316c2868c5497f314442878c5297df2fe4aea8c3e97d3053c8594bdd97d22f746184be98a22143c60c4be797d2143c5f34be997d214345f75229a502214c9145423840e38e25eec50d1841101620294228807100c1fe802e97ab2eac3c88ba88e430dac39046a9a3e61aa43c88bd303de2f6a354cbdd03de2f52038c33f2c1e0ccc1888071002a00a406a85730ada25c4b04812501861aa41668075036558261b68ccf01560e5a4b8c4f709e6030a038d60f096e0cfc6ad833300e225c41f781272c1125c61a0960f09860cfc6ad807116aa5822038d60f00e20dbc18887cd072e25c415681e52bae0cfc03995ef2c2501c619f960f09860d0465a831100e215cc4b8839706da0dac9e3c073276a58324b8c2c7062247ecb078341098632d49e386db05921334076856d0d7e0cfc156825d07122e447fd81e503760f3405695f32bba55f44b893e50b322f248f98c36abbb52bc73d40718682583c2619541067e0ccc18882ad2bba01c4b09c1110599401e8038c24830f0e9c1568b911ff6061c017419d87e6584a038c6b5074e1ae40219325033a01c4b09c4030a3d57767cd95dcac1f0d0428d80f7067e010cb07961183c657bab07c3410a3603dc0218b2d01b20cfc237960f08060ff427b84f5018601c4b08560f8682146c06c846f2bae03dc596833f066614741f8872d2c26583c093561380860cfc061819d2c234c94b04ccf1025a350a0cec3ed07e601c60218071033947ee19f8341291658248fd840f09861472b04c33f2c2258249025611807e2192b04c31106820ccc19f960929164a04093812506da2e4435182cd2c1f01d49155393a7261dbab06c0af00da0292902d2052c1a04ec718560d825e4812b05c0fd0186114c26949dd93ba15d2b04c075067e01ccaf780f7067e01cc8fd811110ca34bab03ce9b025a3f92b02c3ed07fe189ab01c453091558064b894ae86530d7c19455ff8a520d9ca34542d87ea50b200dd1df0035564e31a9336a9bf1e6cac95215a42a0c240de81dc97ef2e9c2948c48978f2fdc5e38c2f185606f418494df02c94f6612f93d8abf357e484b55fd89ee145aafdc55f21d9564e37e893b257932d61f59592994b3294286850f195532966528511196957e62af95b497cf2f9c2888beeabef0fac1f7854eabeb0db40af55f3abe257cc67e90f1220250e487255f39d263a94a1c8e86abe302acae78e08abdf060c0d955ed87da0ff428c53d9837a4f62aa0c3f12a8157ae29793eaabd304f47b555e7815a34baaf2c03b0165578ea5b83cd085616eaaf0c6f30dea1f8aaefc36d2ba5577622d872d0d79576e1d095d98c1a16c2aebc6f506de2e42664c79b0f4e3322aeac36b0dee073c5c855d3a756056a659ccc7198a1e5465953aba7560482ae8c5110a1e2c0aae7c1091df55736285915eab97198c8af55c98c4a16c256acad5216a198c8554ad58ce2199487a44bb89760f3c25441c781ae2b520e1c1c7038557169c18d2c84b30714050825893d727ac2a455bd8c9e094aaddc5ed080d46fe0a484e10836159440b88a711a602748df942ea47f00dc91f9260ab6b106c5729370ab6720fc95f82372b53003495b555f829240faaa4c2412849070e0e1802eaa8b160c01755438d861bfaa8fc9c50ee1541649d8770a9db1c943c24aa5954a1962a1dc4f1287553ae1629316a7bf12049ef54dd87ae11028d8c089086646c207dca1f06f605740b18b8501f6049a94fc6c7270a066e94f891e832b066c00181949d8f3fbc0a48ec6a9b700f4a6d4bbf8d4a1ad42dc4bb1977a2ec431a8bbe8b1300b40c486b90d6a1624a7554c381ea52fe2a0815ea94305240a08fec9213242437f549d8e361db2a43c6310eda19dc4858942a8b306440765457a5864bf46e2543d8bca10bc9175373a6e656eaa1cc05927e94bde97b93fca867100491c54318b323eaaa04c24f23054c162298451024d4726209822d2609242648486769cdf06446b14e3b837a097c8e44d5d838a357239ec73d0d1a1d02667c36d02c530ce1fb83f90e5930a636389a3270930967378e3a97432e7c6128ba10a5e30ca5cfcc29173e14945d54c298a4e14a46144ccb9906332c6678c84a7eb254c97e9260a7cf498497e9404a78701141ee806500f533de2cc80ec99071d94641453f8f3a33da204c4090a7d4e9e1d09456a71b19c4a7642cb809a0b2a9b5c671297d4d9e33894c2a46f0e7491b41eb884e07aa9b2c2032879162e2d2858a9acf0c646b352a181724a82696c3611a5913fe27f938ca6c300dcaaf53598d0255129a9c30926a5113607a844c9b9701bc6e543c9885e0f22832c08520c94d262119408a64b53749fa52a588024a928bec20722f94c2e3928406a5cb1dcc32952b9882a4d6448c525589fa054c5574305902a22541825219817213f409f8122a36b04fc49640e580b21ddc21786590ca608c42de80e4a34f1094040881510d2002c930518f8baa108c90c4a69885e29a282cc3d72785415e01b83d71e9d41566a383b907d6463a2c5c1850b8e162a115c22b0c4541464268250a093) (ReplayFast.packedGroup 6 0x21f444f89390aee1cfc2f7846b23ea062c0ed446b8dca0314162846b075216e25f7c5412c112f9e3658219067e0ccc5f38c0318921e4c1b093950c6a18c45f74be78f4a2f9c49a892f23be21cc4e2935317a22f043878c1d06522e625d8c65f0986086419f833306822f3c6238c21180a0c243628c3b18961e645d893ca98770d04261833f1842086462386c517c60c441b795d7072e06ec61cc25d23e530de2828511178a307c5fd93530f4a1c5448e8873138a0ca45ce8c1d184615042ba4c31a8e22472617d3530612476a60dc071022251525dec12f24ad2ec643989c517612eee2fc8c1a97630d041b0871b0652495c95e876d022e148cafa8bb1177a57543188bba983b495c95e81170a4657d260dd4610e792fe636286fc97c704442b98be31a5d2f9e3658c1a97c70c440888571067e0e4c03891cb23ea06b43728333249a28bc04980a700da0fb41f78ccf24fe0494a7180c28433044410c4ba1a39228bc2dc4b9f9fa63a125cdd5951ced21261b787888a9b472451785b4843301c43728d67067e0ccc1a0831123ea51540d684c9099e12f428d806d18b62fd42a6808d249a28bc04980a707d60fbc1f893470a9221241cb8ae106da0dac3298125043230745cd89b522c619c489f4b9b97422e6c12f8c3d185a2e7c622863b22b12e6e5cd816b17d92e8662c816b175d086618884cf099247d40c5945509a21b946b38bdd17d62f9c5d0821890931b946b386f307162e448f5900517c508661cb836b17f2097c0de90db03b620d44248217043207bc6374ba184da1ffa2a6c31100e247d426884c9099e01b462d91cb0682146c1998ba101aa15343904bf586de1f1c1cb4bd98a3634ba5d0c071062247d4a2a84d10992133c25e806d18b60d0428d86e51ace1bcc19f8333015e584c9ea85a5233227fc1c587c717222e84050812501a92e865f185cb0bca353a390c2c92b3238522a6c1ad0de60ab41d083b524ea49fc4ff83f101821f1c396893c81ab3cbc5fa8e2d02563862039ce271cee04cc70a407181aa132406a80f700e20cfc1998073071202ac0f380ad24564eac902425b80865842039c0d501b203dc03891fb067e01d425884c300e657bcaeb825b0e422f6409b8f591f16348c1098b9106da15345d08f8697b3575c7348e571d3e339c1038b9106da15345d08e9a8e43096c19f80d501b201d407b80732bde48ac038872106da2e445e3cd25027a33c2390c33302423cbc5fa425b867e035406c807501ee0c4403981b3005a05f4af795d71692096c9158077098612c40c586e700e247ec1998341145e024c053848b07d60fbcaef86b1260a0f342a9872117220e2c5ec8bc7183a04bc09c8f28983b3eec0958f58978f2f1c60e8f8b1fd24484af28f14983b30745d08f87223a3c44af28fe4983b081c7a5812b1f612f1e5e38c1d040e04e40978f26983b04e40978f34978f2e845e3812f1fdd2f1e60c8bc70aca451a60cc7350ace30c25eccc1d17b22e84881907321f2441c77c85db1b692f666128c1917b1309609781391e5530768568c1382723d4a608cefb17ff56d483a4bf787de0fac1b6836f0aa5035608880d497eb04e40978e1097e73094108942297d72fac288850d192d2fae647850f19192f2686395112081035606a8bc897b33e2c8679099040604ac825958b1fd12f2603891fb174753e47c949dd8fc21a2a232ce9f0272387a06ac073143201d406a807700e247ec19f833306822e8c5e4836d06de0dac1c5838913fe11944ee94cb1cd927764ee857488cb119465285fb0bee1a2c5ec4bc9974601cc03a807117912f6e5ed90630416404a5edc211040e400a5e4cd2f067e02b45e480ed2bde2e446c582071aed2f26108948e97470c440398a1900ea01dc038833f17462f24af3839706da0dbc69789dd81260fac1f789dd2bed2f26291833f06660d043c78393071615c45ee8beb09a61be45c895ef059a1afc5ed89e117ba2f225edc7e3219a425c87d80ed0eee241c8af4ba3862201cc50c807501aa01dc038833f06660d045ed838b17462fae37986db18a62e425d1c38b07260c440398a1900ea01dc038833f06660d046978093014e0fbc0b18125174627843f08bdd17ed2e8e5fa8beb17fe2e8c5f98c3497d72fac7f3812b1f112fd66028ba918862fce08c937697d717d42888c1c97b70c444ff8bdb015a15d45ee8e9c97b72f6c2ba8bdc97b715d41cb836f06da2fda5ecccbb02d62ef25e9ccbf0a1a32b2232c46517a62f646598c5d195231b466386cb03de57141a94bd98d822f6c5f58bd919921bf45f8d46106a52f6e36083090e02247c4688c1118ae3134664835297a732ac6628bf118be1b1460844658bf611946508bf318c232b412f83ab21591196361846517022f4c5ed8bf50dfa07bc48e88731a591196361818f06124f643808c55189e0eac2324c11837a2f5612f91f297932f245ea8c03188e312438a835306c24e4a5fbcbc917aa304460f8c2f17ee0eac87c4bd58d862f5437e870106122e043c88bd097ab247c46886c317aa30845fd8c230f220d4a5eac91d10e61b0c5ea8c13180a312c1d5925702563d9a5eac91f11a224744398c1b0f1e1e443988397180e0db41948bd498370d4c996870f180d2f2661c8c1b17fe30dc5e48c3b0fe71b2c288871506121e44a3140d580e203547bc42c9abd2))) (q (ReplayFast.packedGroup 6 0x25e03886e5067e0c44043803f012601b41f6809723ea071c5d04097867e00fc04983ed00da4ed4517808700e21b94162927f2c060b1419f803f01260ccc0368071010e0fb493f83ef00ee4ed443280a7145e034c1c58393003608642c6834106fa134c24680fd024a04fc0b188ff0a8a1f8c32f8ba3012e2f745f587ff040e540204bc1050242035c8608f0b012e4222090d0ad20e2025c77b40d787ae035a082d0b91e02025c83f40d7882a1a6445388a5111622541e283ae81a7006c10c80710dca0cfc1998311055a1fec16281ad00ee01b40698087012602b41f683ef072e49fc1b68403024a03f426940d386220a2c3fd82c51836006c038833f06660d044978389053e02ac06b812101a6041422e8822820b146c5ee8a8681a7048406b892f01560a7c1c4831105161fec16280710342306c00d86e50b1a0cfc1998341020a0ab40698cf31c461fcc09581390afe38dc75193d3275603044de40d398320d7c70b8e8f0256146c88d8e2b08ba034c73a435f8ad219b4616412181ae24bc055829f0712097419987fb06220a2c03b82c500e206b40d0818b1836006c10c86e506820ab449e845d0a36134c06a81210df24eac0608ba9172224d408f81bb0e5a0fc491d83b50e4211941af84611d1e211c751446188ba04e428884611c461aa45e9493d927a208e156807100361fec16280d71046387c66a92271a5d208e06b892f01560a7c1c4831105161fec1628c1b003601c42c6833f06660d0408282ad025604e4543911b1046489cac28cd6904739f471980d380760ec49d5882301a52a1e0d086e5055a03540908ce71d3e4eac0609199126a48ec396493d81ae24bc055829f07120974199833f0ff60c4414582c500e206840c58c1b00361b942c68341020a0d7c49e8ce51c2e1fcc09581390afe38ac74793ab018226744dec3b30a3524f64238e23025604e471b8ea32756146c23c8e810076034c41183b0908f15a43368c6b03de31621afce611caa085c2b4866d108e32ec635835f18b1035e49780ab07120ccc3fd831105160b1403881a11836006c1a082ad01ae1bd43f9857f0242146c23c92272381153601b89bd076104860d086f50fe603549d580c1175224d40b1877d11fe505206bc92f01560e24199833f0ff60c44145806d00ee0b1403881ad0342306c00d86e506820ab4090815b2bbe058c08f80c1150e24d449e872d09620fc4aa0923b15da0ed406b872117ba153409b8dc71d752a1e543851d1a5d04865d593ab030e04825d5cba901aa030c237851a9753526469749358dca0ab496787f2925f01b4188828b0ff60b1400d80710dca0ccc1a082ad072e0bbc1b6836f024224bc201c453126a030a090c1ad03420484202840323ca03525d3c03b14192e961d283a107da1474245493d9866152249ac2ef06da5264092848b0a0224f2202c1ad03421b941568404925f006c10c807709a601c48e5892e880b49fc20284030d7124be03680af2c1a248c6be83f50952115c93f47fb80e20c4408891f48fe70ab45c88ffb03a51ae63968ac0803701d400d419d853626420c3c12d026e343200dc4c3067e0d043fd801b08d60c4403887fb0fe647d419f8be3096e06b449a8d2e80371fec3f9801b030e067406bc13b0a9a083406b454d826e3d2a0cec7fb0a99061e3fd80710dca446c2d8833306221fcc5f1856d2c12526403891f509860d040d6819d0036153435c86af01862ecc0c3820d04260e2483341c78b06071a3f9c33f0682130c162801b06661fcc2a647fb82220c445f181db098601c419f8333068247d425b81ad126a24bc06a857510064cea0cec19d0ff52e761d083ed0c4a16e23f9c08d01da1fcc10a938a925f32d42b69609053e4f1a2a6c01b17c6130c038833f06660d04188854d23ea12dc0d6892f126b02b49da8093072e2fdc2ba492f9c3a34bc095856d1c625824a4c454d858a03b42a687f32ace3aaa3f9d19925024814235d54125a50d7e43991ce85170dac144839683b70dac145839680372f8c2618219067e0ccc1a0831103b6006c6218bcf188e308460286c5053e0e5c4f0836d18962ea438d89348037076c10c833f00360d7c620846b096e309a235c219067e0c445f1833318061c545cc880318922e9c1948877117e57aa1afc01b03b60cfc199831108d630045e0835f1732301a1afc7910e1e0d7a235c01b0d9614440ed833f06660c4438a87f317962e645e8879108d64cb44978873138a30725ccc29f13c11fce38a86cb0fe624d6194887723be21f618487008fe72f8c19f8311126a1fcc43e493597c60cfc188836f17de0e5c14f8ba490fb31145d5880386da48c21afc87d2659006e2618219067e0ccc5e28c1f17f60c2438a835f18461e4449a8bbd003621da1afc4c306660cfc5fd82a70432307c3758be30622575c25b8bef0376305c5ce835f065203bc401493589860ccc19f8bfb0432307c360835310fb006c49a41db97c6130c10c833f06662ec461b81db178a307c5fd93530d821e945f841db86220ccc19f821909862f8c5d88c3700e21b2c5f3836f2bae12dc1cb81bb04ba2fbc0ed87a508d64d4c1848925123e466c41488d103b20d4c0c58bfd23ea03149eb446b9782583c5cc41db97ce575c0dd86cb043201c419f833306222f346018c27054e1c543788443174e0ca443b887b106e) (q (ReplayFast.packedGroup 6 0x5b4994885b10c620048e288b709aa12d464c850b0f5e1ad2346c6d919221b6c631868d176a1b5465184cf1932142c25e8c930d7e328406893b08d1b1c1438386db18c61b6464886bf0d1a1a9c63a836d072e2fdc17e8c5c8d4f1b64648868d0daa328c36d8c630dae326c17d8823032201d45f2468d897a324c2678c990db6318c15bc863116e0ada13ec27d18a21b6c63182a50dae326c65186cb06322e4c06782ff0576216c4318801238a22dc49c86a7176a0db426a84b51932142c34686b50e7e1eac2fd8c9f15e2305226acb930d96117457a8af919261354378844301d622d424b93d70aaa2a8420e84e1189748cc29a46a7a38a1b6c63182ff054a1a9c625816f193a326425a8c930de2219c05183bd0376173a650c0e901de2e4c25e8c9284fb27fc1b58319108e1b5c13e8be505070a0c1cb427d99360dac63181d5032203b40d8827d072d323e0978352991b144447a4c7d8a1e0d4a637c6e709b931b663a81771931318620c94e686af0d5c1c34c5f831a21fa62ec29917c9316e44d862098af097ca3e4c5588f2146a629c3e114c928a603483d28ffb1b6442346478de20b6446184988c2f1c54623454785fe51ea2a1c0d1019a259a00ec29f0f960074116868a803b0dbc14f87cb072e0b7c00e80af0a86543c1298d7c8a87193c450401d866a1f2c1b7829f072e0b849078547003a574c667802b0a8628a404880ae803b151c327836f053e1f2c1cb920f05c246941a18335067e191c3c485430a82007430b8c528c9b1ff409b864c98a728a428e802b00320e8406d8c4181aa08b46c78c251ece04ac7e346d18da206446b0464d8256389a323c64d0c8e1df4629815e8a8f0dbc14f87cb072e0c648d28343067e543c3c393bb0a8e150c2a286a5005600646204c538c2e2b32627d211187b247c94a46178c2e1a2a2a3c7250e4e0dbc14f87cb072e483ca8785471879312e3778c4a989b0a7c18c89e0989707040514c49a9de1702623c7a70a1e2192621c0e92805310606d8ba509ad30f620386170d0d30ee01e8a9a986f194c0e786589867102c1da462f8b0e173c1d3802e8c5b138420d80810aca46fc9b4862f0c5a027446c8534984f38c43598e1c96ef084c11a8b770bb6000c00081f9232a5032611c235047641e25f9d00717e52fbe8038bf31d552fae5f78bea93cf13544f384da8243158c09091e6984308a43104c1f806e4fba235c76125a617242354c1d840a1fd260dc2c5002e2f3260cc41b1b81305e65c8cbb0f5231da607c3df0b8e505a606d35b2491302e20b855d180f4fbc50193708d5f11743574c05902a1754434800b23551d7e9e9875f08de50da601c0950211300637c86f707952ff609e81311fcd2fee6608cc30f5231f25fbc0d105752fbe5f78c0d0f22302a5f7c79d0f2e311a5f5cc4b181e1ea46244be78ec211aa5f1d2cd28792f7e186831503692f761ff83ed045a2f665de862497a7176c10585fe97a30e841d386a50b612f3e5de82292c092f361148d4497970c046144bc5899e01ea3a7c7430e9e2b025e0c4cb156d2ef63a5875d15812ece2708735249d2b96338841b15ca10f242cc20310b12ec61108a2e975715849114ba9806e1d84969861f0402490225dc0f9097519163b391290c8a0f9c2de8531091a52da550c6c90e2215ec35040998836026497e865a911f223c44688cf11522a842894ba187c20e8436791a89723090410592988eb710bc44494330eb5245e2ea841b041a090448b8003000208649594b818a6a08c4564c7650cb12a1e38a832891fb028490e475b87ae222444693fb08eb22a42aa8dc4817702ec02682c508ea038a2e4c4010eb64a0a035c06b0b920f3a42cc2372835001e11d867111e623f447d8007118e216445581eb04ee1e8c9fe4a3b8bca19f469e48dd840a23749fc49bd8e961af249ec42f0cf62b2249ac081299d24be28788f581a21ad2432c30b0d82518a41cc6c52bd620e437f48478632044a411c6cd05711a36346869708cd1fee29783672bd651a446189448fe71b6c18982cc820304049d140f381e6006a3c6c0eb020d1c660758443019e125c90b81068d6b1b2c15d8863100222dc49c84670d2e1cea358d4ed12d21892357c58d0a991aa62ea84271145181e12080350412245a2dfcce32b8236a2296c45d1431119626284bf0fd911866418d791915100e5ef8b810f2e1ea43d78cc0878b156c90140078832175447988c7147623f442c8815047607ac8d5809d04ee50fc1ad80070a5a015438c93f6876715e447488cb0b410d7e8ce89fb281908668ca93ac838f465c97485be835b01bc6e141a1907e4782092c41b16ed048647a9370820b08d4682920a81a715141bd80ff0f121adc25440a386c603a453a4097825e38da038c7a70e05006e19980d30726025c3fd80712396006a038c2c500560fb41fe8d1d00db049c06a401b80da1fec1628071035a068404b801b04321b941a0802f01461abc35880c3020a0ecc4ce8cf11bba04f469241058df201dc26940a38ff601c40d081ad00da00bc03b80d307160c441a0833300e2086400d8393012e1fec16281a1034e1b94156960b0182028c35a85a5126a02bc050928526761a143c640a3ac1603041c980af0d7a14040928393014604144f0872d0c0e2bb434241058fc61c9456683b317b1035e1d083a70b6d) (ReplayFast.packedGroup 6 0xfb44d881130dae187a3c0c2db0d56044a1e0c3a11b3e025c1e0878099e734b45b7478199e60e841d1865f0f0202b405595dd21e203b477d9075006a15a4687c20918311e06679865f015a0e8487880ed1cf657c4687820920e90f0611183ff07da33cc0d68bbd0c4e19f40168019074a502c0f3934307460e9c2e581ad0cbe025c016802101563494146829f03a6006401083d500f60e8c1d385cb07fe0ff41d2810d251a0cac39687650f0212a469583c11a59353e4f187a9140134b65b587a915950f061d083a32216439483a8efb0bbe0f04aa44d2b87420e8c5b78b2f077e4392692c0ab0746197c04b83a11a4a2e0c14f910b21ca41d477d8ad70bbe0164120879d284934961d183a70b96025c6928aef053e2b4c3d78797168e2e1c9dd84cd138e05b44c54d258316097404b86c10f520a7c56594e913c5343655b8aef0f522bca679c3a11b362f62673cca516fe2dd43ce8ace97532ea45bc8b750f522b3a671ccd7168e2d2c3d28b4299af335c5bc87b11705335e3d587a716e932ae5718af30f562baa652cca50f421ecc5c34ca999521e843d68b8a99532dfc3cb8b78994b2b6c3cc8ad29753203c56b87a515a5203e3d987ad17051a663d98b46812f025c65445f1840a00dc11a9246812f4534652806f07422ea47408cf30be23a8c4078e2319ae025a2f8d14d074232945d48e8107ae33cc20a806f0be20ffc1f683a7074a00ac92e94371c4632ac40b88a71b8a1a642aa865f133a4b4c71b8a8f1af6383a655c3a1194a3a0401d8cf300de222c1d6845d1a4604ac71b4ba980562ea492e914d02762ea40378de319ae04b47f54ba9874244348a683d7027632ac09b865f07fe0fb47c78ba9151e3e64084867121b532ae09d83d7006e105403783fd07da0e9c1d28a9b08ba04dc7c78d2b1955335e00c802b0222214c9218ac099470c54141480f85d23a622f8cca51d5e0ff41f6802b1a1a339c22e85f11a1a0ff40158127067a3434673845d1a4a338c651880f07ae44fc2318f84901f328c66b8a8f1a1a339c22e8d2519c608049d7880f111a00dc1ff83ed075e163430f865f20ae4f22692c3fd003200ac940833901c5348e1f683a7074a50dc5aa4d0d825a3fda673cca30402338c9d7880f111a409c8a64ce38746339c6714ced82a60fea673c3a319ce33b423e8f7a99db339c1d383a31b6e36e41ff83ed07ea04ac7ec8acd1351339e1d383a5074636dc6dc943707fa0fb428f4ce38276448a66bcca91e42080465193af1016205409692c3027e3fdc1fdc3fd07f532d665a89b702f2269a66ac66b1ad5333e40a88952a65332602c923e998f1c2c4f14cc58dc206d2652cca52299330e9438aba994b329486d83ed003208840494cb582de05b45614ca5994a097465a868a94af1bdc17782f30dea295a660d4f1121932d600c95ae994b01bc1d08019074632949378bdd239236e46d38de305d234aa652cca5196a2bac12e8cc1029e01dc4c383ed003200ac049816702e6270c56783351382577a660c3a1198132d665283a1196a330688780a71dfe0e8c1d090eb07da50ac816810520f532d612e83ed07460f5c0a791331e1250ac81c8a3f210d3296338917100de19ac5ee83ff07ea3292659c25514b132b63358698995750dc28f4ca9874644ba5ecc3ff07da088c5ec41e186120782652d37b1be5328e1d0910c994310c404484fb2b75327e8e6900b0a8d2566075830b12b21bfa4e0c2e1138132764528815271e090472b4c9b9c56385c0998e8e97fb19b433390dc8d9f0fc436743fb8056048a1d8cbfd1c3a568c5fe8e1d193616b42d293c1081e33c4676858d0b562ff41d8957528150ec66978c9d0e9617a41148e1d19e233b42078f9b25a61cb41d8812b1c6256143e49499159a0fec21980fa876317a411492d30cbe103c3a58e7b1c3a00ec95187750efa3abc7568e93076215a420c945e993b38741968c9b825638c2613c81711160ec25fed01d1d3a0ace08880c5025e309a060c2b30182502a42ecbfd10ba3d9a649cce702723352026cc37104a194a024c761009a01246974c918272387263ac4f9281531a627d940a98c742d462ecc231df9315e37984d298a3573c7774c298972116a60ac2eb0b9e21325f1cbe308160eda04bc0971d452f961d395448b9b0bac3bc85cc91d701940e885ce913f1094270917c85a315e4475889f05a2238a5ddc6c10e1e05825dac0cf0a8d1a9e3d586a68b3f0c5414d89e084c3063c2fd86c902ca249448f88e111a2167c34a8260972748d41ab4af98616032c6144af18a1e2eec0384937844e28ba413cf4b040a3d623e9ca610f5229720f0d4e103c11e3618589590e0d1d0610691f72b211c1e3628700856f110c3c6882708d109f613e82b7108d0a0e1b5828289ab1b340c682b92622315a15bc7df19320adc0ba8b92856f133c64c82b718c6006c07a816b17690ade26a8be505fa1c1c2678c99099212f46488c930da60adc15d44d589aa09f442344d58e0e1f4c65186cd0f1e09f45788c9f099e326425e84c919263244221850b08ce22dc49b87412b6217e426a8c688e0f13243834af58fa6211a578c7dd05011c1e0688c908d4f142c39e468d8f5a09c41c344d5866a305213ec6d919221b54382868d09aa09f463a44d58db6318c3468b9305fe1b6464880cf054a1b5c64d86d51946)))) (q (q (ReplayFast.packedGroup 6 0xab419d8127227e336c4c580cd1a3650da66dc6e1055a0fb41d383a1074a0c441669437285634dc68d813119b544fe1f683a100320d141628093227d45f6589801900562a2407180d122f946ae589826d074200b400c802b0ec6267c3708b5d1512038c068917d067a06dc518919583263ce28bec3a11ece0ff401581271849458e1fe83ed074200640159133168e1bd438e81ad15821b7c370851901c62c4c544850d228f03447b34fa9874e0e847d45005874e0e848025121a2421edc3d08b4ea27f3a8c5184699a27e1a645a1513f8f6e1ed45ba5133a2662d3c3ce8b46a2671ed43d18b86a2432dfc3d18b42a23b2cdc3da8b5c90c31e6c56d45a1958e062c1d3802d00320e8c53581b5264e1c2c4308acb11c215e42d05087877e2d9a81cc3a121f52c461bc864f1621409e9dd89caa00f1b942dc4fef874e0e847f750058dae16c27f7c6d70b713fae1d091089fcb0e9c1d085b09fb32dd45bf879116f13f4e3cd8b749f330ff436c8ba49a333464a1b4cc5805a006436e8cc497870dac5e14f8f8bea28927c2c3ed00320a4c0494f7b946a3de651887a51459288651089f1149a29e426a8b4a9e6b150450f44878742121a785c3a10c9a3bde00c802b01b6130c0714ea3aaca4422707c3a70746383a70fca0516c2516454648cb96b217ec5bc42c7874e0e8401680190b6a16c416381ae90bb0fb41d083a30c9a3104612942b204642b48388ef721c2041487e407390ba01ca1e0c3a107464394136910907da232c14990b1078239eca15907501da0414691c0a71df5232e1f683a10032024c243ce7b07830e846cd8d9f2afa04b409d8fcb21f6214c6918487158109b61e0826d11960dac8d28397061a0e8400c802b2b5e036cabf48cb84da0f041d08d9b1b3e2ef47858ea31196075404b83ff074e00b400c802107ea0e8c87885691e4e02941b6839705be0c342e786570cba00740d78e1f2c0a51fc2a088489e4f006478ad5af015d3c2e7858ea3012e0e848858669078241d411b868914b13c2e13683c106d6094c16f83969c3f293412f8a209b17362c70f8b4f0f222d2a70fc79b0f4e2e2a6c5cb83170e1e545a34d258dbe122a136c26d0452349446580970742367c6cd80ed177a362c5358191158e18447198ba89b170e84136822d1cf60ff40158339024e04b47e5426d9d46349446581d50782025c1d08a1504be09b45218acf035a367c5de960515ae362c56987911c3e2b6a784c3a70746192c8bf4ea387823a7e1d090b0831f558c0c6818f14f9398656b809707462ea45678ae10f562b2c56183bf096a2afa71bce3717161e8c5a54e378f5e1e5c5a74dc79b8e2e0c3da8b4a9c670ffc1f683a70742189430f82291af9387e32786889bc712fc5874cc786164ce2631cb870f2e2e0a611c09715ae2b4c3c887a715b64eec5614b0d98c62c34611824120b92c3676d82371dc9232e04b8b0d11963854663837d06320c546e1c8e51c3e2812663c0971752370c4fe89e30f5a2812472c9fd062a2b3a465c3a11b36367c5de8cc7119658144728c3d9136362a472c09707820e848588b0d11ca581417c83a7074a353c187831b1a5a0e145698a6b0d821e443d38adb15860d2450f91dd0a761b8c55f82b7157523961c28ad69197331c5868de30bde025c30888e5063a0c3c6798c3d17062d8454686c70af2232a716c7a71585371e3d487af168d34b64c587a912d930f604b8cc71bc62c3430888e5063a33cc18785ef1a4a2b1c2bc8a6b15a61b34465c59d119630f2692c3c1074242c41c2809691cb2c3417c8de30bde025c4fc8d4f13c628144fa89ff063e1ebc2bc86c913b6256c4f8859d098223944f4880112c9331e586809706320c545008e15140a1e44504801d161a0c5418683c1074242c4016801913a606bc0768c5d840641d2586c3a11b36367c5de8de307820e84858809707fe0fb45868d250c4a187c5d48cc705d6371c62e4cc787820e5a586cde31a5a38b46db8d2d1c5a0f041d090b1161a193c1d090f11b3a0e8c8728097070a15a456b8cc714862b0c0e08079156e0efc03a8abf12da12ac25a853b01a62aec5698a1f134e1b2c1858d7115292c361d08d2d1c5a43c432f8de3078242c46cd8d9f012e0084015942d14e207145869285070a15a456d8ad715861e4403a80a115a612d40814b0d84620e841d190e5082a42c46cd8d9f07fe0ff41d28efb00b22c34100960528161cb419582509c5b0f043444e278e5a502c5e74e23846e41d262ec9f9074200841fa836b06de0db44eb8a09285a029431d8c5c9a5b378c1e083a12162025c01083f5070a278c1cb89e103b60db4a1689d7014a34b26f1c3c1012e0e9c1d185bd0b961c2c2e782df05d638545028e230c92378c1cb8cc69c47025c4fe8d251c3f1e945004e158742366c6cf8bbc9c230e9c1d0802d00320e8c5b58b5d1462172c385864b140206cc52e818f04be4032707c6490b95331e1d383a3198e2b2a6f9c3a707462d4c38589f49bc728143cb8a089b8f06940f64dc3863a34926e0c6f50e3a2b02411c2fb104536de1ff83f51b6b167c18a81db0cb90ade06782b69b4f2bbc579879115f51f4e3e98a429a9f353c5024d8b874e0e840168019268635f636b85b69af30e846cd4d778742367a6b3c631221534b6885907504823bea695ca5914ba1e945304d2587fe) (q (ReplayFast.packedGroup 6 0xe9c1d086e30b6e062c0d38989151938b613685fb1706025c6e3837d17522e2c70784bf19e62c5c71680791a9d38b636281bf070a47ca2fdc26d1716025c1d383a5074638b444d86d715c230f450291dd16de17ec5bc830304e206fc55886ef096a133c1538355165e263c0758f249c5b09b45b080731c5a2d2c2658af30756130458b4e2d84da349457984d11a6f05e44c74d35951a2d840168019140a34b60da94589a4b27fc5b08073005a00641d58b170db20a040da8e1e9a372bec5b283ab163530f661e86112009346652883ab148d1ede4dd83ab135d0c461d383a315d21c2c4f2426d84da006401583110f6e27fca4247b78f6e0c42511c37b29851ea61bd8a2286230064015925884db025c3d483fd07da0c4413687b70a3e2c4c2888f888f6f025c3d487b71b8d32961d18f7307da006404995af285608847c58d8f1e963cfc7ac81051d751ebe1d58b368af32d641d58b0e84db15e4188886100e6025c00c83a304da132c3d78f891c3a1cd4ad793e484db2184136899faba23e222bcc31110c209b42bc8f888f5f025c3d78ae3099e05cc4b74579aba2144409a8b1b1e6a3cca188c57913fe025c3d4837d00e6371c6318f35133e309458980cd1a5a0c443728b5d07561334686431186220fb4166942b01a930961d083a50dce122a4cfc0971b8e0ff41f6851f0f6f130c0b9898a8af3025c3d7857904da150c267872194f2034458145798f520df46e38a890196034469684c31625150e2a18a73019625ca1e0cb0f01a22a12136c4c11f3101ce04b83a104da0f042bc87210f6e267c039886110ba44246128b8b0e6a3d9c2608d36984b025c0398c250f2e1fcc2bc80970e4201cc1e084cf10b930962bc8073133e21843db83c104da025c1d08ad714d6442439a8f67019603444b684c91575217671b8adb15ae1e545614763a2422b6c3cf8ace80e701cc2bc86f3074e0e948df40738af21b544cf87b7078209b41ff83ed07420fd43b18acd0e460d1c039822110b9267e3db8579003200ac4cf47218af227fc2bc801900561c844cfd48501c51c861e0899f0e4229ac56b8579074e0e841d288610696477436c8abb0a22451a4cfc57911af1b543c0c7811b811c862bc83fd07da006401587b711ae132428f80e30e4200643db802b0af2235c26480e307da0ff428f83a1151a2c5c0688f670a1a2d2c79a8c2491af1fcc2bc87b7003200ac06d872110c30ff41f6851d0982147a390c0970f6e0f0413683a106a21c84110838523a51fce0b9898e8f6f27fc2bc4731969605ac4e545fb8bf62de43db8b4a8bf71eb43d78b428b4350ac3f94579878209b404b83a10b4215e4398886117522e0c8848e2d11ae3ea45ae85fb14da28c246bcdc700560ff40938f0a90c315e42d08731155a218401583fd024e025c1d09163231a271c08c8d351b82267c3708d188e6315e44308731194a473415686e11b811cc604b83c1175238b4243457990c200ac1fe85a1024e0f041368097074e0e841d18ad3152a1bac1538d1b17522b5c8848e0f0d821cc439a87a719e62b0c91389a718460dec06985410c56193c55f87890fa61a940e085b1158e15e447190e5220223a424788d69a370f045698861035a37043708d24994b006401591fb23ed218601583fd0b42049c1e080970742329468d8ad3159e2b6c3c88ad71c5a44cc89f886100e544fe1e08d1b226629ac569809715b61e4456b8b89003200ac28a80e323d544ce04b83c1194a346c5678e2d15a62b6c3c88ad723f6485a716c26d07da006453680929a37025c6318d1b035a38b41d383a1074a367ca1b4e2d9c5a21848e64e2d80560ff42d08127074248748fd80729a37025c63183c1171200ac1fe85a1024e09b41f683a1003206b44cf8d19068a44fc9194d1987420e948be86df19b73bdc245499f874e0e8400c83a50056336c28a94371512038c58980d11a3516861e0826d012e00640158e2d194a2e242d08c630e460cec9de80e3239a2c4c5448b7501a234648d545a1812e0f047168b89194a09b41d0801900562b4c5678adb0f222b5c391833b277a29ac0718abb0d8e47ac068899f067a1684563919514292e268998b889c5b0f0404b83a7074a477491491db1b8e2b4c7168ad6a3b70ff41f683a1003200ac19d86df01c614648ed5233812601ca914cf352311489e54a83fd07da0e8408c8fc70a3e059c261896ca44700d460c4f3587fa00ac0938f350245318e63187a90f3a2e2a90ec3ed00320d14049521780560ff419d8127241f0e8432651fb84da0f0404b83ed074200648fd8345058a2854751c0931d4547ee3ce82ad0dc237041f683a100320d1416280931d4628e2692c019005634948fbc0e308fa218600c802b01c61b7c1e0826d012e1d8c77b871d226621845614d2587820e841d291cd14d60c0436391eb252a247c9088bf71a4a2aea8f5c097078206b48f58adb0f362b0c28a8abb01a234628f5c6f5074e0e94a1b51cd812e0e9c1d083a50f3a473436f848b0a2a44cc37a871d23cb06b44d451cd84da0ff41f683a1003200ac8e687210126088419e812710b9476e19e80930e4130961d08c251ecd26864d080d1135d47361d383a51a3234dc37a91bf835a50da69bcb1b01a22a4268cc3a707420e9468d8d1899b7025c1e08ad322c61454589826d07fa0e9c1d083a50056) (ReplayFast.packedGroup 6 0x130c45a8aba848b09b41d283a701462b6c29e91dd152a0a9c4ff8ad30d82025c3d38ac30dea0ab4560870d1e6a1bac5d480730c8e269c611837b14460574315864f0c92057c4b680950fa633cc073830b06ba07044388575048a24e4282825d0e7e17bc0a7464784da27fc56980970f4e2b0c1fe83ed02ce25b4261851f0ae9034e051826d15b627fc56980970f4e2b0c1d180d3096e269c0b3896c8bf70fb41d0801907462e7cad7942b177d14f613689ff15a61b0404b87a71586028c56d807307fa0fb435286e70dca1ea455d851f158e269c28883ab1a1a12cc2ba8abf0a461334077926d019a25b215ecc3d158e01cc2648abb0756134455b42b996fe1eac5a7411986de2c72051c26d012e1d942fd8d8b0c8e3f6415e879115a61e4c04b8791053e1c3c051836915121b341f6802d003200ac1cb8335062a0c5c5188093140206bc4c580db0572063406588011e6e384c49c813b04261cfa051c0970f222a2438786ed07fa0e9c01083f500560e8c5568361053e049c0518a01062a1c2c6db81db072e2dac52e836d0c76271c05281191f6a3f0411a8ec88147270436682a505fa200c52e81bd01460e5c1b689c7065221dc42f880902ce2fdc077898b162612c459540a3854a0b7418b898b019651ec42d80a30a7a29d2401c2fd054a0dac78481db16d60c5c0df898b019651ec42d887314ea0ca429ec0eb138e2cac29e815e84bf28c4544802d003228040d7825f13dd0ae617c83150572063450047938bf609b404b82bd0f222b4c3b286471fb20c3404b8791053e0e5c4e0836d00361da64e3816713150af604b85fb0eca191c7ec826d15ae0af41868d8b0f261da41fe83ed07ea147c2ba84b31006154a3c9c769162e09b456b82bd012e17ec3b28073074e0e8401380210056369c1d58b610dca1e4c00d82f50b6e267e19984048f270064010802b01ba515403d47698bf609b456b80970eca191c7ec829f0eca06b41368ad7057a1b9c93986b987fe0ff417783690d710af62fd8b83012e1d941d383a30f261c2c5b78d8b057a2c5c25f8da704da2b5c18a8a8d0d8e0c04152876903820a0c5304793857a2c5c2fd80970eca362c00c802116511da637684c309561c044c78b2f123a03ac1df91ff14ea1da42e242bd84da2b5c04b85fb0eca191c7ec82bd0f26267a15eca8d0bf62e0c04b87650c8e3f641d08a051a6a0af40c5818d0b6a184451a42bd951a0c043638701123e484406882bc933f09b456b80970bf61d943238fd9035a0ffc1fe83a5062a0a6c0f6868b072e0bbc1b48e268f270bac16f92308c8f1e643c98b828bf71d9404b85fb0c8e267c26089c910ba2ac45468aff80e60e8c25a84cb099e2cbc579898f07560bfc5b08ae1153a2dba42ec2ad10b92ac604b87930c8e267c26089c900e60e8c54284b50996133c5938aeb130e15e417f8ae116ce2a761df871893932c5c3c98b0e933f267c3c987951685267e5bc879f1695191e3b2809707fa0fb400c83f50056191c4cf84d1099613144c784b9169627fc58b8517165e152454680e10a4a033c2b38f86933f30f43238d2515e5191e61e81ad0bf61d9404b87950c8e2cdc42e84cf187a29f426584c1003200ac07084c1160e25fc0678ae7074612d4591899f1be60efc7ba499f803200840ea807a8c8f025c3ca83fd07da0064015864709a2132c262897b13fe2c0c28b8a7901c222e6067899e8c8f025c3ca85fb0c8e22e44e487fd160527260d685fb0eca217426784c1096a2bfc00c802b01c230f41d383a3139227a43858b0b077e150c7ba49c994e600b400c81d51a5922e657184c115b9191e38780970f2a1bb403983ab0c8e2b8a42ec6f307fe0ff436d86a195820ccc396464780e60eac22e86c9187a06b437983a1003200ac26789ff096a25bc53780e115be0a9406784430c8e22e435093d70b26163c5bd8bcf01d9191e4008bb48bf71d941368073012e2b5c42e879309822b3c55d82ed987a132c56383ab156d09b6039809706fa09b43b2879710ba318c65484cb098230f45798287962e0eac5b0426d84da2e2c04b85fb06fa2e0c18382ed16c21b0c14389c90c8d0a1e1368b8b012e17ec6e3837d17060c1c1768b61162234342598b2f0d861bac9dd837513962ac41ac82a701de2a7404b8ba9074e0e8c0dd8c430ba2353c67981c10d120a1c3e94b11970601cc04b83ab162e4ce448e892923fe471432393bb13960dd45588b1109562cba588c6eb01de500c41dc097074e0e8c0dd85d119e607041df87d30932148ca364647975218ac32786490fa633cc0e088e285db09b42fd8b83060e025c6e3837d17522e2c7168d0d1622353c6218e0f19e6191c3e9826505da18ac41d81de85db0e9401083f507464eec0528e37077e2cbc29d84a905da1e2a71bc3a3225a3c0c12090808c8f025c1be85fb04da2e2c5d48e0f19e6371c5c183071c5a2c446a78c431a1a0de43278ed70f164eec39485230a76272c5588b2f06b20a9c1df80ef0c8d20ee41d8929106647fc2e0868f0e01310e5d481bf037a33cc78487d29623025c5d483a707461c2c6798c4303822c443e94c439706025c68683a707461c2c6798c431e1638dc58b4f0b8d8a1c0448e91ff238a12dc59783bf0b8a219c315902698872e0c375898f1c6e2c5c383892909b20e8c29d80d3143e272c6218ab09c6f))) (q (ReplayFast.packedGroup 6 0xdbcade819d140228c452e84d5151106763d38a208233034c04b827d01f6362c00e8ce281f7067426680a3023203ec0b3899281f703ec069801d01a603ec13e829f05da2784186859f06ea0a545568a3114ba07bc12f429581a6067407d829f07fe00b4176837513c20c3400c859f035e0be4259811907da0e8425f8e0f13ba189ca3f91870a460a54122829b05722bf451e42b98d822f5214dc95f143a286c07488e6852b256c4ef89d313ae276c4f4835d03de033c64f411982323cd408c819d01f6034c0518073139e0a7c1418f2713b90a0e0a781532aa215d208cc0fb01a6028c0398019005604644e7836d053e27041cb815b02be053c18695af01b615b406a411981a603ec08c829f13c20c3400e834e81f7067413e80d30146025c14184b305361bac3d28b27052a097415c8a8506662aa415384cd130e0c2c075816713864eec2a0862b01f6025412582991a5627f40de92d085730a6c0ce80970f4a0ae4266898685730a6c0ce80970f4a313c5da8de28537025c13e829b1a56126412e809704fa0a6c6958b7501460a0c06983ff07da0a4c14c8f790c4a28042fc81bd06ea2ab41ae91cf03de21e484788510cce090a14dc0d3051209f4069809701460a0c1b78397061a2a2436683a3074e19445b5826d062a370c0df831713160be44e0802b1ac206347bd8335155a032c38a854710b621cc19489c70142577a0cec27d01a6028c04b801900420674141836f05360e5c18a82b8893309f4069809701460a0c1b78397061a2a2418b898b04da0c546e182f916ea099c0de81df0d4220d214dc27d033a0a6c5ba809701460a0c06983ff07da0a2469582931ef218942fc8375155a07bc850437586de1ca479a83308537034c04b80a304fa0674141826d0d821e9414a825d05360dd44fe83090e0224744398499051634aa24cc09705263de426a91cf150a0ccc554437581a60a6414a429b874e0e8c47291f3037a06fc695865116cd0a5604b87a501a6028c13e828306de0e5c18b830d130e2a14368929485072e1c3d28b7e833b09f406980a300e60e9c1d181ad052a0c5414d859f0e160a0c1cb8b8716e2298c1b683690d721bac36081c1139e2acc0ce8d1b0dce2a441808d710a79067614d8315033a16ac345429581a60a5424c831717310bb64f082df06de56f214ac2ed04fa034c0518b8714121b04184837515220a5453181db062e264c38086d1923e1a8690886478196151a14ac0a305da09f4504837515222e1c18486c101a606f424c83170c8e0e5c14a84d51471191e18486eb06da0da44e78ab3096e2ccc43e80ef280624a224cc019004201ea1bac0a304fa2e1c36081ad01a60c3437281db0d72298c1cb81bd18710bb60d6827d01a6028c03982ed170e346c5b28a090d820dd40ed8a63037a126454886e70d7230e41cb44998322126429ec4c31325126690a8cc686eb2d94504802d00320c345ef945915210bb600c802101a62e6415cc31700f509f615c84cb04f9063e0c789f513b6064c4e9427d8572130406980a300e60e8c176885d04fa346c58d8a9111362b8425a84cf14122dc4599899305fa2a72176c0d305720c645fa829905b300640108bc48573034c3fe809705b20bb465580d30632028c15c8bf50de606b45ec83fd07da00b428b83751fde086c44d8e4f0dae0ff41d383a5005647740938f8501a90dd603980970af21eac1b1c7af16050bb626884c5012e0b6417689ff14f21eac54242ed856a025c16c83fd07da0064015851701c20bb458188b912f50bb636687ab161e261c2858bb5019e218c45b84b927ae2c9a16cc0d30146025c1fe83ed00320fd401582d905da0ad46268b4f04fa134426289930972145c58d80e1019e152428585611f0d0bb6069831905da028c4ff8a9085b3034c18c83d505b22e6461e81ad0de6034c051807307fe0ff468d8a910db21a82176cb9901a50b661ea80d30632076c61e80a300e60b6422e83ab1a3629444f0859f052a27d451282fd09a90b6606980a305b20ad41ea8c3d063201cc016801907461b6468d89e10b3e0a540da89e9031e34a216cc84701a509160de81bf14a9034e051826d00e6025c56d80d314d6091416c8ac30f562b3c61e8e0f057a2b1c565896d05fe0bb41d58abb0db20a044f181bf0da10bb61368245012e0b6456187ab159e0af44b680d314d60ff41f6801900562adc2628abb0a2e038428580cf0ad23df216cc24504da034c5358bc104da0b6425a8abf09822aec03983ab158e226c73089e3099e0bf438c896c85b3130455d82ed00e5091613680a315b6034c1228a1f06950916136809715a61e9c56180d314d61b340518adb0a4614ec2a08abf134e03bc122896d05b234341ba88b506c50dd61368ad3060222f4908896506c712fc55d42d984da2b4c152830105b22a541b188c3124e4a521b1c26d15a603bc37580971752028c56d8499077e2b2c6b8864910750b66077826d15a61bac04b8ba901462b6c1d383a50e5247741ba8ed70c5619243e98cf306c6070441082d91612230c47188b5158e1b8c55d424584da028c56d809715a61e9c561853b157e15044d380ef0a46034c53583010986239c55d40d3814609b456d86f5012e0e9c1d282ad13fe2b4c3d38ac30a7a2b048ee870d152a034c55f82450a4615044d3832901de059c43b896d117e) (q (ReplayFast.packedGroup 6 0x2bbc130878f0f7e1f345798ab70d820c1c37f891f125248444428285063a0c3c18d8a6f0c8e25ba142c25d050a0d5c522431d837201d40ec8aef01922bac0dc82610f9a2adc18387bf0f1e0c7456e8af30d822bac1ff83ed074e0e8437f891d124a47fc470870115ce1b8c8e085b7034a1892380c3a3074e1c2c57485f5052245ec522818b26790c764b78ab708ba05b426c88cb1355098604b87b3156e0a644cc41d983b22bec3e280d311ae2bca0ecc1b9063a076457987d11361076606483ff03721d9457583ed0e5e21f4573861f0bea1c020dcc0c915d615541d189e503722bbc1308af301a61e3c3ef87c5156e2bec18182710e1e0d6c5e28ab315d218c40df9487265644b46e289411286229c41b890b11160764582867484c306e457780c915d61f4404b88d715f61e8429e8ab6837327940648aeb005a00640dc8ae704c22bcc40480970f662adc1a08d2d14dd2026575878f0f7e059457d8bc5123a2dec574426195ce032457583ff07da1cbc06987a526a617d430f8929110a1c043e68ab71cde09844048a6f142e0ce454b470195d62bec5e28ab315d218c48b741b983720324575809701a61e645798afb04af1b740d68dc08373032457589e50f1e06e455b87d90f9a2bcc57d86c126a61c3c48f88d104ad0b661b3852f28d1095e57987390bde3f94371932d15b906e63c789e506120324575827103722bcc3df8afb06b64c2438141b986fa0c2437d8aeb074e0e94397935314421f9448f8929242222144048a970e52477451686e314de1ebc56e40c98372279416c8aef06121c043c787e10faa1f2455b8af315f60d6c36086ff123a249448f8929138a466c46888852656095c57380c9070d095e315870f15de1b043c789e50612095c64fc6850bde1ce2380c1b905b22bbc0698af3193e1c0461fc61514d91c064f28ae7005a00640d98c3f142d095e1468297148a38ec50b41b983722bbc3ed918501a62bca0dcc3a707461c2c14e81ad0372034c5798c9f15ce095c55b83151b6e0e5c34382ef1779095e36180d315e6025c0ea8311053a06b4183879d0e022bec48e891f04ae37048ff9211148a1b840e08a6f11c645e43158a170c2a1a1a0dcc1d506221e3c3f087d50f922adc5798afb060e1b04387835b0dfe24744e2930d0eda23f43158a4504b226ac2978adf096e05b44b740c98cbe327c57980d30d821e3c3f087c9156e2bec135870f06b6285c3088aa714de032494f8d63123a06e44e285d50ed9327e0d683ed0faa1b743068c23012e370457d879d156e0a7ca15961298c72c4c57783ab16b9313e4b783ab12fd313636e86e114f9310e1d395da98730ab437086bc986f1bccaaa4a1d96ca5274551499b946228e450d899b143a0c1c41c4c23874e0e8430685b88d331a645618ad30f622b3a3b1c76322422b0a607c0db09152ff65fe879f0f322d1a5fecfd316852fde36a8dc097eb1b7c6e04bd5951206445ae4bcf8f321ec45a74bc5874e0e8c55985ca97831b74aec483b978220ec5bf4bc18c6a18ec5b34bbf86da03d4ae94bb5976a43149c69148976b4dac9b390d6973f29847848b6e9733148c2948525139603fc59745078a0e21b2434c50710d12dee8ff863112192a9e0d58aa69653053c7794b1d87fe0ff41f683a7074a0fd40158127159a0cd451086bc93931b1c4e44b1187fe0fb431282c693fb28142fa89fc95eb17d45a94ab387fe0064013802107ea00ac1d18c370c5e194a558ca8510fe2dd2554ca0f10fe28c2478c301264e23c49df4aa7874e0e848034a9d87fe0e9c43c81a70dca2e72516c3a7074a0ab4ace49df92da29ac5698abf13be2aea510c6f30dea1f9245cc18b10f2068c51085f51171288e5ba8b27130e2a144ef8b0e94432b3c5ba8d63150927be4f7823b046e3b724f7cee9048241824efc0cf12b1272618093cf270903fe1d283a301fe12a24e1c3a707421afc36086c90b622d724d6cb870a4a2d1a4b2c30b0dfd257e36686c1151123f631d933691db00ac1fe812711da216a193c71506aa0c9a472cb832a862d82465c8b7074a0e8c07f84a90ae252f245ccb61158e2d746b18a7c916f09b40698ad68147034c0518b8a90fb0ffc1f683a70742200436b81a52b9121e643c8a351f1e28b243cc8cb0bef17e42fb8b608f0f1a943c3487187fe0fb41d086250b6a3ea40c5887f1509218e1d383a10d7e1b2436085b916b9216e069878f15de2f2c53745278a4e2cca41dc63316e120d63188a5490432f2c542480986060d54346480386aa0e1a400c3a7074235f23fec3792b791d8e2aa87628fa719cc5fe47af8da62fda3cac28d11f90bfe17f89648f27104c553473f80ca578a38cc3e127bd0a6e3d0829a8e0f1e54aff46d18856303a35cc30b0e0d1a8618c8bf48b0715b44d64547808e246a12cc28504b114f636a8af480d710ac03540d38e5e034a273c66328811356978919e81cb108407244998cc6139a1bac3ef28210c5e2b9950885f313cca3c42ed810a35ca15cc3f125490a6e32f8cd0852b1064abd427d8b064f6a12fd55d229506761ce95128233034c1368ad70512025c0698b4b04da2b5c14f8cd707fe00b400c83f50746195c5708b6101f628141498a35036630fa07dc3a707461c2a069c0d3012e09f407d8ce3053e0464069809704fa03ec6718d8b0b3e278418682f905be) (ReplayFast.packedGroup 6 0x2e9231ac139179512ee183938511ea247c90888d1097517ee0bb82448977208c39d873d0e220d5696388f729210b9e54c83ab15450586122856b019206b4122831d012e1ef40b0827b05ce31bc0d686f5074e0e9435e870d0c690b9e1fe83ed0a3a032406c816905cd058613d80c9035a091418e80970f7a1bd41fe83ed074a00841fa8e0f145a1c343ba87290a3a15ac18386c10c6a12ec0b0835481b3036461243558d820c1c01583fd024e1c3459d8a9f163e0d541df86ff123a21cc4ea85fa8c6b18d40b9897a8c6b1b0418381618e06247c46881608ad705dc5a3427b819206b4122831d012e1ef40bb8b4a848b06b4064824515ae2fd418d8cc2848b2b0c0648ad303721b043d38245158e18a448e891f242223442b591ff158e0eac55d87a70d82253432f83a707320e941d191dd0dce29ac18093e9062e290c99381910b32278c13d87390e7a1c2c42a87111596141c0e0863d11c5091656187a70d821cbc37a83a7074a1bf448f88d10c6a1ca48ee8a2d0dc629ac55d8301125d06e60d686f5074e0e841d2824515862b4c0dc831b116e2b5c3c786c10dfa247c90888d10c6a1ca48ee8a2d0dc629ac55d850b264e1cf40c585ef0b6918d656b86c1116e1e3c2b541b9848a032456981ad158e0eac55d8bf5116e1e3c314891f11a218d40d683ab15762fd445b878f0c52247c4689211037118d60d68bf5116e1e3c56b8ad30d862b0c1d383a50dce47742b5cc7d152906e60d68bf5116e1e3c56b8ac314d64c9c2cc81b8862f1ca4a33879507f509160d680c9074e0e9418e80970f7a09145a38b4b060e1b0418b8635166e1bfc1d58929160622144018a9f23ba1b9c53c8e6f06ae27c4526829d038a397218bcb47012e1ef45a586c1060e06b437a83170dfe247c4949211110a200c54f8729145a29e4390947a848b09140b889c706f61c02122c0c9035a0c7404b83070e0624948cd82450ad51c0637a8e0f035a03241d0802d003200841d187ff053a0a3403d864783a64a32122c3a7074209148e0868101920e841d187fe848b03241d083a31c1e1ffc323828d048a077a323c3a1005a00641d187ff052e0a7405689d30366580231ac3a1074619fc3ff45c3919612c44ab456b819206b418e83070e0624a4442892711b6247c468891d23fe05c404b87bd074a0e8c70784d3119624544e589af137e148c285856b070e46441eb82d50d2a170a173c2e70f6d0c766e38dc117ea1b7488e83ab16061ed4589431b8dba370218bcb47060e0e9c1d28bf50dc6371c5a591dd0d822a7c37f923510050c460d687c317ee22da173c8cb09a50b6629193dc82df26ac07f8ade81930324571816f02ee2ada0dcc50f0e7905be064816f03720b641b787c1234a06b46e086df0daa137216cc16f01922b8c57d82d90fae025c3cd853d15dd0b6657d81b902de03245718aeb0f3e025c142c3ed00320d0c131c75704a7024cb0941d9874e0e8c315863122fe2ba20dcc16f01922b8c12e829f05120a6414981ad15d629144f28a17037a0cdc54b81ef06ba06e457d879f0c6a1c6c99b91b9048506e63e08dc1012e1b543d88aee82df2bcc16c81d915e6034c0dc83f501922b8c1d383a500420e8c1318a450ca2094c3bb80ff097626ac0b7896e84a72bcc06980c903720fb43e581d904c629143e38aeb07460e9c1b786f507fe0e9412982f105ce12a43ba8bb50d7a187c3128bdd0dca4e6419a88ec84c72bcc06981b90f8e2bbc36087cb15d603241f6878f15c60ffc188896f12ca0a1448f8625142e23442fc8263218e159439e431195e6034c0dc87c715de1f2c575807513ca099c0de8c2e85b30e4c06941d995e6034c0dc87c70192076403a84da850b0cfc57c8a6e83b3279457980d303721f1c57783090d821e3c3e58aeb0dfa247c46880c915c6076438a8a9715e20cd450b41d995e6034c0dc87c715de1b043c780c902c22b8a0dccaf301a61e3c06483fd003200841fa8afb0e1e06e44f281d90a922b7c1428ae906222bbc36086fd123a271447e82d9148a26ac226807a86232ba457d8ae30a4a0ffc1fa87dd15d6194c3189166850b076457980d3050a2bec5718adf0a4a2bcc38780d30f1e2bbc3f183091e1201c4522891d06ca54a20eccaf315f61c3c069878f15c60764574828515de1f8c1848f0900e2291448e8365138a1dbc383852301fe26aa142c7dd1789076657d8af301a62b8c1ff83fd07da0fd42de81d90fba12bc57583170ca62b7431895cc83b32bcc57d80d30f1e2b8c57786c10dfa247c4688bba83732bcc57d870f01a61e3c0648ae303aa0a6418a81b915d606b43ee831115de1b040ec8285123a271447e8707148a35744d54285a70a2594537896f01f2006a0eccaef0d82034c3c78adf0a4a3cc438780d30f1e23f416c9263148a26ac315825883732bcc06980c907fe0fb41fa865f0fc603ec43e86530c3e2ed2064c0c915d6076457781b915f61e6404b8261060e0c2c1808ab712de29bc3ec84c300362bcc56e80f901ea2b7c3fd89aa84c32bbc5758afb0f32025c1308ab70fb22bcc360870f0dfe247448f887311a21cec39c85f9142e0cfc19a8a9710b60d8409989d084c32bbc5758afb0f32025c1be87e50e06247448f892910e64844442835b0f320e1c1378a17068a0cf45378a970d8e0aec38d94c68373032457581b903b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x330c183835b02c218ac9bd82690756550c48e891f138a48443b6870d0e360bec1738a73067a45e450d426986b60c1c3cc8b0717f224744e2876d143a1c3419e82fb144a29f4137946482c301c45e280c90af2346c1d1816104be0eac136425780e2346c06485790746095c1d58269178a097c136c631161509a60388ab284af318c07780711a3603242bc8799012e0fd41ff81610cb20a24142416180e203241d18bc504be18c45a940ef80e2346c63180c90af21e6404b83ff07da0fd41d187e50c3e03bc32993e510f20a4c5da40ef978a01c6064816100e203bc1c3857918c6095c14380d30f4a1f34661827f060e09b42bc83a70746194425d82691a3109fe1d183ff07da187c2bc93e510f20e841fa82db0ce215ac3ff827f0cad0b6e2bc83a307fe0fb430f826d27ca17d44e18879101e0c1c33b8929110a2494485837d0dea0e9c1d283f50a8218ac32b8773121209fc13889f5117207140f682db061e2c522a0c3a307fe0fb430f93e5229615e42fa8665100618f41738a510e52519c909854107f519de47289c30dfd18f633c86770c662bd45b7456baaba198c9f144bb835a0ffc1f6861f0dea0e9c1d283a30e16173c2e581bb0c561dcc35e86bf12124f8c8f989fd13e90e1e1c3825780e2058407783ff07da187c06483a327ca21e467180970fda12ec03a82572c260cfc1138cf716ba25fc29dcaf914f912ee03883ff02c20fb4077861f04ae053c67180970fda032400c802100560e8c9f2807b10f20434b098335044e577c67b8b3702d626ea12bc16101de338c04b87ed07da01c41ff861f01920e8c1498256870f03bc0388161070e025c06988b717062d841b786c309760e5c145825d053234ac4b08a04897722dc069802d00320c541868bdf1c3d0e1e3e680c902c201c407783ff07da187c1d184c304f60d641ab93e486b31fcc56b43578bea2b3c0b9898684f72b1c0b9897e84af21e49f241b987420e942b98cda81df1bd41d083a50e3a0bec07781b90dbe0d5a0dcc0ef0f7e025c0dc807102c203242bc87b318c503be0dc837d02c21bd41d383a50d32025c0778a5e83731bd438e82fb00e205840648257037229f453583ab14e60d643e0827b012d0d6636f86f50e3a0bec1d083a506af145466d42fb874e0e9461c427b950a1ec453c425780e2318c0d68bf483731c740388161019206b45fa857919860dbc3e080970f620d8c99f82b509b246941a18299031e2622077c0c9074636c2038c25702c20e9c1d2827b056a01c407781b905f62c4c37191dd06950bee0dc816104f601c40778ba9116e0e841d28bcb05f6031458b86e30ae6122a17dc16104f601c40778ba9270a21fc5e5891f031623441d085b50bde04e439e41b982c209ec03880ef175206e425d8ad28373058413d807101de2ea417d835716ea06e49c2435784f6058403880ef0a762ea42b584bb05f618f44c583571106217c3d7435786ae0e1c52e8359138e1504226463d85f6033c28886b48ad7058413d807101de2ea413884bb140201d422e898b02da271c46584d88a772ea45c184bb81a22f2a1abc26906ad0f065ba85f9146103be3e680d317061f3406983ff07da064c3128bd110921ea44e5830107fe0e9c291853b165e03bc4c488e703162c5c3718b9c83271f34069836f052646944e08f35131e059ca5f89ca80e309ec0b083fd07da0e840158ce3012e1fb40388b830d8e0c049c2891f24220aec0628193066a14742b581270e6231045df419397061b1c6719385123e484418082bb146a317c50280750ad501c60b08ce304f601c45a38301270a247c90886cd056a0aec06284670e4101c613d86cd02c20ad40c98b75060201c448f92110576031423383c0832705840648193086e338c04b87ed07fa0fb4015839309760cd428e81270a1e3f6c0ba812b131604447be419382c2338c04b87ed07da0ffc00c83930c7a0cd40c9463d84f61b340b08ce3270a247c90883010576031446884670c7a2a6428795b08c7b0c043d7456b818a0ad42a1846787fa18f213dc1610ad6034c3c784670f9a09ec4af8a7915121bf448f88d101a61e3c346833518fa299a346c0d3072612ee1ff83ed0032064a13dc16107da15ac069846707fe006413d446782c215ac069878f09762a144af8a6b15120c1c37f8929110a119c4ed82710d1a0b54617446781a61e3c54283070dfe247c4688829074e0e94383871514ce47743718a7308ce034c3c785110e79119e53986970e66119c03a85428e0f034c3c783a707421c042f785f9141e06942dc86e3265a29ca25dc16109751c06360830703361bfa2fdc6c1060e2e4c37f456b82c22a3425dc6e5074e0e8425d81ab0b6d12ee372831d87fe0fb41d383a12b9109ee1c9833f032718941294161835a05843e5829f01a6064c18d8b83003a09ec546401d835a0c6c00e87cb01a628d42cf8afd1409064e0b087cb01a60a7c1b791a5003a064c51a898f17062d841858cc70d86247c908831d22ee2a3218ec29f04f70c344f0419382c20a7c3e5836f234a00740d680c91b822fd435f86e118c6064c1d58c4f189a091694a830b019e268a0c9ca73160e286c0c9898882c306b406481610f9222dc5fa831b231a1edc0b48cc28373247c90887ae82c309ec06481ad048a0c740dc865f02c2257c2b585fb14f218d425d463d8dc6) (q (ReplayFast.packedGroup 6 0x29aa181c2d90f1e04cc25d83030a4e14be5448b13191a2e0a293c2d90f1e04cc25d830300e21c0c48f88d10a4e2a445468a730e1e4cb2293c30305b21e3c381891f2422149c3d78b168a4f0c0c16c878f0e06247c90880d90742208c0c585b48977280450289db13d20eae5eb8c8c86970cb416c878f01b212ecb09822707560d2a25dc133058e0362196c0d91f52036409982d901920ffc1fe83ed003200841fa83a3273e41a45168acd2b5e347406a42e184d61ffa099c0d901920e841d1939f026628b40d3947e8267032406c83a305b212ec9cf807507da06b403883ff07fa0e94293852f24f6136426e857109520b8417881ed28161cb41d1832d02660f5c7ea812f223d14be1f683a707420e9437189310915149e03a80190056036a25dc2d9037203641d083a7238216d41d1870b00e20ffc1d283f50d0a053c03a81e30cba136426e8571202e12a2099d39d227204cc7ef43c1878227a218ecad315762afc56d831d134d0f0650089ed1412265c18ecbd710710b9e4f48abb04ca291a0dcc2d90f1e036403880c907fa0e9c1d0802b05ce1f940dc831d034a0cfc19a81270a5e16da1d5c33500560ff409383a7074214bc2dc431d87fe0fb41d08625063a16d4372818b07da0ffc312878f07462aa49f283ab10e221fc2fc8a8c87570f045c141b985b201c417387e30fca03641ff83a7003215041d586ab037254e45ce41b9855a1e3c1fe87f10372149c25d86c10d8a2c5a0dcc6ab055a06e22a0c3a707421a8c2db85b104522c421d5c2d900e20b9c3f2878f01b20ffc1fe83a7074a00ac1d5833f066a049c39686bd0a5f1afc37184bb0a4f006401580e307fa0fb428f8b8315122c4c06a851581a2144465244bb866a12ec5398a8d14ce2fe42888bf08977006401580e307fa0fb428f8335024e0e845e593850602247448f887324221ebc2a18c4115322c5c5df8a8713410eae1738b1101b10e1e01380210056267ca4442e785b2036416dc3a707421b743ab85b085b3036403883a70742025c05186dd05b2339c0d682db05320c541cb82ef177a16c216dc071012e0b6467380d901461b741d383a10b6e16c430d834129110b6606c807101460b5e36e8c4285830b8c177839684ff063c076426f97fa2e1c5e78b7e84db258c31d898283231a643f5809681df249c07591e3020d036607780d90dbe032403883a707420e9401083a31b624e7c35e870d0e4606445518b6516ba0d84136848b018a41a408881d512fe37cc137879d0f361e645638b3716b22ef414c89dc84df0c2c381891d124e27148f1876d11fa041c3158a5101d209644dd426d8a2a1d1459b879b012d064607780d9074603249cf83a31b621b7c1d383a1074a00aca1b8bbd09164f940888cf7058a4de206cc07101461e3c07780c907fe0fb41d083a304da036415a826f273a0b0413f887f0b3206449f2861f0d0219ec116865f0ffe097ca5791b3046e42341eb908084ff028c1fe83ed1a3a032c4c5807504fe516450042c187fe0fb401680190746189c0db8cf727c909be15a80190056341a06cc07101de09b4051878f04de2e1c54886c305ae309406c80c5132625640ba8b3309562d3a137c3a3019201c4077826d01460ffc1f683a7004209bc54482d7184a41a416282c10e1633dc5b593e50c3e19ec538825f0c762972137c07101de09b4051878f0d8609bc54682d7184a0364062898f12b205d459784ab16950b5e05183fd07da3472137c07101461e3c1d180ef04da1b0c37e891f11a224744e291ff074e0064010870f0e761ce428285ef0bea33dc2cc827f00f609bc38581e7018a30945588a810d0a18ac47182d50ed909fe016801900ea03640da426f8d861bf449391e3123a47fc1d3801900420e8c03d870b03ce09bc558896715021a14185862b020e0b5c471426f8a0a0b14612426d81461e3c5b28b5d16c21b0437e870f123e234439d85050c6a29f461280d9018a25fc6238959166e12ac5914269970e2d9454895611411095e12b8b4f0a4e273a12bc257136e14944d942578a5214bc58f416194022f2c4ed40ef819201c46318d1b01de058412b826d014609a414386c10e1e1e3c34285ef033618a2136cc6301922c1c12b82870d8201c468d870f01461e3c13685ef0dfa247c46885110e6d09b606480711a3603bc0b0825701461a14134c3a7005a00641d18297053a1a0414681b30b964f9412f8d1919ee18ec5a94257819203bc12b80970fae330c3ea817706c5095e0b080ef00e2346c63180c90f1e1e74661829f0d11058607780711a36318c1fe83ed005a0064015816104ae09a43ce8ac7053e0d0419b8343024e038c51281b7012603543b08bee84d3095c63180c902c22c1c362862b01de01c468d83a50746025c3ea87d719860c1c1ad84d30dfe245448e85232a3d095e6318161160e1b1403880a30f1e3cc407780710146032468d82870e1e1e3c0b0862b0eda4cdc3b5835b06ce29442918ac70f6e1f8422684dc82c318ac07780711a36318c06483ab02c2028c143878f0e1e18a448e91ff138a1db499b82d5148e238c7848b0a82c303241d580ef00e2346c63183ed005a00641d1816119860d041a18093143606dcb0041618d8618ac1d283a3060e1e741ad86ff012e24743ea89c505b21dc2077c0711a36318c06483ff07ea15e43cc80ef04ae) (ReplayFast.packedGroup 6 0xbbc17a86f9050200ac19d812702be095a15ec3fd07ea2a0c17782f50df20af46c7816304ad0af6016801900f206d41ea9613052e02ac0c7810919b1098e3ab82bd01b20c4c03c8615003200b430681b3035a0914140802b012e2e2403b829f0682036c16d818f04c62ef2189c24505020c4c18e80970a7a1d8a18ec6f3035a1d3a189c245050209bc3ab809684af095c6f342db8f1e09bc3b0868a848b091406c84cb068a0b6a17fc3d507420e8c2b895f285b7091401580d9099a006425f80dd06820a0416d8ce7012e0fb404983fd06761d6403642db8056133400c84bf01ba0fb404986e1055a0ff41d3802d074a310c03c81b3059a0cec1718127286e0352143cad312da2afc075878c85072b4c1358a0084c7344409c8d56848b036426682830626091406c802b0032036c25f854305061c8c3868263063a155414083a306520a1c26582db05fe0cf47aa8f2928ae04bc75b8f590e92053a19ec297068d0ca67ab8347052e0a1a122c0d9097e0a0c18e82810e8e0912189c747012d0916265809705b60e145698a6b12da1b1412242ff86262b4c5358a9512da1b14194900b05fd0c4e5c783130f3a05b44c9431395122ab436982bb20160ca2143c4cb19cd0a0e06c801900560a0c26680db097e150c0378d1e85070c74140832d050e025c6738283187e0d1a16dcb1b16261e7455d428785021f54559832d05b60bcc56086dd0faa0a0406c807700f22f1414342db874e0e8c2e8832d01b201dc03c82db050f00ac00c80db01b20f54397802d036a12fc076818f0402150c14387571f250a0e1318283012e0abc1d383a506620bbc52f4283855e0cb4131831d050203641ea872f07da0e9c00c83a500420fd40158ce705060a5c146829d0126522419882ef06e62b04a1b80a50dbe1b7408480e3031e326c72183131c250a0e14082af065a0c74673878f04c60ff41fa954d05062ef43b08a8b0ae90a0e3c7868a84c70ff40158127067a0ff43f883a7074a0a0c52f83fd0056048c141826307da0064049812706e603641ea82f50696058c03b856f01b60424649434b850602ac131c3ed0032098a141c3ed0032024c1fe87f10056049c391832d024604fc18e85550502036404b8ce706960d8c14180ae86c71a8c1d1829d2912308c0c78d511aaa515c0558cf886970c74140809707fa1fc401581270e460cb467383ed0032024c09180d907aa0e9c01683a515821b7c36e80e3036e2ef4a1b96130aea0a742668153031e150c0848e12865b1bcc36a8ac0863b0ff4015831d066e049a18ec3ed00320d0c049831d0ec23bdc06a431d8aaa03641ea83ed0032024cb09829929120c740c780ab2c260e8c0848e411c7e37e4712814128ad0c761d383a129510c6e53589db04ca28f2189c4632436158c44742d980de354a140c02b0dea1c7417d80d9074601dc00c83d500f20a040d68bf501c22b04662831b0e5e03b40c7820106262a3c16c8cf710860a1c583897f14fa22242de80cf112a3dd42908ebc86271bd45de42d98056006407085431f250a1e076803d19ee545c5838b5d13ea25fc5a985d50afa1ae40df8c4885031b543dd8780832b0ff41fa87750a91036603886f301920e9c1d283a3050e03646d88a5e81b306b4189809700e20a1c36a80d90de603241fe83a700320e94010802b0d7a370439181270e9a401416c831d050201ec26484cf03290c7604b807105b21d8c260831c85b301c436a83ed003200ac1a1809305b2038c06a431d8192330c2bc87a11a350c4e0388287057b1bcc0d68bbc850f01c43798287057a028c45b86a1035a0a7c5ec42bd81b201c437980c907da0e9c00c83a500560e8c3828db10d7a24c416c80e305c2036403887050de60fb41d383a3019236c449882d9050e0ffc92688010c3e1f6c3ee836302ee330a143c0d900e21bcc06483ed074e0e8400c83a500560e8c15e93e51b621c1449886bd0b620b64071828705c20c0e00c83ed012600ac071822719ee2c1c28a8a7c85c30ffc1f683f5159a035216cc3a100320e9401584c9181d0af603880c9074e0e9406980a3116e1a841499005069e0a1c36c91dc832b0af41b187a31a35036603886f3055a0e9c1d2831301b2297c4d840d980e21bcc15683a7074a1b6c35e83ff07ea0fb456680d9032a0b64088886101a90b66b098a8f0192006401083a300f60a3c3fc8a9d27c9065606c819500e21bcc15683a7074a1b6c35e80c907fe0ff41f683a1005a0fd41d18bbd159a189c3128c3d0fb651fca57851d034e393c797419580e21bcc15683a7074a1b6c35e83ff07fa2ef419f8339116e1cb43e18e3281b30fb400c8093045a00641f68093040201c42d082b50192008401583a301b201ec06e81d5034611749f28d2919ee06548d792c681b30fb403881110b4101c61d383a101b20b640dc8133178201c2099c3a1052e0a7434085b51f525222038c133037206b416c878f01b201c406483ed074e0e84016801900420e8c19683030c224e9403d939f035e172c2db86e306961f9c2b884b705c211340e9928d06e60d22170c3a107460f0418e82e113350d2e00c802100f606b41fe802d074a0fd41d187e109a624542a7836d251a074c0508f1486070cb41f680192c260d2c18183ab866a024a181c1330032008403d82d90f1e01c43f384c306062b5c5698abb0756))) (q (ReplayFast.packedGroup 6 0x25b44bf895b13060c1c08c8e6f124a259c8cd86e7268a2b042cc870d0e0107860d5801d03c205d456141e180e201dc0d5801d02f20b6a051c07100ee007412288b70fce11740518cb500e201dc00e8245116e1f9c22e80a312da25ec0b88956835701c403b8245003a22dc3c787c9097e06ac4b9898b12da263c4c986cb02320d6c387891d123e035c4e288d1265618ac64f41ab80e2007425f81ab02e62aea0d5c071096601dc00e8173019a0a1a0c9cadb02e6264a0abc3070dfe24ec98640d3874e0e8406988010b6e16d435186ab0dc61b940ab801d048a22dc03887ed099a0ff41f6927b005600640708bdd1a5d055e06983a7074216dc37285b5048a0074308835081a7064c0ab80d9048a007445b80d3074e0e843f684cd096601e458881ab045216c20d5c1ab0316091400e88b70f1e1afc4ef8a23171e091400e88b70f1e12ec13881e10a5d074e02c888083732c4c2858b828327036403b8079048a007445b813301a60ff41f6927b005a006401580dd032606e4b098611035e0b845e38a2c8327091400e88b701a603641ea8157026601dc0c985550056006406e81ad0cbe0ff41f6927b0b1a074ca158e8f174e38620e9c58d011a00dcb098a0d05c216ac6df8ac0832700ac00c80dd048a007445b83fd07da49ec3f380a3032606e61f6942a83270ff4015812301a9055e06c83d5048a007445b80d307fa0fb493d858d07fe00641fa802b07461bcc3828fe509a212e426581570cbe06b4188867b1582152445980dd012e493456681931d1e386401d92e2832700dc971947282af091400e88b70e0a38cc7f240d387420e9c8e086e3048a007445b83a501b212fc26287e70fda477430880d28233091400e88b70f1e1b044b286ff060e25b2075c245003a2b5c69b8b4a81a709141a6801d82ae034c07587dd00e200742568119098e1f2c3c7824507fa0fb428e819304a61b040dc91390272156c58f895912f506e60ab80d301d61f2c08c87dd00e2007425682530d82131c1ea865f0f1e117420b855f15362c7c4bd803b12b1064e08c83fd048a0fb428e819302ae034c07587dd00e204641fe87cb07ea0074256854922a9064e08c83fd02ae034c07587cb07ea1f74038801d095a15248a0815701a603ac3ee8071003a12b4263878f023204e42b28b47163e25ec0c7c6c112b103ae00e811901b2131c1228019005603ac371846701b60ffc1d3833f058a2e72075c3fd023209141f6851d003a055c06983ff0032187c075915d1bd604e409d812f1f263aac7f98483163a024a075c24510f2055c00e811901b2131c07583ed07fa14740c7801900560cfc06d8d2f02ae034c3c7822719ee14ec5ae418f898a00720abc01d048a055c5c184c501b1055e12286fb00e20074263898f023205d45a54119803a130425f807081d7261c2fa897e8147135c6b280fe80fb0e84a4485b504fd007600e80190056038c00e824507fa0fb400c833f0666147c04992812409007603e824507fa0fb400c802b003a1f340c980d3162e028c5468333024e147c04980d481471f34069824515fe09140388b8309661334597898f01d6033c3c6401d848a007404bd5d1162e14345a5401d80fa007404b87c70f1e09141fe83ed0a2e0e840518b17170604647d485b5151a062c4784119848a0fb45b08d2f22ba50ac67b40a380fa007404b87c70f9606e412283fd07da145c1d0802b014616d4a1580d5024e0cd4052c079058d028e00e824507fa0fb428b80191a5e4574049833f0605025e1b78245012e028c67186a1108e04643c340a3853e1a2a00ec245003a0ffc1f6829f0526189200ec07d048a0ffc1f686a1014608b431286270f962784069830d1706007454640a380fa1a84038836f01461f2c03b8689138202bc140864f11422d7c69740a380fa09141ff83fd07da00640158625067e064c28b80e31a5d01f612280a3014a1f7c3f08071099a15cc06b807d02ae0a04697415787fe0fb46cb40d7815a0bfa03ec0a5048a028c3ef8071151e1f845e28ab3099a1e3c5da8b7516f232cc5bf8b0f130e2d9c38788fd127601f2052c0d900ee09141fe818f186e028c3f1829f00f206b41ff80a515821cb4199824507fe0fb40168019066a0a140d7961301ae189a052c24501460fb40c787e3053e0ffc00c80a50dca0cfc04986272c25029612283fd031e0e8c05187e30dd2135c351829f00f206b41d283f507220c4cb0980af0cf6505405280a10a9e4aa425440a5805a00841fa80a503a6055c07f4313848a1ba403c80192b5e0e842da8227058d063e12280a30e0a0f5412280a30fba01e442e818f0de60ffc1fe8e332c260a1439681ad15810a161f680190755063e12283ff07da00b400c8293015a02ac3129005036e21e40c781091c910a0600c802b01b9095e0bc898284a726b45954245848a0a041298257062606441c982450502094c1898191050a095a189c1ad04ae09be3798263874e0e9452f425784a6091414080d907fa0fb400c802b012e09bc3b186f30daa0d0c0d68ac1098a1344049851901ba0b82129c26305020fd41d181ad04a61b543e7832d02261a0c34582df051a1ab2129c263048a0a041f6801904ae025c5c48343053e094a12bc1ad074e0e9412b8a5e85b725ec15ec1731585095e1318245050203643518c43057a0ff412283f51506) (q (ReplayFast.packedGroup 6 0xe8433f910a81c700741d08fca81b3007474f40d387fa0fb428e80ef2bd903463a287511581032606c80c902de034425b80d301ce249444c801d01c60f62073c01d00e61e3c5fc8703061625ca071c0d9003a01cc0b780d1096e15c406980ff0f1e038c4c3897312ae1b145fc891d123e271446880e702d225b2073c01d00e61e3c3ec87cd131e264c38783670e72198c3b640e381b20074039816f01a20e941d185710952039c06980ff0f1e0c2c381892723c6041c0668167135d034e00e807302de15c412c80d101fe12dc3b440d1803a096406c84d9074204447b5812b1f960fec00e83a104b2036426c83a3019204447b5810d00e605bc068857106f6058c09b80a72bb9034600e83a11b3e034405180e881a3096400e80730fca032400e83a107462f1455980e321e2439406880d3051219ac3ff4259814605bc00e807307fe0ff400c802100561bcc3828709099e12d43e287d115822f14559872d00f6038c06881c504b20dc48f641d9805a008403a864682df0e841f6801d00e603641fe816f014603a493d8195812e43ea0b7c6f918ad03a600e826300e5034641d80d114b1038e00e83a12215034641d883514c5032606c83a507462b7406480d101c62bbc362816f15c6028c56084d301d224546e087230a462beca6f8a9682df036456e80e315de1b1457580d101920074039878f0dfa028c48e8ac1138a1c340b78dc10e462bec54b959306c229140ec876c82df036456e80e315de1b14575801d00e61e3c37e892511c215cc2b8894f07fe0fb41d0839907462bcc0b7861f15ce17d42ce90e721e6440c87e857b082a138421d416f81a20ffc1f683a7074216c42db82290c49038e00c802102de03a426780e310fa01ea0b7caeb0146007406883a11b822bec5598bc51ace2ba2074cae301b22b7400e807307fa0fb4579927b0a160a02071c01d00e61f445798aeb07fe0fb41d080e881a30074039870515de1afc00e80730f1e1bf448f8829124a238457586bf0192036456e801d003200ac06880c508d21a6c2218adf01c62bcc2368ae3096e03843728ae70bea1672071c6a5003200ac17d80e281a3032406c8add003a0e840b780d11ed505be48f882915de1afc06c8add003a01cc1d283a315e605bc234846d08862b8c56f8571096e12a44b780e70f19034635282fb01a105be06c8add02de03460688a6e82df2bcc575801d07fe0fb41d086e501d3187c57385f52211036600e80730f1e03a457580d90d7e1b7c38286e30dce2bcc5778ae714de0c0437f85f5124a247c47088d10b3a1a5439c40d981d20364261896f02de007403987cd02e62ada0b7c0e901b2130c4b784c115de0c2c13040d981b203a40518ac1003a0e84571828517ea1c8c57d8a9704fe065487785250a5205ba0cac01d00e61e3c2918195257a12bc258894115de25bc8ef82e084ff03a406c80a315820a143918a9717ea2bec00e807315c609fc3c78557257a25048ef8287032a12bc2588aef12de0b861858702850f00741d09100850b03a457180d901462b0413f801d07420a1414382bd8aae4402143c0d901d2028c5608285074209fc571801d0ab643ba142c01d00e606543ba950684ff007403983a104fe15cc87d427f84fe0a0600e903884ff0074039847d0e8a0ff45d24245803a0e841d190e481d300741d183a121ca036400e83fd074203a426181111a2a03bc12286a51749091606c801d074203a468a8111074e26a41298f6a81d303a406c8019004201ec136801d00e60ffc1f683a10746091436f87050dc611ec3f6861f21f60a6488487ff0ce22d0c2878b78848b0e8400e8d9b00e62b0413f9109048a2fd43a28ab321f6442c3318565168509161d183a70e16007403983a1048a442c3318b4301a612bc3f187752b5509fe00e807307fe0fb41d383a10e86189430f81a50b6d09ee00c802b067e036a136c01d074243c2077c01d00e60e841d286df09161d1456040e9803a01cc1d084c10ae603a40778f65027243b2077c3ed07fe0e841d2848b0dbe1b8c30f801d22120064010807b07420e9424586e30dbe309400e80730f1e21e4147826d1ea619c4077426d87420074129c13921f5091600e80730ee62aca0f0d3e70357052431640ef90422dd2074c01d0742345406c84831582031425584c1074e00841d190690e160074039878f07fe0fd406980ef165625dc592830b0e06249c8f1810701d226cc972801d074209645248633221503be00e80730f1e0efc5b58983061603bc38140d9803a35da069d087164d0326575801d07fe0e841fa86f70dea4dec5748afb0c623692051c01d1af101c620a8dc525e60f1a00ec3ed07fe034c12280710c3e007445b83a30146032406c8571099a2a3c08c827b06ae0d6208cd12b1e3a4594a1c914881b3036405180c900e2091400e88b70fda13441fe83ed08ca49ec08c81ab0b42150a0d5c245012e3e2208cc0d9003a091403888b7014603241fe83ed08ca49ec69740d9803a091403888b70fda028c06484d108ca0a02051c3d501b101c60518175048a007445b80710fb60af405140eb84da264a051c245003a22dc03887db06220ff41f683f501b2134425c84c5131e25ec4c9854912ee49ec4b9850b0a4a4552038c1ad01a6091400e88b70f1e01c403c807703561f9c37a8e0f014603ac0f089731316) (ReplayFast.packedGroup 6 0x5cc4c140d780fa034400e80730fae1f5459d81771595034e0648079005a006410080a502f101f6069801d00e60e9c1d083a301ce0b1c0b880d71b3e01f443c85cb178a1dcc17d40d781a2034c5138b6702e205bc2fb40d382e2035c136815700560064064807701b600741d080d90a8612fc6cd8d9f1cf6034c7d240d9803a0e847b540d784da032400e807302c20a4c06b80d882c305840b8820101a203241ea801d0742091420a90b11cf619c49bf889d1e9d05860b88157803a0e841d1815721c90366156801d00e603643f64157882a034406483d5003a0e8405680a721623bec33893cd0a4104ce1ff83ed0dbe1b8c30f40d181a20e8400e9109003a0064ad7848681ff2a24065898a81a30344064801d0bde0e841d391c100563ea400c807701c2150c7b540eb93da09c455f40e780f20322071ca0504ca2b5a06cc6e11b820642068c16f01920074039878f02c2055c03c81d901a2039c06c80ff01c6064c07380c900f2062c2f78133003a01cc3c7830701d6247448f91ff10e62714468816713ea28144eb88e303760b543fe932b1411059e32f801d00e61e3c0df890d0b8217144a88b6114a21a3c34a85d70e7617fc479883d149e5314931832716ca0c5c55140e382c20344064807902660074039878f07fa00ac5ae8a01170628c42cb890d17aa23a419c88d1024e2ab464780e281ff059c07f8a0082cf0074039878f02ce064e5638cc113c5059e0e0801d00e61e3c132830713ea550ca7788e281a30764064815700f204cc00e80730f1e0344118863b02ce28c450a8a3516e617ea0b3c62b0192007403983fd07da0e8414b8b0d1a3a07740b387c9099a064a0b3c0c9003a01cc3f38097098e059c8c48ced2425077600e83a1215a08dc83840d182c2055c12c85d50cbe04cc068876503ba190a12cc01d07420e8c20c841f21bd077606483d5003a0e84480890504b1059e0b3817705b5059e56b8ad3152a25b430b8ac281d70074039878f11ca218c37f40d183b2032400e80730fce13340c9855503b205840ab813301d617bc31580d081d709b4315865f003a0e840ee88a713ee20fc7df8d3301d60a5c82e40eb8e1e03241ea801d00e61e3c5188a151292059c07541d98b7a055c09981d884b320fc4558d3314f641ba129c01d00e61e3c51c833f04d1077606483d5003a0e841d18a7b087a105487441d9803a01cc3e5829f06fa032432f85ef07aa0ffc1d083f50746439434290f12162197420a8231288a10f20abc01d07fa0fb41d0802b10f207640ab81270a3a3f2c09790fa82af032400e8073074243c42b8910101ae055c33890b083b3032400e8073074e0e9419a83390fda1f948ee84bf0dd106e6504826515b50586064807907fa00b400c802b01da06cc0da82c5044e0ce4093801d241d04ce064802d00320804099816100f205e60d9820107da006400e83a11d4505c600e8fea82df007403983a707420e946cf8d9b14bd058600e807307fe0fb41d0816f0c4d04ce100801d00e60ffc1fe83ed074e0e840b081d502e205e40ec862502663a7c14187e1168e07742db86e30dca4bd40dc8a89031a408a0eec20107fe0fb4312801d00e61f2c1d08d9f070d07660b8816103aa080400e8073074200641d281d882f305c40b081bf03aa080400e8073074200641d2817903b31d0c0ec95391b3e502a0ecc2d704024e9a0bcc30904020074039878f07fe0fb41d08625026642c43818925233631740ee417182c207540b840a5814a03220b0c0c900f205840b8c201058d0586100801d00e60ffc1f683a102c218940b7cd9b1b3e1d3a0b4c01d1c290586064801d00e61e3c1d383a1035a01e416b8a051402367c03b86c10dfa256c48f88d102d216dc37186e513d2276c067816082d317bc00e80730f1e0e94a05870d0e71059e360801d00e61e3c18386ff123e23441cc87010e76138463040d184ba1a12064c0c901a2197c00e83a1220243c40abc3a3003a0e848729405114a20548c58efb014e39ec096813702763f2c7b5925f21f5041e5008a5d01ff099456940ef8baa001c2ff40eb8d82055a068c3a3003a0e848728d9f019206b432f807307fa0e9c00c802107ea15c407f807b03aa0a7438589eb2162128c083854f01a21f5c3ee836d062a534c6ae80ed285a442c20f80eb01de059c42c907482cf0e8c00e83a121ca107c1be90b100e61e3c1cc816714ba09e4530894b14c6215438786370a0e21920b3c01d0742388c85840ef969e2cec31d8a4c81a30ff41fa801d00e615c407f80c90032008403d89eb020e153c1d083a707461c2c6cf81ad074a03445a78b3b14be1f9c3848d5d149a50b407740d187fa0fd400e80730ae203fc0648019004201ec4f58107035a03440ba896c81a3007403985710742367c1d383a502f2297c3f3898f095e034457b8972820f0074039857101921f2c3e187bd0a8a137465a85c312f605c44b640ff81fe00741d081111ed601cc2b88d9f035a0ff41fa85490962094c068c01d00e60fb40688b5a81ff00741d081111ed601cc2b88d9f019206b41fe83ed0eee1dec3de8e0f2216076414690b101fe145c87d81071df6029c09e8e7a820f0e8c00e83a121ca4ae487840ff874200746cf80c9035a01cc3bd8e0f03b215c41fe83f509621e542a540ef8c76442a074c41527f64ea2073c01d00e6)))) (q (q (ReplayFast.packedGroup 6 0x27e20a809f2aa6229c3498dc50cbe155421a41c98cd600f420a839d26ca0bb442087f709be223445583ad0a7210e20dfc3d719f906f65b68abd1f7d06ee2c3865c832b19ac0ca4175883605d20dcc93106ea1d140dac9a90a31066e95692fd14f5065611d93228327223423a419187ae10545828599007a1d6c32f92e2831f4fac11c91d511c505e6088854681cb179433d80e482ef10541eb803d12d64b8c1d78267134905d648c92fd195905c69b28845195905be453883f26c905a622c940a82cf1bdca52416584424ed20b0c56d27f5055e3ac8c54826713c48f8842f1505048e2008aae820f13c498340d18ae6034207fc3af199e222207dc24104322db207acbcd01ae393a075c4dd0192136a073c1b30362061437386bc81c7177c11b951d2251038615482ab0fdd0366373830f0599035e0e4882481a709049c740d18eaa10d404fc201013d033e8ec91ba8197022c2808b0081931b8c5b440a59bfa13dc03e40a38e6a19b4051845d014a18041f283e7087e2cc428940a591f223ec46788ab07c6144a051c66d11be0eec1ea858d2a32542a04bc14f1dd901f605c80472502048c950816301ea0ce406d4073a5fa557a02dcaab015d00b600c81cd03a200ba015c019170a4c2c3c440278dae11fc1dc4021825a276200ec3dd27a9006600e83a11b36008400e807304de0062010c0c90032132c0648019003a0e8426283fd07da00aa00cc0c9003a01cc3c783ff07da0e8c0108019004e028c01686f700b6133403e861f0fca50542598773158228b425f86bf13be2e3c04b80a513162a2415b8b12814b00b437b83ed07fe0084013807d0c3e007403980190fca0e8c06494150ee628b402d84cd0f1e12fc25980a315821afc4ef8b8f0dfe2494485891d012e1bc401686f707da0ffc010802700fa187c00e807300321f941d180c9282a1dcc516805b099a1e3c1d084bf0966028c56086bf13be2e3c51187770c5620940dd85ef220243946cc867509220dfc53a40978192016c0138019003a01cc03e87e509660e8c01683ed07fe008430f84bf01461bdca0a877315821afc266878f145a288c41281bb01f627b459580eb23e501f60168021003a01cc1d383a30cf6172a02dc02d004e006400e80730fda383c3f3402d803203440648acb005a2cec03b8256805b034400c8acb01b20322013c1690041006600e807300321d5c010401980320fb4010801d00e61f2c3e686f507fa0e9c1d083a31b36009c2e58773158204cc015c5170329009e0688b6b003a01cc3c7802100321f2c0158a81270a247c468921106022dbc36087cd16762d9c1f683ff0c3e17bc35382bb161603142334019819201dc010801d00e60e9c1d180190b9619ec5e24019804e0064068898301962a02013c3a3004217bc068801d00e61e3c1d3802b0cf6172c5b58b6f16e2260c360870f0336259200cc02101a20074039878f074e0e8c00c802b0cf61f842e5802716d62dbc4c18b0b16761b044b2895d08d900ae1ff83ed067e189200cc019004f008406880c9003a01cc3c783a7074612fc25687e30cf6172c5b58b6f1306063c5924019803a0e8400c802b01c23daa010c0c9003a01cc1fe83ed074e0e8400c802b00fa01dc052802105ae2a9c8e080e124f6009c3f08543012e3d9a013c3a100fa032402d80210b6a062c1d391c1014a2a9c16b80d10cbe01e400e9109074601cc2e5867f01a601dc3158e0f1e121e3c013831b05ce4e144e4891d019e27144c7802d12c500861d281ad00b61bdc00e8073074e297c068807d0cbe032403c801d074244241d1805b00e60e9c2e5867f01a6008406b80e3173d035e01380d100fa197c0648079003a0e8488483a300b601cc1d385cb0cfe034c3158e0f1e121e3c4e18f31003a01cc3c7802d14c6290c1ad932a805b0074039878f03721c3c99b402781a201f432f80c900f200741d091090746016c03983a70b9619fc0698f09020d008605280c9074201dc00c801d00f200b40108a01067e09ec07f81b517aa3ce2010c07d003a01cc3f080c900b60e9c1d185cb0c56383c03c80d10f1e00845b08b9f140a2e2c5a5836502ca2e64a824021819201dc00e807300f21e3c36080210dfe2594184895a804301f400e80730fc2016c7848019005600840648027074618bc068865f00f20e8488483a70b9619fc06980d700ee18ac7078253123a271400e80730f1e1c3c99b8a4d02ea258a052c07d00b63c2400c802b0042032401383a30c5e034432f8079003a0e848848073074e172c33f80d301ae18ac707878f014a38445b989d3141628e451287d706ca05946188a3481af00741d09109019201e400c82010422081c05295ef1ff9034e06483d5003a0e8401683a3215242ac20a843d114e229440688950a420f1c7728001014e398c09b93191ad63d4ca68900c80b700741d0807d0192197c06883d50746034c513829700b642a48558415087a229444a8521078e3b9400080a71e9e398a02dc0d116d6035c5b786c100fa034c064807913f20c24375801d0742197c1ea80730f1e0ff41f683a301ce0df43f087cb16762dc428e850f21c243b46ca8415087a22ac4528857112a09dc1e386ff037a0d9402d92c881cf034406b807d01a6289c14b80c900f227e4565826514aa039c327868481cf034456580c9003a01cc3f380d9899a) (q (ReplayFast.packedGroup 6 0x212c4378713042e18020cbc3d700b24fd40408505082a0e746f780ed007a16642f08b0505c22244444888d028e20c43fb8815112a05fc10585db05da065c6bd94210a424f143f78199269e536c1f4823f047a1bbc22582fd0e2a13ba0c9c3d70bde10541ce81930cc6175453d852b114e22944fb888b03822a3c75a9389007e1174948812b1d81070623e898d169a363c76a88931d81064e2f780ed0bc202b459440e18146064c07081c122de03b488d83031232205c41f936520ed0706056819322de05d486b418f882234720a2c3d7082a30ec349818f060a2292070c0a3032603b407080ad06360cec48c8329102d038605680e081ff00f41eb80ff031d03860a2817507ae01649fa80e121a5051607680710ad215541eb805927ea10448b9943b22cd01c61eb805927ea00f4a2b8dc500e2051445388a51116205444a83ad075e465c9e28593038222d48ea85c085533e540958ff48393446c8844171882a05c20c9c1c90601063e20a83d7007a4b8a070c3d701c2064c0c7429f9dc23bbc9b28f1e839301bc076829f05520b1c0e482a6867b446c88042a7814e0a9a163c5730eaa1044112868123321894af082719466145a0e4c3d70eaa104413882c70abe434c0e4909c865b157c8b342a9815a0a7c154832d0ad2157c88d9106865b0c6c196833ba23642c2196cd89114e0ca641f9365064f446c83a431ba236442a154c29f082a0b1c2b4855f0552436c0b8909e858f0f5c6e288a71116063a154c5690abe45b2153d11b1df50a7e2b680e0831f1d84116926f00621822070c4110ec22ce2051c2c7054e063c05180e1055203b420a82e5053e396c1f0820b0bb60bb436782d5063608c47528a691d5d0a7e14f8e7a863b066c71c42a9831e028c16380e105523ab45c88e5a863719b439a944f285d0c4e2c6852c85530b1c07082a70aca063c0518e4b27fa229440a82a885db34148cb42d78222292a163c18f01460384153856501da33bc6758e09015639b41638e5a854f063c0518e9c81c3063c75580a385da038416b840d054e03b418980a306362e442ed82d5176243645d090d2863702b483340a380b2159420a92b90ce24dc4ada821127ce22940518815258604fc18bd0a521464d8c84e4313825e0c2c0568fbc86171594ada8fb2854f0b5c07082ed01da0a9c0538309815a3bba153c565082a19c49b888a7114a2254153827885af038417680ed05ae0c2477d830b062302b4858430b8aca2ffa184cd991b3a159405590b1058e41d214fc599053d0c1e76780ab20190a467608a8f1f390386176830101c203b41488303815a435a148c12f081a016420a92b922de3fcc148916527ea0f54ae182cd82723e4a148c2452142174ca0681a1840608d40d0881684f7094432a40e186020bb4166910901c201642b283d7053e00f49ab945700e24fd445388a5028a222c40a8895075a465c9e288ef0521038620a942f114a2054a109197112a01649f380810aca0e741eb829f007a01c4a4693c50b26038437781c1116a468c46084e5161209ec8f742cd80b2159481483d705d2515c9fa812f027e0b32180c0a71e390bfe83b8a8f1dc50bb616d80ed22ba0bb417dc0ad21990bb60829096828f198c02c841507ae2c149fa8889102a22549619197284214849e281470382460498a884e85cf092494642e1882a0f5ca8642db814e3c4a163c415073a19c49b882c7114d0b5e67b829e85ab020420a839d09c24b6c8c542cd9e863e9c5499052854f20fc4fb8211073a05fc8ce934f0b1a0a9c48182c707aa1bbc37883c2858f20fc4fb821102fe176c8ce94fd298a4afc9a780830b22165c399823309c649f215dc42f26fa2a0a15bc237256d0a5e2f1886c84f717742e0418f831e0a5c05682b704f50aae452881505550ade0558e090aca0ea41eb82e928ae57cc0978e1d027e2a4c71842ad802a4b82155d2ad1cb50aa69568e38853f0f5c9ab803d25750a5eaac818e851b02dc08782f6831f063c151827a850f20548c54285825e350a141cca3072e0db44504281885e4dec13fd1ad043109ee73d840b23f234ba13cc0a71dc109c60538f1e831f0f5c13880ed007a063c74e82e926ae387445380410222222c1d6845d123648120c7c0ed007a17941eb8413031e09e49ab88a711160ebc2c6822d0c4509e62f283d7219a029c789805927ea455421780e5247209e48b0418f882603b401e862b07ae105432f869315364b8c452881504f60ba4053827f025e01649fa818f21a609947de427fa3923af213dc413014e3c4c02c93f51af645541328fe684f32294339869284e303b4138827904f639b4076827126ae229c13c827b107e4d9472d427b85d247247ae9357114e20fc17493651e9909e675682e904ef47247ca418fa6ae229444a881507ae01649fa8099232e14840c793c484e303b48af83d704e24f448664271914e20fc8669365212d020e04192ee84db19f4136426f8436548a091c12314d109b6111874b264109a609f82310791006600c8ca081e700640794101803204020e1c0190385099e00c91b084cb006492942638032334a130c01924fd096600c928884af006438f425380324c6a122c0192351088600c9244835300640d442198032101a017c019005d07761f0921e83b319c46b541d185e2006c98b409f8ec2027a0e6c0412a7d) (ReplayFast.packedGroup 6 0x8e65f48ef0807300e497f421d81563c4a091c3bd00e1025e0918411285602341de80968383179433e9251247210bc7e4419d858a01d406f4123811a03961de80e4823310bc0e040e789f60862072c071082a01bc07380e50232067467882390156494472d8e091d56176c09782d51c623a94217821d0b1a16bc091942f0cbe19b475782a70eee126c576804c8247229c45289f7102a465c9618231027e048c757866d296908e62b284151cda08742c683b11d564fcc72d421d943207e62408d2e833b046403880e701ca39ec17482b31c39066e114940e823301c40738e9d01cb02b408c80e5033604bc2b2819d0bb656d416a8fbd21a613f449b856521620aec8da9456833b419c02c812f0aca17bc31584150ce20c2c9b893e7115622944648815232e4b0c118813f062e4274a15878f0e6a0e1421783f10d162b243dc419b815a24dc0cd83d71a45066e08c80e50c5609e469180a71dde0e7420a92f9114e4afc27184e50bb6020c4528895107e27dc2b28671233a53f410385950a1252340018001269e07e41e3835d28de1bbc16888768233039420a82db00b204640cd83d51206163417d86710339066e07282db0232103410e90cd15ca425a08cc0ad21f60f5c866867115ca04640cd805927ea18ac20a9323087a229c452888b102a225483190711e9650849e28521047200ec9c4954b25c5066e3389062823301649fa8415087a229440a90951af64b0c90c8fb081cb24dc0cd80e50aca0254926910907ae0ba408c9457025e3e4c09f8a931fe50a9e27e952c81cb457420980e503ba43ea072c05907ae4fd48aa826501ca3f9c8b081410ad2515a0e0c4fb0bda08620cdc19b249a3c720cdc937015249340a7910881cf01c407381c10336382474e8ead0aca0aac9fe423fa55a4bf414a4217865e1af20cdc937033506761af90968337085c040819b0aca04bc11f92b927fa229c452819d102a137c96192ad027e0a9c05682bba1620ba47ae42a7925a3eca11fc56500b2442c7fa83d705d2515c9fa8f95027e2a4c8b3419ba1f6457c1eb819b212d085e78f8f131df64d5c45380ad1dde3b841eb883f13ee198c20a839d056e4afca7e80030a122a6a0e0c0e700e210540e082171d563a747568e09243e0f5415592f8842f01c407381c11d3a3ab473d8e0905564d5a0e0c1c1081a085c926916f1e3a4ae410e90d6842f07040ee915c83830704926916f1e3a4ae418141c19e26457c87d80ad02ea4332073c1530aca039c0538ead01563a942708e6d1b12229c91b8e5a836b2a3c73e40e7882a0e7405380e702a63ab424c8e3125b234ba0a9c0a71d39039e03880a70862022420a839d00de3a740da80511d5633c475685ad243e26e405583d51cda396c97c866b010a177c11b88a71156020c43689051c62137c3218153245e1d9403c85e90452154c22780e6836b029c73d80a71d3a10541ce82e926ae229c7568e1d1cb6177c04192d91c61038687f866b2159028e17a82ef02b62a2a038c0a3012e01c40704191845e30b2038c071028904ce0958e1c80e30ea403780710bde06d42aa85690abe3abc75280ed273616d40c885e105c2004c7048e6d0cbe04cc12583f119f506d62f783d71b8a229c452888b112a2c145478df900b24fd4a2b93c51c8a04fc24684f1085e15b42a5407180de3aac076840f00e215542b4855f1d5e3a943bb88870cf6041c09989792a9d01c601e840f19d633bc1eb862b0a0a10541ce8dc500e2229c4528e09111622bc13380ff075e0eb426f84f71d4a166c2c98e31028604ac462949f0e2e14d207fc08904c62a3a070c097014603fc07041a18336396a0bbc20b1bf503fe0a283d701fe3ab4295831c81ff0f5c2f78ead151e14ac6fc40e18146025c0a280e1012e028c755805907ae4fd4752806f01da3ab40ba80ff0b1a33c4736856d2b0e3abc2b494570282561471840e181c2028c04b814481c3025c704809701c205c60558e6c81c3025c07680e11d59051688d8e7a81c305c472d40978146025c07040b38342482a04bc06f0166025c0bb8059028a446c88093f527ce19c405687fe82ef02cc04b82a6828f04ac7de41458822021c2788253085e15b454185eb0bda06d204bc62b082210541ce83d7012e020407680710bc22c141708555028e223410585db07d22cfca6d409787ae17bc03780ed007a16642f08b051a2622344548dc50aaa05140568096828b104404384f104a610bc54182c6816701bc0e08217028a357c7c980ed223602cc881918b103a215c0958ff309ee00fc05693b5216608040bb818f221d05dea1394d48167368c01c8411010e094c2b685eb0bda41dc4d4817f12ea02cc7e6414580b218ac208808700de0f5c9fa8177047e01c42aa81450cbe4594208808704a60aec163c5eb0bda26a4a51423f80b20f5c9fa905309e210bc2b693fb114a371434985690cbe04cc82d417780b20f5c9fa862b010e01bc13180ed00e215a40a2865f1bce45a40568d271a2e434c100858d213a05fc0bb42178382085c8e481c8842f263402c83d727ea45941168dfc83830a9c0568d5f032f053c78e419384024ed2070c0e10146064c153831b01da2e44193419381c2028c282841507ae064c040805927ea065c33185d5033605d453d852b114e22944fb819d102a22546bd9421278a112424a88c1117a))) (q (ReplayFast.packedGroup 6 0x4d407281bf027a0d6c87d41bf826a03940df8f6a826b01740ee80e5026a04f487d80e50066026420a83d7219a0c1466a41358132039420a8f6b1eba0f5c01b8cd5040a3d3204cc06f01ca017409a80ab0132571c0e483292212079c242833e865302acae381e700de0d9c09d89471bbe0ca20e4c0e5026a02ac03780992b8e0724072806f026a02641a54367827643f219fc21b067d005e00b8e4e86c702acae39108813301740ee809922160d6e0df80e48133017410f85e50cfa4b4c02e80e5027604dc1ad836301ca06fc04c436381ca06fc164435b843e02ac0f381cd1d75070605595f107ae3bea04cc05d0cfa087c0e0809921f507060f38043077a0f546cf9069003e018c0308b49058606bc4128b8d0542575c32a4099825e016433e805d0bca196c9fa8099114a04fc0e0923907ee24b209ac135223604d41acc31d22ba0d5e09d80e486973e4c09e915c868f120408880de85a7214c24482d2863b077402e42ff81ca0bfc82b4135863a04d402e80e5026e40747b5431d826a039418e809f21ae17c4850433ba03a017218ec135013e068217fc20505fd027e04f80e4861704dc0724135826a0c2c18bc23901c90c2e072813b20b24334182c205212d08fe10290a2826b03940d08135036b04ec8af41a1832e442209ac0e50472039402e83d70276433484b8135040a19cc3fa91610b1a048a0a2c13b21fd04d6072813b006e017420a905728962a6c09b858d08ba306c41340e9a7f2426a072c0e922360392074c0e9028a04d404b8317034105160a280971d56025c09a80e901ca01bc02e8cf10762561c757823f1cb5051609a80e9012a0c12074c0e52236025c70480e9063a17bc54740e9863a02ac04b81b501d2025c0a28ead0cd639b20a2c0e500ba40740a2841507ae0394074805d06161d542b9833b270e117428d433b812e3872185c68902c31d84610414580ba025c1d8413581d204d2083c40f24b503a6072809701d20ea40a240e9812e0ef4aee80e9012e041c02c93f51d49041e18580972be103a604b83bd2bba0cec217834701ca041c0b08097064a10bc074834682c3039427880971cfa3acc2b48dc502c222921a3c097061602ac70440bb81760b4c42994cc8617025c704833b012e0c2a074c0e509e215b4074433f9c9e0b1400b433b80ba039404b83b10bca0cbe114935e86534d34169885308ed0c9e2408a18852f02142758296824708a409143258cda3aba18ec0971cf50c6e2ab949a862f0ef4aee430b829e39ea182c305012e38240ba8e7a860b025c73640e78bd2039a181c5df28a100b6016862e8603080c72f42fba6ca3962176c40b15b1041e4438107027e12344c292c285773a8488d8e7e824719ec9f640719f6e3d4c92f90ac80bb0ef402e807081f7176c98e405d80ba06fc076812301f6082415940fb827600d4047880b102a048c02e823905764b0c8cb8231231604b402c81ad082a37747f39155008a0f8404582ed22ba2f8c84b80fb22bd0bb61f09155006a023c40688a70bde0ba4367916114d2457c0b593fc8577017409d821c847304ec87d4123a23604b47e5925f2af9017604b805d1cda03b411c805d024604ec866809f87ae027a11cc12307ae244c02e83a9012e08e45f7905880bb0ef402e807081e31d9496e405d82460bb417d80ed082a0f5c01b81d92492083c408880b101a281c9c08d6b20b21fd43fb8895114e197c33985930b36065c02e856512a6457c7898ddb22c245542f284330eee0aec92a865304623f9c84b85bd02fe07dc1e383c3064a03c48d042fb81da105409183d7006e07641079059013e065a176c41502460f5c01b8cd50263083c0764123812e048c0988e6c850f4da445641318262048c16d4131a23642c4091c12301da492440887f702624d941439074826304c48858287824603b4143911b249220443fb9365056704ec84b4287824603b409882870636457a143c28722de102c8fc813d1f290a1e20a92491016204447d8035073a19c46038287214504d604b8eac826304d420a83bd02460acc07690b11df600d492480891016203445788a705da43ec17d91010ada098c8848c070ad2443492a813102363daa098c1311f950bee219855f280a301c32f8673221244342f2840f244a099c02684df09ee1d94abc8fca85db04ec09142e98cda55aa148d25f05210ace091813522360aca170c1371eb90ace15982db8276433216ac12d1f790ace04b82b307c252cc168d26b1a5d0b1e09d8f12856703b401a84150bde301c0ec855507aa1b3c2b2855f0ad23c4c8aa916100be49547f3812b1f12120438c9069077224cc9979278855719cc726428780fe176c43491c6826b03b409a8123050e42c4924880b102a482c1934287a23604d2134c67304d104d60918135219a03b4924880b102a482c84b42698ad2306209ac12304d242c409a8fbd027a0b5c7ae426982460a1c0769249101620549059075082a03b4924880b102a482c15582b3102a016404d8231213a09a485282bb8bca24f2134c3e122e21b3c2b882688567105407692491016205490582ab006a301c0ec855507aa0aca134c77704d10ace2f786cf082a4274134877721490aae10780350ce6158c60c4287824603b49248287101509a602c8815112a026c13492c283b3084c0ec42a7ab6a41ca13cc5db20cd) (q (ReplayFast.packedGroup 6 0xeee3c88cbc8297022c0a5426980d609a21d7c45508a2135a1d6c0fd005d0dd6215837529590eae60b83ab197e1ecc63d43ab8f5a1eac3d28c78874f0f4c25983ce82a30544a0443a597f614fc65f879718f10e8e37c8d3e86ef1a7c8a6437586f60ddc32c43679a92470c65c879d18ed0a6e641846119960a6c3d28c88867b19f412492dd06de0a82134d47700d224aa126c20f05ba0da48fa8350841f0d3c1a6830d23e9076607290c082970b3c925413d826e3dd2087c12d1fcd030e246853080e3106c40a88af17024e3a020c13d1ee9008602080a70186010408781d900e20084055824d07be3b2c088806b03da0c3c67f410f81860084a9a40f1861e07b2061c0211d2501c607f9117004303b402080a70082052c134810f004204b405588ff00be0f7c495848d05aa492440688a7101622bc40887f71026083c25285e51fda105c2af94050cbe19cc7fb8fb31222057c450823123c20f9c0784021821e0104134814b00be23fc1ef892b00d6123425280212492202c4578071067a4812038c05f086602242f284170abe527c7e5840b008a48bc88d80c2804301040a5810f015604ec0108137025a446c03840c3a4d6030a087c04104d2456c0a5806f015602241ab8e311d3a56e427a83df0da201ac4d4812b1c3a3b2c08781ec86af1414902426986ae052c07f9014829701041b3826881e305fc107807f073618ac45180f10a6614c42f1823102961db40fb893f10ea27421b3c1d900be0f7c368806b03120e0c697426984d20102078c0f1114109a60ec8366808301046af837500830a8c134804122710c2e1858e7487430f7c495439987be505a134c2a304d10e1e20d81490abe14ca134c26906eb28ec057426d8ae61352134c269058e3824134c26911fe09b420d806f04d210ac03280411d3a03b48aa8ddd0abe04b47f3837507aa505c49585c7093a0e1c697437599fa281c10790cc808309a409d842b00ca0f7ca0b81391c3a04bc02083751c610e0e02082c284db01bc136838321f50e1e02081110172214c9754383827639ea1bfc04106eb4a4c161426d84d210ac1ef8c0104da02ba155c6bb05550dc66d6812f1a7109a607f911706e203fc78180ed21764204101823504d20a8c7434269806a4924134880b225e20549c7813f028205247ea936322490dc651d80ad06cf03fc1a5ce8705db04ec88f426d88160bb41a5826d0b450d8e11a939111490d6e11a8149288d0d66412865486af03fc743434b808a0f842388c32817f3fec05f802e868f070c0f6433b845252020ecc40f09ee099a07fc0ff0cfa179469e81d881ff03fc0ec415781624c0a07fc0ff1abe055a18ec22d25a5076e207861f0d5e145a07fc1d901fe017488d90f081ff023405781d9063a0cec02e80ed01fe0964207826709ea13cc04685e50ec208a41978d270c4a502c01581da86770cec18e820f03b2103c02e8cc91e1a099c27b8c72867f103c3b081070d5e187a19dc1d900ba450404680ff015d0ca66908d1f0d7909ce45d958883af075c1c182728503046414040f1886604fc05080f10a690c7602e90c481eb161c07a4317870a159c63b41d98bde076402e9534861704ec87641db85c61bcc6b68dd52742076c182c20517d50bfe03c807513cd0b2e5f5826b190e356464442c3811602e401742ada0a2195a10dc1351709085e045929d043107660ec805d229107660ec91c902ad078603c81b083b30174a8a40c38b1200bc22c80c282af0174749402b88660224327802b06f6016a00cc267003231d209ac2eb104a2132072c1391ead018e0458062813f15cc0ab4063817206b4028821b058a0b4c0fd85a7266901862f489a880bb018402e806303ce086c0e64061826a018204bc67f035a079c021821b07265304118824704924acc0be928d28864dd2030c06300c201740f385ef012e086ca95409781ca018403194dd2af9018e04b806300ba0b141a3409783b2025c04f90b083b3025c03085ef039342c40a78eee812f018c1ab809700ba039403086710426415c0e0c1110382044480e86b3173507061f0848114a60d1c50c81a705590686195872c82eb446c84b406380c604d607280dd827604dc88d8f8880c70374858806101ca10540318b7720ea0376031809f80c2039420a83d7006e41640ec923c80c7018cabe80e48133203441f88dc80c70184072841507ae17bc01b814f03b23142030c0630132018402e81e700860f842408111055a0372030c09900c2039488d834a81330394030836300c7027c88d806121ae0184031809927a2229440a89190341027e1ac806101ca0d9c03080e5013e04ec867409f80c20264335817505fd018e1eb910880c3027c19d805d03920f5490f83d7026a087c0f3809f013201bc04b839d038243ec6cf8059022241a4156801f00c601845a482cb025e078416182f70b4a3f2c88081551812406410b41c980ba077409a80990392025c0e090fb20ea33d432d413580ba027c80e831d026a0f5c18b413581ca04d4182813b21590c1604c80e5082a06fc09d9070826b039416d80e5006e027c04c805d082a19ac54d944b08ba163460d409f8616017404f813506b6453c7b541c999fa039204fc0e5026e3d7402e809f243e0f5404c80e5082a06fc7a6409f81ca04dc04f41bf840a340204fc135013e3daa09ac05d03ba) (ReplayFast.packedGroup 6 0x2ac060860f0c22006405386f30dea36046dc8d69060a3382060c01b01ea017c0ac8089004216ac2d28043085e008c2f2937b009a0a041ec877d0c3a502c05f807b251a060c017849b08a6030207ac01b01ea183c0a5815f84ca0084217802301fe1794043826304320dc41ec414b81ea045633e80ae821b008400d842f004603fc2f282191b660f6207ac0210b56169400d810101e9040e0d280bf07e64c82080c5e5010e104c14040f5815e008400d842f0bca4dec011804d0efa502c07f93b3081e406402040a1821644ba00dc0210452006a03bc2eb06de0dac1ac405ba62e052a00dc021003619ec31093a507e6179434e937b004604d41658773281602fc02180770826016c3e387cd072203d405780a10052040422984d681434dec09a80431ff6098401693170cae0bdc050849f020503d60e8928c817f010c0f4819f017e534a02dc021003619ec2f2869d26f6188401193a505961dcca0581352332016c23280c1096612e43f640c188b60304ab8405b8042010c03b801b0cf6179434e937b0c42008c9d282cb0ee6502c09a8413233202bc02f807b01ea1fb426184b7022a016a07ac0af0042502c18f84c9097a016e22d810d01824a140af805a80ef008400d867b0bca1a749bd81e70086188401193a505961dcca05813507e646641c99523048e55c4060807703ce548c1238393251a0c847fd826106a101de03b84c5185101de946870926e9006e010924d00ee006c20780f50046008407f85e50c4e16342d285ad0b560ccc1338f9b19c236446c0939f183a35a200dc021249a006c03bc2290041006e199805f003603d4010807706760a2c1cb836d230501de07f802300ee287c1a64077a25e0ddc2ba83a513fe0d42015c5e5036e20140dd401b804208a400d8a1f004216ac2d280f5004603fc2f28077066610cc2ba8377225e00ac60a83ab072e0c341a7402b8c1e00aa0a5c8250295069e37a87270d7a115422884d8829717941f5860f055901de089884704d9006e01082290296006c03b8079004216b401182cb01ea03fc19982670aea0ebc0d3826b138212a426b81cd23d1052e01085ab01ea008c2f28ae102260b7c16e814b0c22013432a843304a1052e01085ab108e27fc07f80230b1a16b400d83d502960b2c2d280f50bca0d2415f80ae8037008c165802101ea03fc2f2827b04524c8419984330aea0ddc127912f00360e9406b8db4849f093c0d3d12302763a3200dc05f0042010c03d8023059615d413380ff01ea09ec11485ab0b5a16942f2912f065609ac167810d0036069c1a7433381ea02ba080c457020101067438041223d0cae9cf8d90859717941f5860f009909ee2d5804315c227fc44d811305be0b7408a807b003e017c0d7861104f50afe13382cf034d09b615f8348849f326464b87911929069e2198a1f0e560cc4175824f088d052e6708d911b5636b40a58dae81eb008c01080ff0bca19f4928821f27661a74310840f0b5604d40268789143e1adc02181e70aea0ddc0d3826d0512195c2d285870b9e06bc178801b0952135c07a91e884db0eac89741a793fe211c1a44101820212a20d0ce87021243920a5c0372825008e0d6802280db0f7c1364023804610ac03283a3004201b4207858b0bca0cbc59685ab1f36099c057402380da103c010842b0bca19f4900937b004216ac207858b085617949d981ad0e9238a47cd940b1352008c916406d8042052c0d3924d0676048c215828b00da079c0d0826986da016a036c2290bca06c40cd922b06820ccc3c9948b00d9069e0a581a704d200840f38065045201e403a892b06561154165833d0c26492c133808724c90cf603280210bca188c1ba841324c90cae0108043045249dc21580650746162c1f182cb804208a42f28793015e0b2c1a642698856069c0a58065078600841148043085649dc03283a30b1617941ef9417093a0f9499286490e960caca45872c834f00840a58043045249dc12d842b067a07a41f441a18042010c1149277085601941d194d303d2079c2c58079282e24ac13484a707ca192c1f6414b804206841148dd9085617940a5838903ce069c0f4839706d22f0c306834e871310ac0a5833d06da0dac1c4802107db493402d437786ee1a7c2b0913682830fb477c81411f910fb60a481431d850cf60108229008654e40b4c42b00ca0e8c1ef806b16a1052e01082290342052c0f381a7033e0cf41f691cb02d10fb63a5832b06910cf601081e7067a078c0f4842b07d10cf6ae08259015d052e01081a10b1616ac021814b004208a40219539085601941d183df1d9601ac495807b093a03f4946940b067a1d2c3bf832b239610141a443e980ca0e8c1ef8068877732e41dd8cba834300841f4804300ca290430c83ef08560e8c2f283df00d601a4495849d28161dfc0d043e980420f0616e82df0086019452083f308560e8c1ef83c087cb17949bd862107c71d744de43d989f231a219dc31506750f5e215806b180201a2165c373295909ae5f583a508060f5c165826b0a7e1e9c64543d787ae15642b190c287af432c2ae90c08793157ca6c43c7997a32ec3cb8c7680d301a496082f687870f7c1e64169885601941d18043237a00bc0b4924a87834a3421580650746010c03d892b033e0404a69414b885601941d1808b237a052a1dfc0152971))))) (q (q (q (ReplayFast.packedGroup 6 0x48c7aa41839b1a10fc4538137101a3d84091c123275d059e21f815f885a019c3b384170aba057a061c135023e105c2ae8019015642d43b3805d087e42a44528067085a030a0afc8a50187030c9a488af046216f4491936f07a504d608f80190156035208fc0e3011a105c2ae811f026a02bc1118037087e229c445814a826b038c08f8135011a02bc3b3840f082e15743c780190ec2088c69e869d0d62174c65e8b7d00ba10fc45588a5120a549409b91290c7e16f40af8ec324be3ae20afd3e70482014c1d3906c826b157400c8135006e05647798d8d183204dc10080a11ec1056601b84170aba10fc453880d11164ebc100814b9aea516c5f341359dfa36949f38001026e30647b681238402028208fc01901aa038c333806f003234f42f485e71be204b44d481071fe9038e2ae878f003215d407187670cce045665e950f12d2032606483aa81ff04ec86840e3803206d206bc07f0cd2108c3b3878f003208dc10280e301ae03fc27682291f41043611b80d681c719a421180e28217026448041039ca64d9471f40c3885a019c333855d08461d9c45588a52692241445785bd22520f4c1f380c28203026483640ff8d62311207ac037087e229c40693f92145035e2ef80d726c903ce65e950f18ed035ea0c8642804f009c42340d581aa035c86240e79a920d9c07387b50f463332073c3671a9232143cd8c8081af19a48a540d58ce6199c86c40c98f161e1416e86a5022503062b894fa817f0fdc82440bbab5a02ea01cc085007102f610581bc8143201c23540798f1e1a7a03bc6f90191016e20788b0804f0f84013404d88461912024c41909cd01060408c04805b17bc5f9402b803249e2012d15b0925008e2ed874080430204354401b85e60bbc12881668033008c01080ff00361d5c00c40218042493402080ff0046006c00c8021004a0224015802d017e03d2016c02101fe008c00d801900820094015802d009a012418a8282809b10cc2f28bc301e5012630a8078805b183430c804c805710cc04485e50cfa087c1258bc30682196414c931f017e06c2012c04101fe008c00d80190042016c21780bd0086009401681e3014218541a0859f005500b60128043005a18543098048805b08a401640258c36183403b80bf004a510c1cb40bf8bca16942d5860d0c320a0205ec05b085e010407f80230036006401085e50cfa087c02181e705120d0432b8587035d028611483410141016e057804101fe008c00d80190042087c0f3805b00f30d040d8405b8042079c021821f0cfa010407f80230036006403b931f068206bc2c382890ca90106010924d008203fc011801b0032016c1318691225d016e07f80230695012621785e5036206cc3708a57004a0614073827e8083008492680210092453c010804901fe008c020404981fe008c00d80190ec215d402d805f009200840f4804301fe008c00d80190e961d74897808912aa035c309826706ee02fc03c802f08b2140c05e811f114236cc942407981fe008c00d8019004225540c2807901aa030206bc377017e0d9a06ac07500f20cac35e82ff089e1372060cc9518e21e74636405b80b602ba050d2090bca06dc2c382ac80b701240f380208083284c020404980424934010804901fe008c00d8019014218545a4922b0c26179402d808904ce010c0fd81b10dc2006c197819b01aa36cc167405b80b602ba050c04901fe008c00d80190042179405040bfa63e0dec1bc88a081430284114832f03364c3c98980d48143104c115402d80861794904862324562d241f9825b005a0ab202dc04901fe008c00d80190042179433e821f24020a84904922b16920fcc124931f0ca6010c016404981fe008c00d8019004217942d285ab0c1a1864024842f0502022402d80d70cae07140f382ac80b7179407f8023003600643068619004216942d580490502022408080af004203fc011801b0032186c2f2860d0c3216942d580490502099408080251476393c06a40498042008c07f801b003218340248619009a4934057404d8bca10cc133821b0099012607f80230036006430680210c3616b405681e705420924123804907aa57ca024d31f0c36183405680490b5a006c3b081e7015615d41bb95f3225e0cac1b3928d13fe2d14932401b80de36a200cc0230042179400d842f003219ec3bb804d0245006601085e50032016ca2940198042016c9d980a1003602fc02f801902b20b8c1cb40bf8042016c9d9801b02be02ba02dc0a10036008402d80c1017e03d602f815901e70cec1cb40bf8042016c0608413015d016e1f980210142006c01182cb0c3a1bd43c1877d281602fc079927300b60efcabb8331069d03ce01083f30036008c16587830dea1df4a0580bf0142183c30e85a50816104c021842f01fe179405582890cae161c47581af01e649941ea81a0818319f410f86208143006c050867b2b6d028607f80230036030401085e501421e4c04482630695030601080a10bca1e4c08a80ff004600842f280a10f26187c207834a8143008c06080ff0142183c086912f00f2042a050c01b085e008c01085e526f6013409a877d2816040c00d80210b4a16ac01180ff0bca03d430e80a1050103d6010801b004603fc990840f085e17949bd804d0efa502c80c85a50b56040402040c18036008c01080ff01ea) (q (ReplayFast.packedGroup 6 0x443c780190aea009e65d80a901421e440138cb88193026400c80d481531e3c08a40a18f1e03241e340998aba00443c7801904460264050876701e602a42ba40a18022088c05080a988f22f9a050c0990022102c3c7801904461ac42ba855d044630b43c780a1071e0a2414c8c5917da02a41dd8341066e31949388c6b031a07bc80440a9908e26c42d48620814315743c78c77078e0d9c3ae8113063e05cc5ca409980de006433380991be204040ac8ff5025a3ab204cc0111762006433381b51d5900461518010802b432c09c8f5a802302840088019002a451474890c30cd20e148458031846e081404c8ab4802b02a43338419006200440508015081e15a4037876101ae041cac282010452117417c847b0982043491d861f0b1a03a42a682951cd639640b78e4481d339e48578c0d204902a60188011002a01bc00c91051d5237a4050812301ad00c600c80110142050c00a876100620a54453880d107e222c0748e6b1cb24d9472283b102c100c6008811e802b02843c785750032004401880a90cce02bc00a8295114e203409a80b925ae4cc40a28e6b1d360c5c1cb828b04d1051609d93af14ee432a09ac1351d3604e470d4135827604dc7c340a99d5204ec8ac40a1826a028411281ad028a28dc5f080a926020dcc0b182f502b105161128dfd0ec234f46ba8b2d041e0934ac64135802245040508011026a06b43b082231a7a35d408381010d3a17a42f380770dee55441e5805d1b5d04060d682230201050e754812d1fe104d6050840f035a00443b082231a7a35d45f382f90dc648ec23e818719d1047e73c812d1f9103d62078761044634f48cc8270814302b4008914100223a94008878f06ee15d400c91670cce088c0798c2d026e04ec7c380a105320a2462c90950c76082465b90470b76393a050cc7702e604445ca4031802200c474d804d825e38ba018c13b2c0d005673c813b21f10046018801500221d848c981590de60432008c04d002a00c400881350ece108c0508761020e561426080d7040208a408680f52b5a047a086c78f05c60bbc37a83970535035eac281070f1e1304ad68761081e0064358810105820a6a050c0110062005402681350142108c3b3840f0452035c07ace671caa3904334810c81af035c2ef812d1f5d028609a840f25a6174c05080d788461d9c1cd856100fe03d47dc80d71f5d04d600c8e97003204b47f18dd31ba20404091c201023f041c519833e8203103c3b0810725a6188417c86e32475005601880110029030e24685bd07a100560d68761044634f46ba85e9018647240ac8b2d02ca0bd4177820f015200540b18be1066102866728e2b014204ac70b40f589da050c62540c39aea34f42f385e904461d842078e93026e2f9c17c847d0dc60ca2026c01121e100c63c785750ac2004400c80c3009a1d9c0188413239208b43588cbd0cd20762026c019227a04ec74b91c9009903ce3c780f3197a0df44b4946d0756316c15040c3815a00c2026c019227a04e47c14031ab1e00461518010804b22ac4528905115e0132008c0110ce6097420b855d006201740578025280a229c455880d1116241446480c30ece057ca7b872f01d20c0c72940e9881e00dc9d782010c424664a2e40c38ce6501445288af04ba0e14057805d082e157400c80f51d16030c20780190ec20f7c9ea848d0956527c5aa8e3481871e3c0798c770eca1d84ac283bb1c6a0c640a1839706da2eda012c01104ba19cc0188019015e01740378025026a01743399405114e057c0804025811201742078673082e157473f90e91b4a3034216902b026e04b47b68fcf09ee00942e482188063004433984170aba1e3c00c8575167a2d041c2940502da31dc4538767101a00c40618ea1050e04e471080e904020cd41558e5f03ea31aa074cb41167a0a1c12e8c2d01d20c0472540e9985a0b1472f931703e207cc62c8e5d18d5030e01b813b01d100c60a28e7e8023030c08f8011054600c2029c01921b100c600c8e71015e105c2ae805d087e057c73240118156004408f812300a6105c2ae843f114e222c11281650062052a029c011023e048c061855d0f1e00640b3876700a505b62ae878f02d9014e20780190ec2088c69e869d0d62174c65e841700ba10fc45589050c8618fc2de805307323802029d3e70482014c1d38e5282cf105c2ae8e0d087e4f9c45380011116088c0a540118246030c03780111cc635fc0acc31d045a28cc5f340118156004209ac4170aba059c7394011803215740618123026a1d9c08f840f00de1e3c0ac82250d6232f4112831d02ca35d45f383f90bd2179c0088077097e01744d483cd1b2105663b384171bfe052469e8e510ba60904a0f80d2826b39fc05690b48247030c2ae878f003215d408f8123026a060c0ac41358aba1e3c09a81838ece05b665e80f30f16484ca87878512d20e041bd8c6b0e1a0eac0b68bb6824715743c78183024505b60a1816d13a201745ca8877097a132445f8caf10ce329a091c123015a105c2ae843f114a20545a08b3d1d4238341438149271e088c61681f11cbd060e3b38114823f030c00c811e82b3434473891c902723d8209ac0a91d59047e333811f02470a8c738411f8cce038e0568eac8187105c2ae801901c6047c09a80c302b2060c02e843f026e229c0af880d1b02) (ReplayFast.packedGroup 6 0x12e0259612813f01942b986d108560e8c0dc404b831e137c025407f86be23cc00494e4801b00740069109001a45740068197013e024403f800d02ce584c1ef80650aae13840a480eb1b1245bc49590a1091a08d41c388d9271d03ae07588a4813f003404f819680e701cc6c440ef846a429a04fc091001a372c03f816722e20b342ab84171bda027c9b5916f00e610fa04fcecb07be0194035892b03da0b7418a815909560a3203fd149001b007404f90fb013e01fc00e800d012203bc20b8671280e229c270822720ea081c51592be81ef3bd4ada906c81df024403f809f003a00342708671082e03bc05380e881df19c4a0388a500ba13842ab84172b6a010483690790292469c21585d300e103a62da8edb276e2d5c965409f80fe02440a7809f2bf23c4a04fc07f0122003404f814f01d213841cd84170ce2501c45392bf114a0f7c77080eb93e60faca1540e980ba155c091409f813e053c03f809101da08442cc805d0ce2447c6eb8f130abe50140a493f101de22941f385d30296457a04fc07f012219c467b80ed280e084445389f71116181428892c680ff00748789139029e024403f8f0c80430e6c010407f884a13840a4807f21190086010955e80971094076804b211901fe8ba8235102e0272025c599007a0e6c086400d8096003400e807f013e035602e8e72813f017409d90e080ff012c048800d029e01fc1cd805d1d0a38042ab808101aa394a03fc417006e017407b8c0680970034048809f029e03a489c809f0122084c9d7800d0736053c03f880b102637dc025409f803a0c2a025c4e1149e2c64451400d813e3a7404f800d029e012c04885570289027e006804b0122105c01b8c070aae053c7898b77212d003602586710122007404f8e77280e22940068dff023e3942006c6711cee501c45288af114e155c20b8e51107e138495f800d256e08c41ef8134813f012c048801d027619c420b95fb280a301c4538005006604b47b38fc701724ac4838404b803a0244878814f01d63a4a00ec04b003a027c0b3c05d2255012e0b3804b12fa059c00e83db2b862e8a0b3d11b003a3aac00e94b282b3019449586d1093a045203dc55722b9007688d801c80d33b44ada8ffe803b01a400e809f00f6024206ac05d0ce2176cada82871e0101ee206841707c247e4481858d0abe4fcc02e907f02723d1a034c01d009625f400e809f0122105c2af9371114a22bc45388cd081a351c2c693f3132a1b8c22e80a707ba019402580870ce224dc2d985770da215fc5f2804f00d252dc058807b09c20c6c24684ab095e319406a87330a620e7c65c82a5270a1bb4487415780ba4202091cf03023756d484040f78aae447a034c6711dbe35bc5ed80ef2135007604f811b003a00b602e8e86803b01144be801d02363a7200ec0af0122027c2ab806907ba19c420b94071156229442b88af026a00b400e823104ea07549e184b7032101a608d809f012203dc057804512fa105c2af9371115624141ee8d0b0b7a01bc33883a900d20aeca358e5681ef02bc270855707ba01bc3388417003a342c24685bd280e22ac4528857115e03dc09a8231039e048c1038e5f00de01a2091c3dd1a16007413a81d5278612c42a880692419046e04f86710122105c02e81230236157c09d8c0d180e40c4019812d1e7610247cf411b815e01144be83dd1a16024404f8123042604ec0328157101a492408d812d06fe3e8a0abc6712b35048e04f805d0122105c091855f0276301c01983a9223607047b94123815e027c048813b082e157c60393710066229c406883f00de446c09180691f1a23747a5414b885601c20a2ce09028756d472d4135a7aa5484491411ba4924bb479f405181120f6c02883b7076a16bc08d412580ca114c227873f005d048e1ee8d0b00ca41a4034848114fe286208fc4e10bb6227c00589348237456c15880a8822b297c26a40eb9e1a10945bb908c81d3380c74180591d1e03a470140a9885a019c9ea8d0b1a8212ac258857f015203aa04fc09f22360f84ae19514813f563c04f914c822720fc0bf803902ae4d3a086c0850bb652c443540f7884622bc46385332976463a074c89f1ca9036640e809c81af3a64787842516ee424a06ac6cd0d82319a03dc0f701b201ea048d0d322ca0354074914122d244040a78f190122032606b8b2d29ad024602e91251bca379c880867100de33dc2da80ed0422032461a916701221b4406b85550372535a080c90311be342c2bf91d681fb019425880fd03524f0a074c0d52282017489283dd014e3c6449094d701af56d484e40d5a2ca3a948a080d501ad039e1ef875900da0e441c583d681af44040a780371e32049484e40d5a2360352034c06507c224ac252849d08563004034847f09622bb49e1837529a501a61f0842b180201ac4ca8a1907e20f041ba806881ab3a9409d9154819319c4108859901dd02a612b84ab0fc61c940d38218814315cc08d4021903e008204cc0d5002240cc00c855d019202a43b3878f014225a404c8011015e017c3c7876101ae039c1a0834318ca30b407480f3031a2fb418a899081e7413409d8e4a81d316b40f0921e81af25544d8831f18a5028600c855d019202843b380a901ab00443c7911b0ae9009e3c78026814301740088019014211e4896810724d20aa2050c0c90aba))) (q (ReplayFast.packedGroup 6 0x2ac05388ff03a2081434283c9087e00740f180ff01560f2421f85ef003a057c09d90ca804f097404280af04ba021409088ff012219c42f783dd12061a142c6801d0f1e01e42ba9371114e27dc2fe872f004d0486042825d015e23fc042809104ba17bc1ee89030b1a1a1400e807927e6426cadf812081e712c45324085814e23fc04295570276361a042c3dd11fe029c12e80850bde04ec079800d212a07a410540f391fe0f740538085027619c41d491590abe301c606803301e607047c640859a1616f433880851d42395cacf821b27f9021668585bd0ce215949b888ab114a241445780850baa51ac320822b1cb102169b888a5115e229c41f86711cbe3aa404285db050e04d411895a880ff08d403f919c824715940914181a80a4402085d19d29fa1b2415b946b03020ecca00400d82160032072c19f047608d4851406787b64f5424e92690816019c216808901ca0eda006c4190cd606fc006946a845708c409a42258cd63ab2111d4372925088612e865f0ce600120f5c20129e9065611d80810cd6017420c839b27a20654a26901b1156000402b890525c62a6c0f585950b1e50042228ad0843751d4a35421782925014452881501a5083e0ce88a4809304fc024420b8d0a0072102c419082e4352030c6810eaa56042b986252332578428b858100c107ee00c8eac83eb426400c909a83e704bc7d941bd841205fc90393ae81cb06f4072415b83d20072051c15b014507362ef81cc80e3157c03841138416044a0f7c01922b9056e27b84ff082210a4250856d16424d2c54192a70571028e20880870852128427880a30b0607bc10c89cd06f628a40ad82f10b0907c6406959081eb1a042b980f483df15b49f040238df2008a04cc65f1d4a02647574133826638c203dc07b22ad07b632f8667003907a614a866702bd078e738815f1cd5078600c90d683b3197c336801c83a3197c3e9801c833b20540ce41cd848244a20cec149039a067201ac0351a1d073e2ef8606839b18e49c741bd980206f20e2c981037506f620585a90379070e0978ff2837b48ec10b41b780ba06da0ddc4170aae480a0dcc8a713ee2f4c72d417782ee37e20dbc019225506c678380191e09067627091a680eb2d8c4fd903e802f0b140ce80168053089c01f82c51a8a06c4014807501b5035e06b892c835f017485c41a9919a27dc5d9831323cd069e75482fb1c89069602e8e848123105c048419f9dc208dc78f419b803244b20cbc8ff1cf100962ae80248323027411a823b1cbd063602e911e830f1a2c00c8688830b0a7c0764103914e20fc081418380ba38fa0b7c41b082e381a012c025087d0566572907e828f08d411d909a828319ac896410191fe42ea078c8ff005903961e6941d0759030620080c115d9027e02e8e8a8123106c78d405180ba4392027c065007e021c76581110172070c06d822101e1007600290d7009e050404f800521b6007402e90bb081a0f6c0288100809f027c88d804f000a4332027c0050122012c04f8141000a04e4206804f1eb9024604f8141000a02448608ee9028e42dc206804f01c9051e1ce8158813f00140a0809f219a436c0508f5d0296051a0b6c48d02c5027e002810d0122001404f90c502da060c7728ad527ce002c0b741838aae13841cd818316524dcc0428ed883070e6c2ab84e101024dcc86c416f810241ac143416d82c6123485881c90736105c040814904f24b520b1c0650741027e04f8005012242ac85b839b029e3ba40acc149083a13849618817257e41820a2d06716da03b20a0c0051cda0014057810d22360b6a086c14f216103665019318813f00140254071842a488a025c05d2175008e37b83d0803b4314002c01d00960014884400d87aa16f46854005800a029c06c805d001a001403784110ce20244025801d0abe03dc0118eff2b6a41ea011c573013e09545868c58800b01c406c80910096003400e80af000a4074326400580ba047c02f8089082e157c9b888ab120a01bc0218671017600147408e731ca20f7c0738d0b1a1239fa002c117082e4dc4453883f13ee203433885050426301c0868003000a3d149f991c7052e008c9a786c90e7608cc9c1946e823f456c6c8410d84264bb2074d4d302d101c603880a701b2012c00e8091082e03a42af8e7b0ce230340968f9c81d319c420b822f0abe5014453810d0ce228ac0748e511c8e4fca074c671180e30349b0956f1ff901c6057800d01b219c4025801d0122356c100811f02ba05040388b0d04aa2eba038c14507ee100426f855f0ce2105c9b888a500e203a208fcd5b040213dc0a2811f029713dc0c741458822021c20b855f00ba19c49b880f7114e46dc4fb85d30bfe2ffc9db411f9dfe01cc888410d8422084c71e40bb817207ec05d40d9803a43c4025c0d9032e0244006804b01b245c46e5961302ce104404f916f00e7157c03940d9829e03647909613001a2cb4025800d012200742af86710b6a33dc2b98cb081b3012c06c80910abe56d485240d9812200340a7804b2c2615cc20886710abe05245db815d09ee3472025c04b2291035e95092970d65012e00680d9165a02440a7800d0096035a06cc091029e00340258f0f084a0524822803d0b32424c11a94b101b1012e025814f1e1903ae2ea8354816f24b495080b702c5012e0258b2d2c25) (q (ReplayFast.packedGroup 6 0x17447f90e8800f2cb42088d5b0402029c02488ff1ab6080420880a700a20174331856d29462ce422e872f01d63efc6a680071da1014647f805d20be403c773824100a21664ab6404980ba13c40008b0d009223fc000901f01ee41b477a8555017a1cbc59c404980ba000480690a91dca41742148b6d24ce20fc024408591fe013203dc06311fe000404f805d1cca39cc66e8cdf029e3804a57819480c723fc0344051902a20f4a9393ac809b0004028400381aa0006026813b000200640ad80630442033c02f804d000601bc04883dd1256008c88d93ff091a455c03d8417280a3034452904b115e04dca4f8f8b05a63fa2031c06300060784000404d8006000400c804d014e3aaa026c05d009a000c065806f000200643158e0b00ee06c2026c0030196000431580850361000e026813b0002006403180cf02b6046c053811d009a036410981d922360ea409a84170abe501460388a71156000c01989f7107e215c096813f27e64d3c95b94fd0b1a1b241ae946f01fe21ec9e1893903aa52541a9413f83823d2a09ac001019e056c08d80a7023a01bc88d806507ba008c4958045094a03a40a89606823b013409d811c824b0714a03411d82b60364026911b023a411c20b855f2006301c9f980330b1a0c9c79f411d809a0364000801900c6056c0ec911b24922034453940522a90366026813b0002006403180cf02b6046c06c81d9009a01bc88d806507ba008c49580452196418c20b9405094a229c074811d02a23eea06cc0010032018c0ad81d9009a446c09d90cb20260364a02404d8236033c053806507ba0004495848d004601bc022813502a6056c09288a5115e1294074940902a204fc0dd804c824b033c053815b2956049209ac1250ce2046c06780a7000210ac52d85c707ba018c00c815302b6159475280ed082e501410888a7114a06a445781350009056e47f811a82a7033c88d8152826b4d0409a4125819e029c0318e6c819f033c08dc11b0276024208dc02d014e017478180cb812a032c067c08500c6000403780af00ef10ac52d85c700ca0f74011892b008a01da065c0cb036e0002065c001023610ac52d85c7012a021403283dd004624ac037804502b601de043840d1206237c2d7812500ee032c067415b812a018c057411b8122056c2b2805d0235056e02e8063217503f604680ae819f570c07e4085800210ac52d85c707ba018c00c8045019e1034057406380c604ec88d808503de0002042c08500c602ac88d82c681e723fc84e4085810a04ec031408580c606b4000808503ce02441ee806500d6008c9e1911b01fe425c2c685db041a03cc32f866d22c20b9c13740f3820617fa042c063083606b40008019008a02441ee8065085624ac011911b01da05d410a93190bb6204440687f7114e0ba48b0867f010a03ca090c603021705fc508934f03320bf495595b08207106c47d88ab26a205ac21f40f38d9e2a9407640858ef2129404240ef8abe3062048c05d2236447a031c001003202b40318eaa810b07940b44063800202b4055806911fe058c0b7848d00c638247528149110213840dd800b2a36234a031c0ad004f446c74e4001a2360174000911f00ba018c00080270276029c745406380ba04ec0138001010a024405380628123029c20c80ab0aca3994744866b1b12229c45589f7107e24141d4810b1ca502160008027031602ac053807d8aca39940818d88804f0004013818c80cf019c076406383ba38fa013c06300020a8c01340798cd642ea034c05d015a3a1a033c1cf2101018e03385650002017403190bf1e0e44c4ada908480c7017403385650002018c85e8f051b1201cc09788a5224e3f5c40a903f027e2a4c09c8f7680c70174033800100c63c0c206942b0aca4ff4453883f00ba01a4adf807880d301a4807407996da4202033c0ad00c70004013c13b00590006022806f004e01e409d806f008a0004013c067004e011478a4001804e23fc000806321ba3ac48b58221014e501479188a502922054077938e80c723fc013800100c6029c342815b1d4d018e47f802703da095447f80010aca009c0578685003a04bc3c7857518b2018c1fb8139145e021403e815d1d8e2eda042cebf04763d7a031c3dd11be240c0328a5b079a29fc0794027804e018c05588ff0122021410e915f2442038e84b81cf01d90216031807980024572031c13b004f02b40008eab07ba0b42000c07911fe024401385ef000207641e4843f114e23344fb80af0d0a0074031878f21a2432c77585750ece05245db93b91979018e2f78685003a0f7446f845d00c62ecc86a40638bde0f7448186850b1a55cc00e400191fe01e405680e300c645647508f172b9650149f388a7000207c484d406381c602b447f807907ba0194011808524ca03fc2c681210cc617540af93f1041a04dc0968f4b00c63ec20afd095122e3c42090c66302bd02160bb80e311fe01e4042821522aa157c09041778cc6038c05688ff00f2057e74d8e0502923274a0240e382be04ec071415f827623fc1ee806500f202b40af81e70aca4ff445290691d4a067409c8df482bf04ec03c88ff0122198ca1788a50aca04840568ea5033a05da090c66300ca0f7497b858d23760ee407f83eb08ba29941e6828f053a525a07fc06507ba4152042ced3122e400a03cc0270bde) (ReplayFast.packedGroup 6 0x24473b942f114a06740cb4091815a000c0008e5111fe021473c8201255d0216003806f081e0182036c4f703b5015e13e935880a3106c00081cf20e9013602e804b8336001a021c03520f100ce0fd8006801302b404240078012010c47f80330442001c8b290a1280a05241b14043800e059a019c0330086001c7c9812d1fe6497ca594043826e00ce003803321ad00260048a8f000e3c72012c667004900ce05680071d55002600380012211001e0218671000e00cc60f880d114e501402e8a8f001254ea021c00700662a3c004808d0086019402583df24ca0444999404b80860194003803300de2a3c004800100960f5401181c901da23fca1893191e323c7c406841702c601ac45384a5280a0ba432f813b1e4201b410e404b800e00cc004844112260142021c05d00662a3c0048f0280670004003804b00ba01c408f805f00de025c021804d085a0f7c1e684a5006603a40a88137011a0004096813b03823caa019c091009a23fc04b8001000e012c02e8071023e017c044825d0d0a44140028c0b0066015c7b64097809619c4000804d11fe027c04b8007009600240009249025a04ec81182911e71027e09b8006812f203445381808123001c0258071009a23fc12e80010c561a1400281e9220101c612e80fc80af010c000812d02763f3c05d90fe8097000402580ab0219012e0008efb0013001c20d800916ee012c01b8c070abe03cc0ab404b800e002420d8b7700ad00260038095011a02bc004804b000e01c40f380971d96019422083d508560f3c2e3808d012a499449580f900d606b401b841b0046079c02188ff2a6e564440688a705d205a49a384b7013e10fc32f8091017b04dc7cb409f8abe535c8b4867f00db0e5403640978012079c0258ecb000e54bc48b953681230e542e687ea80e300240f3804b000e3b2c000957c80af000483a40098096001c038841b006e017467b80ed1f56085498c8811101620344188815115e229ca1082e9012223fc84e923f0292157c0048057271e20bc0cc82fd03be20cc8e293970a6e14d4224849681234c6440887f7106223ec40582150a9a00dc1cd85db037a08f496286030a12042a036c163093a1b44a14806c80e301c402581ad000e106c00080ed2632203445382e9220256ac886940527fa197c88580e7047101c647f804b809601c4003805d0836013401b844107aa4e7c8408d03041a56448968811101a1fdc45382e9012e44ba038c00700ba0004038900f21521ffc4894071835a001c02e8001206a0244038866d21ca420489280ed006e33dc9d7923f0bb604ec408805711f620c43fb81208123001c02e80010b6a40d40488095011a027c32f866d21ca06848408db301da44b48978cf7086e176c0de842f0ae21ddc61582310cb20a4c06087530fd1027e02e8103013e110467b8d2917a6420204fc00121c901c602e8071006e1104694809f224901c602e8001203e01c4871409f842a03ba048c05d0002439422094311a5101ee208899c80a300041838a8f1d99012631f80c30a6d001e003804907362a3c02880ad03b201ec0488417280a229c04f8b2d1e26138495f8ee0813f001c0248051015a07640489405114e01742af84170736052404f80bd00e656d48409097024a12340b190a2817b433427092bf20cd027e596807a802f089c00b409180f602b454790d301923c6203dc0ad03b22a3c67b807b01da501445389f717a63b8407680ad03b201eca0288a711164b1c67b89f717a6229445788150abe105c02e839b010205249f39421271e015c04884e1033a0a1c092845f0a6a176424b83651182230c428894504863d0499b4091815a01ec67b81d901da501404888a713ee2f4c84b409181da02b454781d900f65014453888b258e117445288af13ee157c02e841719ee00fc282841103264bdc302872f16aa05740488f031e3e3b14a7f816281235014453888b258e33dc4fb86050d964fc41f3855f25ee22944578815082e00042da814917724e3c29a818706ca1e3c9ca407b815a076454790d301da3c6451f909c80a30124547800700a23a94704855f028501460d68e6d00a2010c0248a8f03ce01ec32f8663064a3ab4016842b00ca058c0b483df268e0e343bc9265096e1faa03dc05103ce01ec0168e9d1d96324203dc00700922a3c02881e71d4a05bc6788e09005a052403283df1d96157c21f92651c3a229440a812b1c6213fc72d80d300f63ab2028c04900a20974b0940519cda02440d68049273600042da8a8f000e05bc1cd80510cbe198c75283251d5a33c47048e9d010200b41ef86d102c60524035848d094a127496a839514be04542f98c7f096e05cc5cb4091835a014432f8663064a3ab4073802c80a30144024939b01da06e4a024051800e3a92024c0070122021402480a7013e157c028409f80023be459690f9057a0a9a024c0a70002027c024855f017a4edc9f98eda817b157c0008bfe81230244042409f80024402048c001062102160008e7a80f71b440b194370962565a028c00118210126000841708363be2003c063000e02140a788ff0092012c02e8122809336140d7805d02b23c02003c06f000e10bc07880870822094c2f584f10ada2a0c3af400780c601ec59680070092053c02888ff0ce2012402e90371e0e28fc842405180ba23fc85f40498002)))) (q (q (ReplayFast.packedGroup 6 0x4889404d800242da025c0011b55012600090208087000481e403580024042019c001208900c60009000805b000481d402580023cf2011c0011c81007e0009042802b00046aa400d8002399a004c0011d25001e0008f0c80070e140184001800e006400480691d5a06d40048007003201a475680031e3e02ac86c805d225a0224000910b1be201bc207800d275e202c40688ff07be22bc453916727aa105c2af9405091a197c339949f22e63fd43aa85731a2e57f437180a8801b0024003801900d23ab40018f1f015608fc86c40098012005400f8023004a003415940258046002402e82ec8047007c004801500ba001c011800d2a7a04b40f48fb3214a13dc02d4023801201740968fd5026e497c7ba401f801201c400ac009000e006400a805f0156017485d83df085a50740968fbd07060b8200ac0031dde005410e813b001100560018009025a3b1492f93328013002405380150cd6002420c805d1cb63a1c47f83df1d4a342ca0285bd0435005600480a702e20026003801500124934003866b04ba000c00c801f11fe3c64a0288a7107e061200fc05d00063c0a00ac003061200267048003800e007c001809500ca005404683df24ca044400480192a5d007e02e8009009500560038003249a00cc004c095001203f40038003249a002401688ff0069002600480070006087c0f38095002a04241ea802320d2007c7274023abce000c80e8009000e01bc2078003043e018402e813d11fe02f43338295026e22ac7a68f91120a073200ac009000602b400a80070006087c0378001081e0184ab4805d000e01bc2078003043e018404f800903ce106c000843f115622940968905115e04dc0118ecb24be3f0a011c05d013e106c0008f631ede019447f83df00863da200ac00102762e6c84182c8801300241cd80ad002a00b474e88ff1d4a06ac02b4015800e000c10f80ad083601bc2078061005a3abc47f83df1cb63a9412080248007025401180fd000604e40038049002a006413b404980460b92001c001000e000c32f804d0022013c1cd8023003200546f7805d083602042f78051009201941ef80531d4202bc8268de122b2021c01f803d029207d40a3817f0406027440b881d103620fc14b885711aa47840fb83e7070e14d4246836107a21db49498941005e02c400781d700a9014e04a8003002a008c02680510002001c32f8011003208948b9916701221d542b9814904aa039403d815d175901460038023002a014a024c0070032050485f4023809204ec00a80070032457c027841b0092000400380030cbe01340088015081e01bc00c805100ca0f7c01191730eaa345c2b98061025a182c100806d1fe9014602e8007003244d412f80d0809b0054026404f802a001c00c80012215012600380ad03f60056024813b00290126031801500a2000c335841b2026073c83140158092000c335806300a2001c027839b00ce06ac73591c90029019e001866b00c6014400382a31cd1013e001866b00c6014402e80070032000407080791cc604bc7db804f1825018e001806300e60e6c033841b01da073c03e81ab213901f603180510836038a039c0630276018c039800100a2106c0e7907080e7018c02880010276408a033c06300ba106c07681cf26b9018e05680090736018c02880031d4a06ac74e4051800619ac20d807300a203b40e7906680a301cc0018667083603b40e790a500e6014404a810907aa019c0328023000e01bc07a405180a201ce0038d5f000619ac7368049000e000c0568099015a0124042820101da3a949578e5a809323fc033804880a301440764049800619ac02e88ff005a02b408040038006025c039800700fa0a8c02440af800e00642b2855f22b1025e04a80fc8123001c00c832c8093012420d800700323aa40a49405114a20540c8407d8092000c029800680e70124026c8ff00990126001809501fa001c1518049012201cc03e841b000e0064ad0843f114e20fc0d3407d800e23fc15180490006017403e81a48123000c024809108360f2421f88a500d239a40ce8e6a8123017400388ff05463992034c03f2b5e001a024c003012a03f40038d5f009201cc0484049800e000c6af8e6c806b3a940398e6c8007012400180ed00d223fc003801922ce157c01a90a280d3000c02640498006001c05681fa8007000c02480690836073c15940579d4a3a7410794048093000c02e841b000e0004024813b2062019447f83df208e157c0968149280a3e8c04b953107061d9c0888057209d000e001841b00d203b40e78c0307aa019c47f8065006e106c84e855f025a0524a028c191f66025c100813724be1d9c0428f5080cf017420d806680d302b420d80af087e229440a806911fe396c752814901a502be056855f012300b447f8ea4809302b40c18e3911fe085c722404382921d9c0244003800e02b402e80190002000c73f90e9205623fc882855f0085000e20d8001000602440e7813b20e2106c0e78001025a3eb409b925f1e89027e000855f0ad243ac47f91068123000c02e841b000e01bc0008d4b203e019447f83df204a157c0a49405012e04ec3b3902301ea40b2001c0ad000238f4056800101223a042b4800300ca106c47f83df1cf205243b38295012f22ac4528905115e0126aad80488123000405680030836) (q (ReplayFast.packedGroup 6 0x6b4016401b803202540a380f90036060c05e404f85ca01160228175001604ec007812d2b4e0222022c1750276002c00780f309fa569201cc04f028500b61f08045011609141da81192535002e005808d001e446c0168357021d00b6007802d23f20fbc2408095016d00b600580dd001d004e007911b01e5002e007800b09024744004400b805a006400786d10016103403b8da08017058c2468013003203c40a180f71102002c0b9402d802600e405680191746017400c802d00af04e402b405d926e003a02bc05701b2009408280d2807301441ce805d01e2004c07b84e1003200e40a14013a236003e007801302ce497c0324069a4be059a032c13b01e5017604a84211631007608080ef01f603940a48101003a02840348d9301c501360728095014a0076073808300d1003e00780e0802f0fbc06b400f8032003c0ba8009023e005c00e801311fe263403d802d025e021200bc013012a23fc2178227002e50ac01494eb07de0fc4412802b055a193c139401d8026025400e80b925be011c08880db1526055427e80b9024e011c21793310672024c1f8812914ae056a00ed0830025003e00c801d009a02b4007805d015204bc07a405d80f2003c0798063010604bc03e400f8026025496f805d021a03d4270855b084a040c09e8151028e044402380b901b60ad40bc847308ba490c08b839b018a02043598853023a054c08a86bd007a05fc11a86d125ce419408d881700b2074c466882d001e12442478513033202d4550405d8026044402380b9010e1acc9aa83471d960634016404d803a03dc07884e1084a050c1cd8039aa360524212881711a64b0c1e2816d00a1007604a801308fa056400e803908fa044406f8dfd068a146c2b98a6c807302540788143026a013401c8050809b1fe4765401d812a004c23e81590012011c0b2801d02221e3c03283d507be030400e878f1bfa0804208806b023601341c2805c80d735ec40c88970a4216f405f95030a3d0196088847d01be37f459a81a3061e0d14a799449017d00e61cd805929924c72009c01901c2048c09b801302ea00e40358122805b00b407e406183e601ba01dc0590842081c905809d00fe205c0ea858d107e06cc0be92b4807300241cd803b0206046c02c8b2d023a00e40b885d30166045201cc11d02060424086814924c2205c40d882b025602a427b818f022a042c01c80c702f500ee004803b01a6015c596816e807700240328b2d19ee00ec20880951ab60804030878f003a197c04b804d00da2c6403f40978eb234742b984f70a36528422e8c27258501962088087085e13c42b681712946046454185eb23c90186030804d00aa01b407d8a3e80c3019407d806102560212030c059084210441cd816b0292498440b881b11160184415838502f60d6c06692c70061019602c839b006a030c038814900ca027a02ec04d012a03ec58c805d06b601b2035c13901e5019602c92c30226205a009c013005f04dc0914013812e0384215806507460ef40ab83df0da2058c035849d094a004c0a18109010e00fc09c802f01e9004e0ba8163094a12741ef86d111fe0ef40ab812500d6019401f842b0746004c0c880f2802716d467b8013005f10440c4802f12e2088a092ccf7030204920b9c4250102049407b85db02924b5204bc18502e6025a0c2c173030a23fc0c8c2cd031b018c03d808300f106160798b2d0011060e32f807e8303003407880fb084a01fa0b9c175027605ca0bbc4e100f105ce0ba842b00ca0e8c046809507be1b440b19265093a12dc2588d31035a05ca0bac0ad001105cea1b851a82e3021c208825281f7197c337801c813f01f407d8070813b081ca1a40618066044c0304083846a052421284e1013a45d440b404f826a04942ed8082805b03d4016804e810b02140578105013d00b60378105005904a627e92930056072c094416f804a041406c416ba856019c0828042825322eca41812881d303a403480e3046a071a0b4c0010139056e7fd838281db03b40ad806282cf04b406040838106205c97d415f8cbe26d4002415b884e073a03bd5c100ed001612e8004817f100405f4041884e01020acc4f7016d03ae33280ea800300044f74157800216fa0a9c001179105460008dcc829f00048a541478002373a0a1c0011d2905060008dbc827f00046dd413d8002372209ac0011c5504960008e54824700047bf41218002375208fc0012291047600090408237000488c41158002423a086c0012285042e0009150821300047c041038002431a080c001215503fe00090c881fb000486040f98002360a07bc0011d1d03d6000913a81e7000489c40f180023a42077c00121e503a600090de81cf000487640e5800243ba071c00121ed038600090f081b300047a440d580023df2069c0011ead034600090f4819f00048a240cb800244f2064c00122a5030e00090c2818300047ef40bd800235b205dc0011f8902c60008f2c815f00047d740a980023f8204fc0011f4102660008d3a812300047ee408980023f6a042c0011fa101f60008fb880f70004862407980024502039c001229901c6000906080df0004844406d800241f2034c00120dd019e000908a80c7000484640618002424a02fc00121210176000911480af00047b84055800240ba029c001222d01460008e82809f) (ReplayFast.packedGroup 5 0x5fc0fe8323251e0b82002d3652a6d0006014802f00160004278856d082200140228b2d1a3a2ae4024821111fe03a2005c01300020014022800b012a003c59694a308ba03ac02a82d90145003e002804500261994000856d08222ce448c872f102e27dc0f58d5a8003000400580cf0002446c0728005008a2cb4021890700cd001601c807a800300040178015000a03cc000802f001e109429180450016020404a80a5015a03fc03e81010baa13b41cd886d11a62eac05090da801f0004002802d001e009c00ac48123a1003e12e80010a4601142f7801d0292000400a925f001d0056291809502ba0054022800b000a032c0158088802b000412e8045001617bc04a901d01421a1c12a8017003d003e0228005027e050400580cb084a148c2f7815f0036557c010881709d213ac4fb806f00fe53f42c78ac480030014079802f007e0114007839b084a020404a8149165a05946ad8201003e17540008025102e207441f886d120a051426f801500ea063c019401f808a1094291800b0bde007c07f805f0b32057c03f400f807200bc091911b001e040400d812b01c6052c05d4039815a00ba015c4ed0041006eaaf823b003500a600280f2804b02542138168803719a440d88d5103a241421387670ac20524aad9128802f08ec3328bae802b175400d4005805e02b40098029002a0114014807b004a0254002802b002e50aa002c029004a011403d8013000a019c16b89070099001603d804509c20012015c043010600c2014c045004a004c03d86650056109c0978091015e01fc2c688ff00520212015c07b0026109c270955f102e00e401580a92b6602ba015c00b0072148c009807b2abe206c46a8427029a00ac1054039a392009601282a305990096012803911fe062c02b403980f600940bb80058422004c2f7800b008223cc9b686850009009603d80130cca00fc09c8025044e0364041803b2a8d00560318015102e23fc9568052802b090402285d5005e20fc01c94c509fa011c549928101720554157832303fe05f41619355210600547fd4045823e0a8c01740398272048a017c009005b002c0a780ed025a00b409b813b01aa420c044402d80d200ba015c4e11ff1006e33091288027002c0a7400f801e0342005c00b011a013a005c00b11fe014c00d800f07c2004c0168285005604bc04c402b8032003c0e188df08fe11c4043800b081a04644818045085e47f4576857f043200ac26f823100b2108404d8817073a141495f8060805b0164210839d0036006401c80128037002c47f800f0036055c028804b081a00b200dc421009e002c007840d07c2240c2c680450036))) (q (ReplayFast.packedGroup 3 0x440b092d302424a2a006c001001a000c0008019151e038424080dc801b029c00440038036000400f8063003a006c00080ab002a000c080800d151e041c16a4003802a006c000800301a22a3c2079583000202ac001801b01a22a3c01280c9030e0042001c02500e6000c01040278bbe08dc0018033037a038a001c66900050096a53801480470004055813b0019008600e8008802b007400a401f80322a3c070401d814e000200dc001014e005e88d801581e604ec00440138266001e09b812d016100060008006801f00dc01e80228017041c151800d00e2082400587f7102211e49d7810080170a8c00680710412) (q (ReplayFast.packedGroup 2 0x382002c0090022001c006801701c2003c0058131011e20443fb813b01e6497c27b805b2a5e009c00280308017000405580ff006a002c01180f28027446c0fc401180060d5c079847d0025001e0008007151e005c070400780120194004901d000e000c237822903ba000412c80ab09ee561402d856d030e) (ReplayFast.packedGroup 0 0x80a7000600040028a8f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40836 : (runProg 6 (evenMask 217) (s40836,get4 s40836 0) p40836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h52 h68 h72 h80 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R (R Z7493 u85 85) u104 104),(R u1 Z3 1)⟩,⟨Z1095,Z4304,Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z5450,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2777 u38 38),Z6892,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3615,(R (R (R Z7601 u52 52) u85 85) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1231,Z4452,Z1231,Z1231⟩,⟨(R u108 Z2158 108),Z5747,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2900,Z7000,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z558 91),Z3820,(R (R Z7759 u52 52) u116 116),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z4594,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z6146,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7139,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z842 1),Z4102,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u16 Z1616 16),Z4722,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u121 Z2519 121),Z6460,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3253,(R Z7269 u104 104),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3410,(R Z7523 u104 104),(R u65 Z27 65)⟩,⟨(R u94 Z1135 94),Z4344,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1971 37),Z5479,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2801,Z6915,Z2801,Z2801⟩⟩,⟨⟨(R u72 Z334 72),Z3668,(R (R (R Z7627 u52 52) u85 85) u116 116),(R u72 Z334 72)⟩,⟨Z1249,Z4490,Z1249,Z1249⟩,⟨(R u108 Z2201 108),Z5786,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2929 57),Z7025,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z665 u78 78),Z3860,Z7784,(R Z665 u78 78)⟩,⟨Z1446,Z4626,Z1446,Z1446⟩,⟨(R Z2381 u78 78),(R Z6204 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3137 121),(R (R Z7169 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z918,Z4204,Z918,Z918⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5215,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2565 u52 52),Z6558,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3273,(R Z7312 u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3521,(R Z7543 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1164,Z4378,Z1164,Z1164⟩,⟨(R (R Z2037 u8 8) u38 38),Z5503,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2829,(R Z6951 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z450 65),Z3721,(R Z7661 u104 104),(R u65 Z450 65)⟩,⟨(R u94 Z1345 94),Z4526,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2261 108),Z5851,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2947 57),Z7054,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z726 16),Z3883,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u16 Z726 16)⟩,⟨(R u94 Z1539 94),Z4659,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2418,(R (R Z6278 u52 52) u116 116),Z2418,Z2418⟩,⟨(R Z3184 u30 30),(R (R Z7211 u52 52) u116 116),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u27 Z954 27),Z4238,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1775,Z5315,Z1775,Z1775⟩,⟨(R Z2616 u52 52),(R (R (R Z6613 u52 52) u104 104) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3294,Z7341,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3568,(R (R Z7570 u85 85) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1203,Z4416,Z1203,Z1203⟩,⟨Z2134,Z5584,Z2134,Z2134⟩,⟨Z2861,(R Z6970 u85 85),Z2861,Z2861⟩⟩,⟨⟨Z509,Z3776,Z7735,Z509⟩,⟨(R u91 Z1381 91),Z4562,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),Z6068,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2979 121),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4066,(R (R Z7839 u52 52) u116 116),(R Z774 u80 80)⟩,⟨(R u27 Z1566 27),Z4688,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u16 Z2445 16),Z6390,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u94 Z3204 94),Z7236,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4270,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5370,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u37 Z2719 37),Z6667,(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3310,(R Z7374 u104 104),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3349,(R Z7499 u85 85),(R u1 Z10 1)⟩,⟨Z1101,Z4312,Z1101,Z1101⟩,⟨(R u101 Z1936 101),Z5458,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2781,(R (R Z6897 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3632,(R (R Z7606 u85 85) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u72 Z1235 72),Z4460,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2163,Z5751,Z2163,Z2163⟩,⟨(R (R Z2910 u104 104) u116 116),Z7006,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u68 Z593 68),Z3828,(R (R Z7763 u52 52) u116 116),(R u68 Z593 68)⟩,⟨(R u27 Z1403 27),Z4602,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2335,Z6158,Z2335,Z2335⟩,⟨(R u108 Z3097 108),Z7144,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z878 u85 85),Z4110,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u94 Z1634 94),Z4730,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2532 121),(R (R Z6478 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3260,(R (R Z7279 u52 52) u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,Z7528,(R u65 Z31 65)⟩,⟨(R u94 Z1139 94),Z4354,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1995 101),Z5487,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2805,Z6923,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z382 72),Z3691,Z7643,(R u72 Z382 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4500,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,Z5804,Z2222,Z2222⟩,⟨(R u121 Z2933 121),Z7029,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z3864,Z7789,Z670⟩,⟨(R Z1470 u30 30),Z4638,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2392,Z6224,Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7176,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z925,Z4214,Z925,Z925⟩,⟨Z1712,Z5220,Z1712,Z1712⟩,⟨Z2584,(R Z6570 u104 104),Z2584,Z2584⟩,⟨Z3277,Z7319,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R (R Z7553 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z1183,Z4392,Z1183,Z1183⟩,⟨(R u57 Z2076 57),Z5507,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2837,Z6956,Z2837,Z2837⟩⟩,⟨⟨(R u14 Z465 14),Z3735,(R Z7665 u104 104),(R u14 Z465 14)⟩,⟨(R u94 Z1352 94),Z4534,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2265 108),Z5862,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2951 57),Z7066,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z733 16),Z3914,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u16 Z733 16)⟩,⟨(R u94 Z1548 94),Z4666,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2429,Z6362,Z2429,Z2429⟩,⟨Z3192,(R (R Z7219 u85 85) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u91 Z971 91),Z4246,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1791,Z5321,Z1791,Z1791⟩,⟨Z2639,(R Z6617 u104 104),Z2639,Z2639⟩,⟨Z3298,Z7357,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R Z7575 u85 85),(R u65 Z129 65)⟩,⟨Z1210,Z4426,Z1210,Z1210⟩,⟨(R Z2141 u44 44),Z5671,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2868,Z6976,Z2868,Z2868⟩⟩,⟨⟨(R u27 Z518 27),Z3786,Z7739,(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z4572,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2287 37),Z6084,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2998,(R Z7110 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4074,(R (R Z7845 u52 52) u116 116),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u91 Z1580 91),Z4698,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u16 Z2455 16),(R Z6416 u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3220,Z7252,Z3220,Z3220⟩⟩,⟨⟨(R u68 Z1029 68),Z4280,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5388,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2734 101),Z6684,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3314,Z7385,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R Z7504 u104 104),(R u65 Z19 65)⟩,⟨Z1108,Z4322,Z1108,Z1108⟩,⟨(R u101 Z1940 101),Z5470,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2792,Z6901,Z2792,Z2792⟩⟩,⟨⟨(R u72 Z289 72),Z3639,(R (R Z7610 u85 85) u104 104),(R u72 Z289 72)⟩,⟨Z1240,Z4468,Z1240,Z1240⟩,⟨Z2188,Z5760,Z2188,Z2188⟩,⟨(R u57 Z2917 57),(R Z7011 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3835,Z7768,(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1423 91),Z4610,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u14 Z2348 14),Z6180,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨(R u57 Z3110 57),Z7158,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z898,Z4118,Z898,Z898⟩,⟨(R u94 Z1645 94),Z5017,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2548,Z6536,Z2548,Z2548⟩,⟨Z3265,(R (R Z7283 u52 52) u116 116),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z7533,Z35⟩,⟨Z1148,Z4360,Z1148,Z1148⟩,⟨(R u101 Z1999 101),Z5492,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2811,(R (R Z6928 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨Z406,Z3707,(R (R Z7648 u52 52) u116 116),Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4508,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2253 108),Z5839,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2937 121),Z7034,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z676 14),Z3874,Z7794,(R u14 Z676 14)⟩,⟨(R Z1499 u85 85),Z4646,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,(R Z6242 u85 85),Z2403,Z2403⟩,⟨Z3160,Z7183,Z3160,Z3160⟩⟩,⟨⟨Z931,Z4222,Z931,Z931⟩,⟨(R Z1737 u38 38),Z5233,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2588 u116 116),(R (R Z6586 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3281,(R Z7326 u85 85),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R (R Z7557 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R Z1195 u85 85),Z4400,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2096 121),Z5550,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,(R Z6961 u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u14 Z478 14),Z3750,Z7676,(R u14 Z478 14)⟩,⟨(R u27 Z1368 27),Z4542,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2269 108),Z5872,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2955 57),Z7086,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z764,Z3950,(R Z7816 u104 104),Z764⟩,⟨(R u94 (R Z1552 u78 78) 94),Z4674,(R u94 (R Z1552 u78 78) 94),(R u94 (R Z1552 u78 78) 94)⟩,⟨Z2433,Z6368,Z2433,Z2433⟩,⟨Z3196,(R Z7226 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u91 Z982 91),Z4254,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1815,Z5326,Z1815,Z1815⟩,⟨Z2646,(R Z6622 u104 104),Z2646,Z2646⟩,⟨Z3302,(R Z7362 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3579,(R Z7591 u85 85),(R u68 Z175 68)⟩,⟨Z1219,Z4434,Z1219,Z1219⟩,⟨(R u108 Z2145 108),Z5710,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2875,Z6980,Z2875,Z2875⟩⟩,⟨⟨(R u27 Z532 27),Z3792,(R (R (R Z7744 u52 52) u104 104) u116 116),(R u27 Z532 27)⟩,⟨(R u91 Z1390 91),Z4582,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),(R (R Z6088 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7115,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z787 16),Z4086,(R (R Z7850 u52 52) u116 116),(R u16 Z787 16)⟩,⟨(R u91 Z1590 91),Z4708,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2467 108),(R Z6426 u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3236,(R Z7257 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z1046,Z4288,Z1046,Z1046⟩,⟨(R u101 Z1892 101),Z5406,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2754,(R (R Z6696 u52 52) u116 116),Z2754,Z2754⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,Z7509,(R u65 Z23 65)⟩,⟨(R Z1121 u30 30),Z4334,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1961 37),Z5474,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2796,Z6911,Z2796,Z2796⟩⟩,⟨⟨(R Z322 u8 8),Z3656,(R Z7620 u85 85),(R Z322 u8 8)⟩,⟨(R u72 Z1244 72),Z4480,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R Z2195 u44 44),Z5773,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2925 57),(R Z7015 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u14 Z621 14),Z3841,(R Z7773 u104 104),(R u14 Z621 14)⟩,⟨(R u91 Z1427 91),Z4618,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u78 78),Z6194,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 Z3117 57),(R (R Z7163 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z908,Z4194,Z908,Z908⟩,⟨Z1659,Z5193,Z1659,Z1659⟩,⟨Z2560,(R (R Z6553 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3269,Z7291,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,Z7538,(R u1 Z43 1)⟩,⟨Z1154,Z4368,Z1154,Z1154⟩,⟨(R Z2032 u38 38),Z5497,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2821,(R Z6946 u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z437 65),Z3715,Z7654,(R u65 Z437 65)⟩,⟨(R Z1329 u30 30),Z4518,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2257 108),Z5847,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2942 121),Z7043,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z3879,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u94 Z1531 94),Z4654,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2408,Z6260,Z2408,Z2408⟩,⟨(R Z3180 u30 30),Z7205,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z935,Z4230,Z935,Z935⟩,⟨Z1762,Z5299,Z1762,Z1762⟩,⟨Z2592,Z6600,Z2592,Z2592⟩,⟨Z3288,(R Z7335 u104 104),Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3551,(R (R Z7563 u52 52) u116 116),(R u1 Z101 1)⟩,⟨Z1199,Z4408,Z1199,Z1199⟩,⟨(R u121 Z2109 121),Z5568,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2856,(R Z6966 u85 85),Z2856,Z2856⟩⟩,⟨⟨Z501,Z3757,(R (R Z7683 u52 52) u116 116),Z501⟩,⟨(R u27 Z1377 27),Z4550,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2273 108),Z6048,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2975 121),(R Z7095 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z770,Z4058,Z7835,Z770⟩,⟨(R u27 Z1559 27),Z4680,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2438,(R (R Z6385 u52 52) u116 116),Z2438,Z2438⟩,⟨(R u94 Z3200 94),Z7232,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R Z1011 u52 52),Z4262,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),Z5357,(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R u37 Z2708 37),(R (R Z6658 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3306,Z7369,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z3594,(R Z7595 u85 85),(R u72 (R u68 Z186 68) 72)⟩,⟨(R Z1226 u8 8),Z4444,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2154 108),Z5735,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2885 u52 52),Z6996,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3814,Z7754,(R u91 Z548 91)⟩,⟨Z1394,Z4587,Z1394,Z1394⟩,⟨(R u101 Z2313 101),Z6116,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7132,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4094,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1597 91),Z4716,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),(R Z6438 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,Z7263,Z3246,Z3246⟩⟩,⟨⟨Z1065,Z4296,Z1065,Z1065⟩,⟨(R u101 Z1896 101),Z5428,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2768,Z6887,Z2768,Z2768⟩,⟨Z3331,Z7396,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3340,(R Z7495 u85 85),(R u1 Z6 1)⟩,⟨Z1096,Z4306,Z1096,Z1096⟩,⟨(R u101 Z1902 101),Z5451,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2778 u38 38),(R Z6893 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3616,(R Z7602 u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1232,Z4454,Z1232,Z1232⟩,⟨(R u108 Z2159 108),Z5748,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7001 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z560,Z3823,Z7760,Z560⟩,⟨(R u27 Z1399 27),Z4596,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,(R (R Z6153 u52 52) u116 116),Z2325,Z2325⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7141 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z859 65),Z4104,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u16 Z1623 16),Z4724,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u121 Z2523 121),(R Z6464 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3257,(R Z7270 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z7525,(R u65 Z28 65)⟩,⟨(R u94 Z1136 94),Z4346,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1972 37),Z5480,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2802,Z6916,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z335 72),Z3670,(R (R (R Z7628 u52 52) u85 85) u116 116),(R u72 Z335 72)⟩,⟨Z1254,Z4492,Z1254,Z1254⟩,⟨(R u108 Z2203 108),Z5788,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2930 121),Z7026,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z666 u78 78),Z3861,Z7786,(R Z666 u78 78)⟩,⟨Z1447,Z4628,Z1447,Z1447⟩,⟨Z2382,Z6212,Z2382,Z2382⟩,⟨(R u121 Z3138 121),Z7170,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z920,Z4206,Z920,Z920⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5216,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2573,Z6560,Z2573,Z2573⟩,⟨Z3274,Z7314,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3524,(R Z7544 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1170,Z4380,Z1170,Z1170⟩,⟨(R u57 Z2067 57),Z5504,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2830,Z6953,Z2830,Z2830⟩⟩,⟨⟨Z455,Z3722,(R Z7662 u104 104),Z455⟩,⟨Z1347,Z4528,Z1347,Z1347⟩,⟨(R u108 Z2262 108),Z5852,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2948 57),Z7058,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z728 16),Z3884,(R Z7809 u104 104),(R u16 Z728 16)⟩,⟨(R u94 Z1541 94),Z4660,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2424,(R (R Z6280 u52 52) u116 116),Z2424,Z2424⟩,⟨Z3186,Z7212,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z964 91),Z4240,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1786,Z5317,Z1786,Z1786⟩,⟨(R Z2618 u52 52),(R (R (R Z6614 u52 52) u104 104) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3295,Z7353,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3569,(R Z7572 u85 85),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1205,Z4420,Z1205,Z1205⟩,⟨Z2135,Z5616,Z2135,Z2135⟩,⟨Z2862,Z6972,Z2862,Z2862⟩⟩,⟨⟨(R Z510 u78 78),Z3780,Z7736,(R Z510 u78 78)⟩,⟨(R u91 Z1382 91),Z4564,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2281 37),(R Z6070 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2980 121),(R Z7104 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4068,Z7841,(R Z775 u80 80)⟩,⟨(R u27 Z1570 27),Z4690,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2449,(R Z6410 u85 85),Z2449,Z2449⟩,⟨Z3205,Z7248,Z3205,Z3205⟩⟩,⟨⟨(R u68 Z1018 68),Z4272,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1879 37),Z5372,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2720 37),Z6672,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3311,(R Z7375 u104 104),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R Z7500 u85 85),(R u1 Z11 1)⟩,⟨Z1102,Z4316,Z1102,Z1102⟩,⟨(R u101 Z1937 101),Z5461,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2786,Z6898,Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3633,(R (R Z7607 u85 85) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1236,Z4462,Z1236,Z1236⟩,⟨Z2168,Z5752,Z2168,Z2168⟩,⟨(R (R Z2911 u104 104) u116 116),Z7007,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u108 Z595 108),Z3829,(R (R Z7764 u52 52) u116 116),(R u108 Z595 108)⟩,⟨(R u27 Z1404 27),Z4604,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,Z6170,Z2341,Z2341⟩,⟨(R Z3100 u116 116),(R Z7146 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z883,Z4112,Z883,Z883⟩,⟨(R u94 Z1636 94),Z4732,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2537,(R (R Z6480 u52 52) u116 116),Z2537,Z2537⟩,⟨Z3262,Z7280,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,Z7529,(R u65 Z32 65)⟩,⟨Z1140,Z4355,Z1140,Z1140⟩,⟨(R u101 Z1996 101),Z5488,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2806,(R Z6924 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z3694,(R Z7644 u104 104),(R u72 (R u68 Z385 68) 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4502,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2250 108),Z5805,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2934 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z3866,(R (R Z7791 u52 52) u116 116),(R u16 (R u14 Z672 14) 16)⟩,⟨(R u94 Z1477 94),Z4640,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2394,Z6232,Z2394,Z2394⟩,⟨(R u121 Z3150 121),Z7178,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z927,Z4216,Z927,Z927⟩,⟨Z1726,Z5221,Z1726,Z1726⟩,⟨Z2585,(R Z6572 u104 104),Z2585,Z2585⟩,⟨Z3278,(R Z7320 u85 85),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7554,(R u65 Z68 65)⟩,⟨Z1184,Z4394,Z1184,Z1184⟩,⟨(R u57 Z2080 57),Z5508,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2839,Z6957,Z2839,Z2839⟩⟩,⟨⟨(R u14 Z471 14),Z3741,Z7673,(R u14 Z471 14)⟩,⟨Z1353,Z4536,Z1353,Z1353⟩,⟨(R u108 Z2266 108),Z5869,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2952 57),Z7067,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z734 16),Z3918,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u16 Z734 16)⟩,⟨(R u94 (R Z1549 u78 78) 94),Z4668,(R u94 (R Z1549 u78 78) 94),(R u94 (R Z1549 u78 78) 94)⟩,⟨Z2430,Z6364,Z2430,Z2430⟩,⟨(R u94 Z3193 94),(R Z7221 u85 85),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u91 Z973 91),Z4248,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1812,Z5323,Z1812,Z1812⟩,⟨(R Z2641 u116 116),(R Z6618 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3299,(R (R Z7358 u52 52) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R Z7576 u85 85),(R u65 Z130 65)⟩,⟨Z1212,Z4428,Z1212,Z1212⟩,⟨Z2142,Z5689,Z2142,Z2142⟩,⟨Z2869,Z6977,Z2869,Z2869⟩⟩,⟨⟨(R u27 Z522 27),Z3787,Z7740,(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z4576,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2290 37),(R (R Z6085 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7112,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4078,Z7846,(R u16 (R u14 Z781 14) 16)⟩,⟨(R u91 Z1584 91),Z4700,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2456 u44 44),(R (R Z6417 u85 85) u104 104),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3232,(R (R Z7253 u52 52) u116 116),Z3232,Z3232⟩⟩,⟨⟨(R u68 Z1032 68),Z4282,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1889 101),Z5397,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2738 101),(R (R Z6690 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3315,Z7387,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z7506,(R u65 Z20 65)⟩,⟨Z1111,Z4326,Z1111,Z1111⟩,⟨(R u101 Z1941 101),Z5471,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2793,Z6903,Z2793,Z2793⟩⟩,⟨⟨(R Z298 u78 78),Z3641,(R (R Z7611 u85 85) u104 104),(R Z298 u78 78)⟩,⟨(R u72 Z1241 72),Z4470,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R Z2191 u44 44),Z5767,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2918 57),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u108 Z607 108),Z3837,(R Z7770 u104 104),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),Z4612,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R Z6181 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3111 57),(R (R Z7159 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z901,Z4120,Z901,Z901⟩,⟨(R u94 Z1647 94),Z5020,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2551,(R Z6538 u104 104),Z2551,Z2551⟩,⟨Z3266,(R (R Z7287 u52 52) u116 116),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,(R (R Z7535 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z1150,Z4362,Z1150,Z1150⟩,⟨(R u101 Z2000 101),Z5493,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2813,Z6929,Z2813,Z2813⟩⟩,⟨⟨(R u1 Z411 1),Z3708,Z7649,(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4512,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2254 108),Z5840,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2938 121),Z7035,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z678 14),Z3875,Z7795,(R u14 Z678 14)⟩,⟨(R u94 Z1527 94),Z4648,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2404,Z6245,Z2404,Z2404⟩,⟨Z3166,(R (R Z7184 u52 52) u116 116),Z3166,Z3166⟩⟩,⟨⟨Z932,Z4224,Z932,Z932⟩,⟨Z1755,Z5273,Z1755,Z1755⟩,⟨(R Z2589 u116 116),(R (R Z6588 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3282,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7558,Z88⟩,⟨(R Z1196 u85 85),Z4402,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),Z5552,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2853,(R Z6962 u85 85),Z2853,Z2853⟩⟩,⟨⟨Z483,Z3752,(R (R Z7678 u52 52) u116 116),Z483⟩,⟨(R u27 Z1369 27),Z4544,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2270 108),Z5943,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2956 57),Z7089,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z765,Z3951,(R Z7817 u104 104),Z765⟩,⟨Z1553,Z4676,Z1553,Z1553⟩,⟨Z2434,(R Z6370 u104 104),Z2434,Z2434⟩,⟨(R u94 Z3197 94),Z7228,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z985,Z4256,Z985,Z985⟩,⟨Z1817,Z5338,Z1817,Z1817⟩,⟨Z2700,(R Z6624 u104 104),Z2700,Z2700⟩,⟨Z3303,Z7364,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3589,(R Z7592 u85 85),(R u72 (R u68 Z178 68) 72)⟩,⟨(R Z1222 u8 8),Z4436,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2147 108),Z5713,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2879,Z6992,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z541 91),Z3810,(R Z7745 u104 104),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),Z4584,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),Z6100,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7116,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4088,(R (R Z7851 u52 52) u116 116),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u91 Z1591 91),Z4710,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2473 108),(R Z6430 u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3239,Z7259,Z3239,Z3239⟩⟩,⟨⟨Z1051,Z4290,Z1051,Z1051⟩,⟨(R u101 Z1893 101),Z5415,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2755,Z6712,Z2755,Z2755⟩,⟨Z3321,(R (R Z7392 u52 52) u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3386,Z7510,(R u65 Z24 65)⟩,⟨(R u94 Z1132 94),Z4336,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1962 37),Z5475,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2797,Z6912,Z2797,Z2797⟩⟩,⟨⟨(R Z323 u8 8),Z3661,(R Z7621 u85 85),(R Z323 u8 8)⟩,⟨Z1245,Z4482,Z1245,Z1245⟩,⟨(R u108 Z2197 108),Z5778,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2926 57),Z7022,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z622 14),Z3854,(R Z7774 u104 104),(R u14 Z622 14)⟩,⟨(R u91 Z1428 91),Z4620,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2378 u78 78),Z6196,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u57 Z3118 57),Z7165,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z909,Z4196,Z909,Z909⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5204,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2561,(R (R Z6554 u52 52) u116 116),Z2561,Z2561⟩,⟨Z3270,Z7308,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R Z7540 u104 104),(R u1 Z44 1)⟩,⟨Z1158,Z4370,Z1158,Z1158⟩,⟨(R (R Z2033 u8 8) u38 38),Z5498,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2824,Z6947,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R (R Z7656 u52 52) u116 116),(R u65 Z441 65)⟩,⟨(R Z1330 u30 30),Z4520,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2258 108),Z5848,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2943 121),Z7047,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z3880,(R Z7805 u104 104),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u94 Z1533 94),Z4656,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2414,(R Z6262 u104 104),Z2414,Z2414⟩,⟨(R Z3181 u30 30),Z7206,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z936,Z4232,Z936,Z936⟩,⟨Z1763,Z5305,Z1763,Z1763⟩,⟨(R Z2593 u116 116),(R Z6605 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3291,Z7337,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,Z7565,(R u1 Z103 1)⟩,⟨(R Z1200 u85 85),Z4410,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2112,Z5570,Z2112,Z2112⟩,⟨Z2857,(R (R (R Z6967 u52 52) u85 85) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R Z506 u78 78),Z3762,(R (R Z7684 u52 52) u116 116),(R Z506 u78 78)⟩,⟨(R u91 Z1378 91),Z4552,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2274 108),Z6064,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2976 121),(R Z7097 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4060,Z7836,(R Z771 u80 80)⟩,⟨(R u27 Z1560 27),Z4682,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2439 16),(R (R Z6386 u52 52) u116 116),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3201,Z7233,Z3201,Z3201⟩⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z4264,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u108 Z1846 108),Z5361,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2710 37),(R (R Z6659 u52 52) u116 116),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3307,(R Z7371 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3596,(R Z7596 u85 85),(R u68 Z191 68)⟩,⟨(R Z1227 u8 8),Z4446,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2155 108),Z5736,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2887,(R (R Z6997 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R (R Z7755 u52 52) u116 116),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z4588,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),(R Z6118 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,(R (R Z7133 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4096,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u91 Z1598 91),Z4718,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2493 57),(R Z6442 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3247,Z7264,Z3247,Z3247⟩⟩,⟨⟨Z1066,Z4298,Z1066,Z1066⟩,⟨(R u101 Z1897 101),Z5445,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2771,(R Z6888 u85 85),Z2771,Z2771⟩,⟨Z3333,(R Z7489 u85 85),Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R (R (R Z7497 u52 52) u85 85) u116 116),(R u1 Z7 1)⟩,⟨Z1098,Z4308,Z1098,Z1098⟩,⟨(R u101 Z1903 101),Z5452,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2779 u38 38),Z6895,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3619,(R Z7603 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u72 Z1233 72),Z4456,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2161,Z5749,Z2161,Z2161⟩,⟨(R (R Z2908 u104 104) u116 116),Z7003,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z565,Z3824,Z7761,Z565⟩,⟨(R u27 Z1400 27),Z4598,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R (R Z6154 u52 52) u116 116),Z2329,Z2329⟩,⟨(R u108 Z3090 108),Z7142,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4106,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u16 Z1626 16),Z4726,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u121 Z2525 121),Z6469,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3258,(R Z7271 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,Z7526,(R u65 Z29 65)⟩,⟨Z1137,Z4348,Z1137,Z1137⟩,⟨(R u37 Z1973 37),Z5481,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2803,Z6918,Z2803,Z2803⟩⟩,⟨⟨Z352,Z3689,(R (R (R Z7629 u52 52) u85 85) u116 116),Z352⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4494,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2205 108),Z5796,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2931 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z668 u78 78),Z3862,(R (R Z7787 u52 52) u116 116),(R Z668 u78 78)⟩,⟨Z1467,Z4632,Z1467,Z1467⟩,⟨Z2388,(R (R Z6220 u52 52) u116 116),Z2388,Z2388⟩,⟨(R u121 Z3142 121),Z7174,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z922,Z4210,Z922,Z922⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5218,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2574,Z6564,Z2574,Z2574⟩,⟨Z3275,(R (R Z7316 u52 52) u116 116),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3525,(R Z7545 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1173,Z4384,Z1173,Z1173⟩,⟨(R u57 Z2070 57),Z5505,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2831,Z6954,Z2831,Z2831⟩⟩,⟨⟨Z459,Z3724,(R (R (R Z7663 u52 52) u104 104) u116 116),Z459⟩,⟨(R u94 Z1350 94),Z4530,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2263 108),Z5860,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2949 57),(R (R Z7064 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z729 16),Z3885,(R Z7810 u104 104),(R u16 Z729 16)⟩,⟨(R u94 Z1544 94),Z4662,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2427,Z6282,Z2427,Z2427⟩,⟨Z3187,(R Z7217 u85 85),Z3187,Z3187⟩⟩,⟨⟨(R u91 Z967 91),Z4242,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1787,Z5318,Z1787,Z1787⟩,⟨(R Z2619 u52 52),(R (R (R Z6615 u52 52) u104 104) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3296,(R Z7354 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3570,(R Z7573 u85 85),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1206,Z4422,Z1206,Z1206⟩,⟨(R Z2138 u44 44),Z5634,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2863,Z6973,Z2863,Z2863⟩⟩,⟨⟨(R Z511 u78 78),Z3783,(R (R Z7737 u52 52) u116 116),(R Z511 u78 78)⟩,⟨(R u91 Z1383 91),Z4566,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2284 37),(R Z6072 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2981 121),Z7108,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z776,Z4070,(R (R Z7843 u52 52) u116 116),Z776⟩,⟨(R u27 Z1571 27),Z4692,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u16 Z2450 16),(R Z6413 u85 85),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3211,(R Z7249 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z1021 68),Z4276,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1880 37),Z5381,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R (R Z6673 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3312,Z7383,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,Z7502,(R u1 Z17 1)⟩,⟨Z1105,Z4318,Z1105,Z1105⟩,⟨(R u101 Z1938 101),Z5462,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2790,Z6899,Z2790,Z2790⟩⟩,⟨⟨Z247,Z3635,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),Z247⟩,⟨(R u72 Z1237 72),Z4464,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2170,Z5754,Z2170,Z2170⟩,⟨(R u57 Z2915 57),Z7008,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3830,(R (R Z7765 u52 52) u116 116),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u91 Z1421 91),Z4606,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u14 Z2342 14),Z6172,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3105,(R (R (R Z7148 u52 52) u104 104) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z894,Z4114,Z894,Z894⟩,⟨Z1641,Z4960,Z1641,Z1641⟩,⟨Z2541,Z6488,Z2541,Z2541⟩,⟨Z3263,Z7281,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,Z7530,(R u65 Z33 65)⟩,⟨(R u94 Z1141 94),Z4356,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1997 101),Z5490,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2808,Z6926,Z2808,Z2808⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z3696,Z7646,(R u72 (R u68 Z391 68) 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4504,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2251 108),Z5814,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2935 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z3868,(R (R Z7792 u52 52) u116 116),(R u16 (R u14 Z673 14) 16)⟩,⟨(R u94 Z1483 94),Z4642,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2398,Z6238,Z2398,Z2398⟩,⟨Z3155,(R Z7180 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z929,Z4218,Z929,Z929⟩,⟨(R Z1734 u38 38),Z5228,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2586,Z6580,Z2586,Z2586⟩,⟨Z3279,(R Z7322 u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z7555,(R u65 Z69 65)⟩,⟨Z1193,Z4396,Z1193,Z1193⟩,⟨Z2086,Z5526,Z2086,Z2086⟩,⟨Z2840,Z6958,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z472 14),Z3743,(R (R Z7674 u52 52) u116 116),(R u14 Z472 14)⟩,⟨Z1357,Z4538,Z1357,Z1357⟩,⟨(R u108 Z2267 108),Z5870,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2953 57),Z7083,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,Z3930,(R (R (R Z7814 u52 52) u104 104) u116 116),Z739⟩,⟨(R u94 (R Z1550 u78 78) 94),Z4670,(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,⟨Z2431,Z6365,Z2431,Z2431⟩,⟨(R u94 Z3194 94),(R (R (R Z7223 u52 52) u85 85) u116 116),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u91 Z977 91),Z4250,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1813,Z5324,Z1813,Z1813⟩,⟨(R Z2642 u116 116),(R Z6619 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3300,Z7359,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3577,(R Z7588 u85 85),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1214,Z4430,Z1214,Z1214⟩,⟨(R Z2143 u44 44),Z5695,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2873,(R (R Z6978 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u27 Z528 27),Z3789,(R Z7742 u104 104),(R u27 Z528 27)⟩,⟨(R u91 Z1388 91),Z4578,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R (R Z6086 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7113,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4080,Z7848,(R u16 Z783 16)⟩,⟨(R u91 Z1585 91),Z4702,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2462 108),(R (R Z6420 u85 85) u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3233,Z7255,Z3233,Z3233⟩⟩,⟨⟨(R Z1037 u116 116),Z4284,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1890 101),Z5399,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2740 101),(R (R Z6692 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3316,(R (R Z7388 u52 52) u116 116),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z7507,(R u65 Z21 65)⟩,⟨Z1114,Z4328,Z1114,Z1114⟩,⟨(R u37 Z1959 37),Z5472,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2794,Z6907,Z2794,Z2794⟩⟩,⟨⟨Z300,Z3642,(R Z7618 u85 85),Z300⟩,⟨Z1242,Z4472,Z1242,Z1242⟩,⟨(R Z2193 u44 44),Z5771,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2923 57),(R Z7013 u104 104),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3839,(R Z7771 u104 104),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1425 91),Z4614,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R Z6182 u85 85),Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7160,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z905,Z4190,Z905,Z905⟩,⟨Z1650,Z5038,Z1650,Z1650⟩,⟨Z2558,Z6545,Z2558,Z2558⟩,⟨Z3267,(R (R Z7288 u52 52) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3509,Z7536,(R u1 Z41 1)⟩,⟨Z1151,Z4364,Z1151,Z1151⟩,⟨Z2017,Z5495,Z2017,Z2017⟩,⟨Z2815,Z6930,Z2815,Z2815⟩⟩,⟨⟨Z429,Z3710,Z7650,Z429⟩,⟨Z1307,Z4514,Z1307,Z1307⟩,⟨(R u108 Z2255 108),Z5841,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2939 121),Z7039,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 Z680 14),Z3876,Z7796,(R u14 Z680 14)⟩,⟨(R u94 Z1528 94),Z4650,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2406,Z6254,Z2406,Z2406⟩,⟨Z3172,Z7185,Z3172,Z3172⟩⟩,⟨⟨Z933,Z4226,Z933,Z933⟩,⟨Z1760,Z5276,Z1760,Z1760⟩,⟨(R Z2590 u116 116),Z6590,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3283,(R Z7330 u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R (R Z7561 u52 52) u116 116),(R u1 Z99 1)⟩,⟨(R Z1197 u85 85),Z4404,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2102 121),Z5557,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2854,(R (R Z6963 u85 85) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z488,Z3754,Z7680,Z488⟩,⟨(R u27 Z1371 27),Z4546,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2271 108),Z6036,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2973 121),Z7090,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z766,Z4054,(R (R Z7833 u52 52) u116 116),Z766⟩,⟨(R u27 Z1554 27),Z4678,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2435,(R Z6372 u104 104),Z2435,Z2435⟩,⟨Z3198,Z7229,Z3198,Z3198⟩⟩,⟨⟨Z989,Z4258,Z989,Z989⟩,⟨Z1818,Z5339,Z1818,Z1818⟩,⟨(R u37 Z2703 37),(R Z6628 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3304,(R (R Z7366 u52 52) u116 116),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3591,(R (R (R Z7593 u52 52) u85 85) u116 116),(R u72 (R u68 Z184 68) 72)⟩,⟨(R Z1224 u8 8),Z4438,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2150,Z5716,Z2150,Z2150⟩,⟨(R Z2881 u52 52),(R Z6993 u104 104),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3811,(R Z7746 u104 104),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z4585,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),Z6102,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7128,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4090,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u91 Z1592 91),Z4712,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6433 u52 52) u85 85) u116 116),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3240,(R (R Z7261 u52 52) u116 116),Z3240,Z3240⟩⟩,⟨⟨Z1057,Z4292,Z1057,Z1057⟩,⟨(R u101 Z1894 101),Z5417,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2764,Z6884,Z2764,Z2764⟩,⟨Z3322,(R (R Z7393 u52 52) u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,Z7511,(R u65 Z25 65)⟩,⟨Z1133,Z4340,Z1133,Z1133⟩,⟨(R u37 Z1969 37),Z5477,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2798,(R (R Z6913 u52 52) u116 116),Z2798,Z2798⟩⟩,⟨⟨(R Z324 u8 8),Z3663,(R (R (R Z7623 u52 52) u85 85) u116 116),(R Z324 u8 8)⟩,⟨(R u72 Z1246 72),Z4486,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u108 Z2198 108),Z5782,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2927 57),(R (R Z7023 u52 52) u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z628 14),Z3858,Z7782,(R u14 Z628 14)⟩,⟨(R u91 Z1429 91),Z4622,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u78 78),Z6198,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3132 121),(R (R Z7167 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z911,Z4198,Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5213,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2562 u52 52),(R (R Z6555 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3271,Z7310,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R Z7541 u104 104),(R u1 Z45 1)⟩,⟨Z1160,Z4372,Z1160,Z1160⟩,⟨(R (R Z2034 u8 8) u38 38),Z5499,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2825,Z6949,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z443 65),Z3718,Z7657,(R u65 Z443 65)⟩,⟨Z1331,Z4522,Z1331,Z1331⟩,⟨(R u108 Z2259 108),Z5849,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2945 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z689 14),Z3881,(R Z7806 u104 104),(R u14 Z689 14)⟩,⟨(R u94 Z1535 94),Z4657,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2415,Z6269,Z2415,Z2415⟩,⟨(R Z3182 u30 30),(R Z7207 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u27 Z941 27),Z4234,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1765,Z5308,Z1765,Z1765⟩,⟨Z2594,(R Z6607 u104 104),Z2594,Z2594⟩,⟨Z3292,(R (R Z7339 u52 52) u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3564,(R Z7568 u85 85),(R Z113 u4 4)⟩,⟨Z1201,Z4412,Z1201,Z1201⟩,⟨Z2117,Z5574,Z2117,Z2117⟩,⟨Z2858,(R Z6968 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z507 u78 78),Z3763,Z7685,(R Z507 u78 78)⟩,⟨(R u91 Z1379 91),Z4556,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2275 108),Z6065,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2977 121),(R (R Z7099 u85 85) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4062,(R (R Z7837 u52 52) u116 116),(R Z772 u80 80)⟩,⟨(R u27 Z1564 27),Z4684,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2443,(R (R Z6387 u52 52) u116 116),Z2443,Z2443⟩,⟨(R u94 Z3202 94),(R (R Z7234 u52 52) u116 116),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4266,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u68 Z1848 68),Z5362,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u37 Z2714 37),(R (R Z6660 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3308,(R Z7372 u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z194,Z3613,(R (R Z7597 u85 85) u104 104),Z194⟩,⟨Z1229,Z4448,Z1229,Z1229⟩,⟨(R u108 Z2156 108),Z5737,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2889,Z6998,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z554 91),Z3817,Z7756,(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),Z4590,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z6130,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7135,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z830,Z4098,Z830,Z830⟩,⟨Z1606,Z4719,Z1606,Z1606⟩,⟨(R u57 Z2499 57),(R Z6446 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3251,(R Z7266 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z1067,Z4300,Z1067,Z1067⟩,⟨(R u101 Z1898 101),Z5446,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2774 u38 38),Z6889,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3335,(R Z7491 u85 85),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3343,(R Z7498 u85 85),(R u1 Z8 1)⟩,⟨Z1099,Z4310,Z1099,Z1099⟩,⟨(R u101 Z1904 101),Z5453,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2780,Z6896,Z2780,Z2780⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3620,(R Z7604 u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1234,Z4458,Z1234,Z1234⟩,⟨Z2162,Z5750,Z2162,Z2162⟩,⟨(R Z2909 u104 104),(R (R Z7005 u52 52) u116 116),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3825,Z7762,(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1401 27),Z4600,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,(R (R Z6156 u52 52) u116 116),Z2332,Z2332⟩,⟨(R u108 Z3094 108),Z7143,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z872 65),Z4108,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1628 u30 30),Z4728,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u121 Z2529 121),(R (R Z6477 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,Z7278,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3433,(R (R Z7527 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u94 Z1138 94),Z4352,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1974 37),Z5485,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2804,Z6922,Z2804,Z2804⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3690,(R Z7630 u85 85),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4498,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2211,Z5798,Z2211,Z2211⟩,⟨(R u121 Z2932 121),Z7028,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z669 u78 78),Z3863,Z7788,(R Z669 u78 78)⟩,⟨(R Z1469 u30 30),Z4636,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2389,Z6222,Z2389,Z2389⟩,⟨(R u121 Z3143 121),(R Z7175 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z924,Z4212,Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5219,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2577,Z6568,Z2577,Z2577⟩,⟨Z3276,Z7317,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,Z7552,(R u65 Z66 65)⟩,⟨Z1181,Z4388,Z1181,Z1181⟩,⟨(R u57 Z2074 57),Z5506,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2834,(R (R Z6955 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u14 Z460 14),Z3733,(R Z7664 u104 104),(R u14 Z460 14)⟩,⟨(R u94 Z1351 94),Z4532,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2264 108),Z5861,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2950 57),Z7065,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z732 16),Z3891,(R Z7811 u104 104),(R u16 Z732 16)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z4664,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨Z2428,Z6291,Z2428,Z2428⟩,⟨(R u94 Z3188 94),(R Z7218 u85 85),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u91 Z970 91),Z4244,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1788,Z5320,Z1788,Z1788⟩,⟨Z2632,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2632,Z2632⟩,⟨Z3297,Z7356,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R (R (R Z7574 u52 52) u85 85) u116 116),(R u65 Z127 65)⟩,⟨Z1208,Z4424,Z1208,Z1208⟩,⟨(R Z2140 u44 44),Z5647,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2867,(R Z6974 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z512,Z3784,Z7738,Z512⟩,⟨(R u91 Z1384 91),Z4568,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),Z6080,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2982 121),Z7109,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4072,(R (R Z7844 u52 52) u116 116),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u27 Z1572 27),Z4696,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u16 Z2451 16),(R Z6414 u85 85),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3219,Z7251,Z3219,Z3219⟩⟩,⟨⟨(R u68 Z1027 68),Z4278,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1885 37),Z5383,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),(R (R Z6676 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3313,(R (R Z7384 u52 52) u116 116),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z7503,(R u1 Z18 1)⟩,⟨Z1107,Z4320,Z1107,Z1107⟩,⟨(R u101 Z1939 101),Z5463,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2791,Z6900,Z2791,Z2791⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3637,(R (R Z7609 u85 85) u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1239 72),Z4466,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2181,Z5759,Z2181,Z2181⟩,⟨(R u57 Z2916 57),(R Z7010 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z605 68),Z3833,Z7767,(R u68 Z605 68)⟩,⟨(R u91 Z1422 91),Z4608,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u14 Z2345 14),Z6178,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨(R u57 Z3106 57),(R Z7151 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z896,Z4116,Z896,Z896⟩,⟨(R u94 Z1643 94),Z4988,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2547,Z6534,Z2547,Z2547⟩,⟨Z3264,Z7282,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z7531 u104 104),(R u65 Z34 65)⟩,⟨(R Z1144 u85 85),Z4358,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1998 101),Z5491,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2810,Z6927,Z2810,Z2810⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3697,Z7647,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4506,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2252 108),Z5819,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2936 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 (R u14 Z675 14) 16),Z3873,(R (R Z7793 u52 52) u116 116),(R u16 (R u14 Z675 14) 16)⟩,⟨Z1489,Z4644,Z1489,Z1489⟩,⟨Z2401,(R Z6241 u85 85),Z2401,Z2401⟩,⟨Z3158,Z7182,Z3158,Z3158⟩⟩,⟨⟨Z930,Z4220,Z930,Z930⟩,⟨(R Z1735 u38 38),Z5231,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2587,Z6584,Z2587,Z2587⟩,⟨Z3280,(R (R Z7324 u85 85) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,Z7556,(R u65 Z70 65)⟩,⟨Z1194,Z4398,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z5549,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2841,(R Z6959 u85 85),Z2841,Z2841⟩⟩,⟨⟨Z475,Z3746,Z7675,Z475⟩,⟨(R u27 Z1367 27),Z4540,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2268 108),Z5871,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2954 57),Z7085,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z761,Z3934,(R Z7815 u104 104),Z761⟩,⟨(R u94 (R Z1551 u78 78) 94),Z4672,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2432,Z6366,Z2432,Z2432⟩,⟨Z3195,(R Z7224 u85 85),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z980 91),Z4252,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1814,Z5325,Z1814,Z1814⟩,⟨(R Z2644 u116 116),(R Z6620 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3301,Z7360,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3578,(R (R Z7589 u85 85) u104 104),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1216,Z4432,Z1216,Z1216⟩,⟨(R u108 Z2144 108),Z5703,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2874,Z6979,Z2874,Z2874⟩⟩,⟨⟨(R u27 Z531 27),Z3791,(R Z7743 u104 104),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),Z4580,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2299,(R (R Z6087 u52 52) u116 116),Z2299,Z2299⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7114 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4084,(R (R Z7849 u52 52) u116 116),(R u16 Z784 16)⟩,⟨(R u91 Z1586 91),Z4704,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2464,(R Z6425 u85 85),Z2464,Z2464⟩,⟨Z3234,Z7256,Z3234,Z3234⟩⟩,⟨⟨Z1044,Z4286,Z1044,Z1044⟩,⟨(R u101 Z1891 101),Z5401,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,(R (R Z6693 u52 52) u116 116),Z2753,Z2753⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R (R Z7508 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R Z1116 u30 30),Z4332,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u37 Z1960 37),Z5473,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2795,(R Z6909 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R Z321 u8 8),Z3645,(R (R (R Z7619 u52 52) u85 85) u116 116),(R Z321 u8 8)⟩,⟨(R u72 Z1243 72),Z4476,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2194 u44 44),Z5772,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2924 57),(R Z7014 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z618,Z3840,(R (R (R Z7772 u52 52) u104 104) u116 116),Z618⟩,⟨(R u91 Z1426 91),Z4616,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2376,Z6185,Z2376,Z2376⟩,⟨(R u57 Z3116 57),Z7161,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z906,Z4192,Z906,Z906⟩,⟨(R Z1657 u80 80),Z5045,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2559,Z6550,Z2559,Z2559⟩,⟨Z3268,(R (R Z7289 u52 52) u116 116),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3510,Z7537,(R u1 Z42 1)⟩,⟨Z1152,Z4366,Z1152,Z1152⟩,⟨Z2028,Z5496,Z2028,Z2028⟩,⟨Z2817,Z6931,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z3713,(R Z7652 u104 104),(R u65 Z434 65)⟩,⟨Z1327,Z4516,Z1327,Z1327⟩,⟨(R u108 Z2256 108),Z5843,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2940 121),Z7041,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3878,(R Z7803 u104 104),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u94 Z1530 94),Z4652,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2407,Z6256,Z2407,Z2407⟩,⟨Z3179,Z7203,Z3179,Z3179⟩⟩,⟨⟨Z934,Z4228,Z934,Z934⟩,⟨Z1761,Z5294,Z1761,Z1761⟩,⟨(R Z2591 u116 116),Z6598,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3284,Z7333,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R (R Z7562 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R Z1198 u85 85),Z4406,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2106 121),Z5566,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2855,(R Z6965 u85 85),Z2855,Z2855⟩⟩,⟨⟨Z499,Z3756,(R (R Z7682 u52 52) u116 116),Z499⟩,⟨(R u27 Z1374 27),Z4548,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2272 108),Z6040,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2974 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z768,Z4056,Z7834,Z768⟩,⟨(R u27 Z1558 27),Z4679,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2437,Z6380,Z2437,Z2437⟩,⟨(R u94 Z3199 94),(R Z7230 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z1000,Z4260,Z1000,Z1000⟩,⟨Z1819,Z5341,Z1819,Z1819⟩,⟨(R u37 Z2706 37),(R (R Z6657 u52 52) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3305,Z7367,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z3593,(R Z7594 u85 85),(R u72 (R u68 Z185 68) 72)⟩,⟨(R Z1225 u8 8),Z4442,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2152,Z5734,Z2152,Z2152⟩,⟨(R Z2884 u52 52),Z6995,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3813,(R Z7747 u104 104),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z4586,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z6114,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7131,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4092,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u91 Z1596 91),Z4714,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2488,(R (R (R Z6436 u52 52) u85 85) u116 116),Z2488,Z2488⟩,⟨Z3245,Z7262,Z3245,Z3245⟩⟩,⟨⟨Z1063,Z4294,Z1063,Z1063⟩,⟨(R u101 Z1895 101),Z5424,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2766,Z6885,Z2766,Z2766⟩,⟨Z3326,(R (R Z7394 u52 52) u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,Z7522,(R u65 Z26 65)⟩,⟨Z1134,Z4342,Z1134,Z1134⟩,⟨(R u37 Z1970 37),Z5478,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2800,Z6914,Z2800,Z2800⟩⟩,⟨⟨Z326,Z3665,(R Z7626 u85 85),Z326⟩,⟨(R u72 Z1247 72),Z4488,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2200 108),Z5785,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2928 57),Z7024,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z657,Z3859,(R (R Z7783 u52 52) u116 116),Z657⟩,⟨(R u91 Z1430 91),Z4624,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u78 78),(R Z6202 u104 104),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3136 121),(R (R Z7168 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z913,Z4202,Z913,Z913⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5214,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2563 u52 52),(R (R Z6556 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3272,Z7311,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3519,(R (R (R Z7542 u52 52) u104 104) u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1162,Z4374,Z1162,Z1162⟩,⟨(R (R Z2035 u8 8) u38 38),Z5500,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2827,Z6950,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z447 65),Z3719,Z7658,(R u65 Z447 65)⟩,⟨(R u94 Z1344 94),Z4524,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2260 108),Z5850,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2946,Z7050,Z2946,Z2946⟩⟩,⟨⟨Z724,Z3882,(R Z7807 u104 104),Z724⟩,⟨(R u94 Z1537 94),Z4658,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2417,(R (R Z6277 u52 52) u116 116),Z2417,Z2417⟩,⟨(R Z3183 u30 30),Z7209,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u27 Z945 27),Z4236,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1773,Z5312,Z1773,Z1773⟩,⟨Z2613,(R Z6608 u104 104),Z2613,Z2613⟩,⟨Z3293,Z7340,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3566,(R Z7569 u85 85),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1202,Z4414,Z1202,Z1202⟩,⟨Z2122,Z5575,Z2122,Z2122⟩,⟨Z2859,(R Z6969 u85 85),Z2859,Z2859⟩⟩,⟨⟨(R Z508 u78 78),Z3775,(R Z7733 u104 104),(R Z508 u78 78)⟩,⟨(R u91 Z1380 91),Z4560,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,Z6067,Z2276,Z2276⟩,⟨(R u121 Z2978 121),(R Z7101 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4064,(R (R Z7838 u52 52) u116 116),(R Z773 u80 80)⟩,⟨(R u27 Z1565 27),Z4686,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2444 16),(R (R Z6388 u52 52) u116 116),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u94 Z3203 94),Z7235,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4268,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5366,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u37 Z2716 37),Z6664,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3309,(R (R (R Z7373 u52 52) u104 104) u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3614,(R Z7599 u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u72 Z1230 72),Z4450,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u108 Z2157 108),Z5741,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2894,Z6999,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z557 91),Z3818,Z7757,(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z4592,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),Z6134,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3074 u52 52),Z7136,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u1 Z836 1),Z4100,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u16 Z1614 16),Z4720,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2516 121),Z6456,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3252,(R (R (R Z7268 u52 52) u104 104) u116 116),Z3252,Z3252⟩⟩,⟨⟨Z1068,Z4302,Z1068,Z1068⟩,⟨(R u101 Z1899 101),Z5448,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2776 u38 38),Z6891,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3337,(R Z7492 u85 85),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40836 ok40836)
