import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s29611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774706006654812190) (lf 57349) (lf 57349)) (node (lf 1342104577880981538) (lf 129754385448974) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5302181903) (lf 130851279847436) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 9445723854422925869104) (lf 2023635) (lf 2023635))) (node (node (lf 1216014783430647814) (lf 8264916047727113371672) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11879702701) (lf 1062958375723958342) (lf 11879702701) (lf 11879702701)) (node (lf 6376087579) (lf 999920069864292366) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719069) (lf 129757271130206) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302635278484) (lf 7084360466799689891884) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 6936696422425988169736) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 8781650059574266019860) (lf 6510223393) (lf 6510223393)) (lf 141304224751809)) (node (node (lf 10625756967207516225560) (lf 9150593984532266614870) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325103) (lf 81373255860236) (lf 12819325103) (lf 12819325103)) (node (lf 139104127639725) (lf 7674737335355692335136) (lf 139104127639725) (lf 139104127639725)) (lf 3277117))) (node (node (node (lf 1335435) (lf 810742500255236140) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 806234503587856410) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 1071938082556772366) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 120958896275516) (lf 16980549861) (lf 16980549861))) (node (node (lf 114361021759624) (lf 8265105198911463276568) (lf 114361021759624) (lf 114361021759624)) (node (lf 483379) (lf 16577822828) (lf 483379) (lf 483379)) (node (lf 12839492374438441861204) (lf 8117261028144852451348) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023824991)) (node (node (lf 2214813709) (lf 9371954890327439704108) (lf 2214813709) (lf 2214813709)) (node (lf 35738222026805) (lf 8117360100739585015816) (lf 35738222026805) (lf 35738222026805)) (node (lf 9445746397716005126304) (lf 8781388854094412939290) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178761)) (node (node (lf 29140078370853) (lf 98415417606152) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421857) (lf 6051252709085342334988) (lf 106115691421857) (lf 106115691421857)) (node (lf 110621361578709332567638062) (lf 129753110380576) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293533))) (node (node (node (lf 1155205) (lf 1116998270033264704) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 1112503467907874848) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 936836688792256526) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 8781641079862801956934) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117110136316053) (lf 9298239963929923944478) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 8781280757807751200776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025195735) (lf 7674584206371291693076) (lf 123710025195735) (lf 123710025195735)) (lf 2105473)) (node (node (lf 6241296397) (lf 8855446057362144362542) (lf 6241296397) (lf 6241296397)) (node (lf 4094074925) (lf 8707800026287440527368) (lf 4094074925) (lf 4094074925)) (node (lf 134706081079461) (lf 8117504225823265783834) (lf 134706081079461) (lf 134706081079461)) (lf 3408153)) (node (node (lf 8412526040113757855906) (lf 806225706555179020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1867988) (lf 7305703363693911605260) (lf 1867988) (lf 1867988)) (node (lf 70926084202605) (lf 8707755005684329529380) (lf 70926084202605) (lf 70926084202605)) (lf 3309935))) (node (node (node (lf 9740061028098481635332) (lf 1144046256076603504) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130853696299174) (lf 1112510066051481648) (lf 130853696299174) (lf 130853696299174)) (node (lf 712729) (lf 1153018270220419086) (lf 712729) (lf 712729)) (node (lf 16846250171) (lf 122059750096976) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 8265096200508301541416) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 7674512142180183867400) (lf 2023575) (lf 2023575)) (node (lf 6510338141) (lf 8117459186528457113620) (lf 6510338141) (lf 6510338141)) (lf 70926889394241)) (node (node (lf 122608365592731) (lf 8412724209487914467392) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298023808194401697964) (lf 792710503452491788) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906726115) (lf 9445804907121590779930) (lf 15906726115) (lf 15906726115)) (lf 3244331)) (node (node (lf 26940786647049) (lf 12013633548) (lf 26940786647049) (lf 26940786647049)) (node (lf 876623) (lf 8781541968785162420236) (lf 876623) (lf 876623)) (node (lf 141303419347153) (lf 9445804912619148918820) (lf 141303419347153) (lf 141303419347153)) (lf 3211649)))) (node (node (node (node (lf 548871) (lf 963857191004717086) (lf 548871) (lf 548871)) (node (lf 1417261) (lf 806229005626982420) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 9445804899425009385484) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 129754184122416) (lf 2056371) (lf 2056371))) (node (node (lf 14026907785) (lf 6641611576436974796824) (lf 14026907785) (lf 14026907785)) (node (lf 16174686383) (lf 999913478498795600) (lf 16174686383) (lf 16174686383)) (node (lf 14832853147) (lf 1153042459476590606) (lf 14832853147) (lf 14832853147)) (node (lf 141304224522429) (lf 130857722298476) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269787) (lf 8855274919476792344620) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 8191075019440519381000) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 140747421515796) (lf 141302345490653) (lf 141302345490653)) (lf 141303956250817)) (node (node (lf 12953329823) (lf 9150666047623862812768) (lf 12953329823) (lf 12953329823)) (node (lf 17114325167) (lf 5903651734897633214476) (lf 17114325167) (lf 17114325167)) (node (lf 139104127590573) (lf 8707755003485306273824) (lf 139104127590573) (lf 139104127590573)) (lf 3162443))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 990890334647713818) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 846761396367736846) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 129754989428796) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094675) (lf 8855446045267516456984) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 17181335680) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520916) (lf 8781343814799604269076) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 115457138711704186634616894)) (node (node (lf 4093861909) (lf 9372062976718496792620) (lf 4093861909) (lf 4093861909)) (node (lf 33539064504365) (lf 8117414143935113560072) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 8191147086930162090010) (lf 15504023779) (lf 15504023779)) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 806241099449761800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557105825) (lf 8117288045344570212364) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507192058031) (lf 7674638258362913259556) (lf 132507192058031) (lf 132507192058031)) (lf 3277151))) (node (node (node (lf 1105927) (lf 1135023663659057236) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 12013797408) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568553951430) (lf 1062937480237678606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140754200477880) (lf 8781650087062056714310) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7822230218758660702340) (lf 7084333443002902364200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 846751500762988552) (lf 1564857) (lf 1564857)) (node (lf 140202833862863) (lf 7674638249566820237332) (lf 140202833862863) (lf 140202833862863)) (lf 70927023841345)) (node (node (lf 1302559) (lf 9298276001523035996206) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919687724) (lf 120955406614536) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1892455) (lf 8781587012478017601562) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 8412526040113757855876) (lf 806234502648332300) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15302557828) (lf 8781442889593360089100) (lf 15302557828) (lf 15302557828)) (node (lf 70926084202545) (lf 114360215797796) (lf 70926084202545) (lf 70926084202545)) (lf 3408249))) (node (node (node (lf 92919001325701) (lf 6346391613663047041048) (lf 92919001325701) (lf 92919001325701)) (node (lf 1450033) (lf 891816092325429308) (lf 1450033) (lf 1450033)) (node (lf 6510256153) (lf 1071960072789655566) (lf 6510256153) (lf 6510256153)) (node (lf 70926889492573) (lf 129756331606096) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2214797333) (lf 8855446054063609479208) (lf 2214797333) (lf 2214797333)) (node (lf 3825639449) (lf 8707529810309797806088) (lf 3825639449) (lf 3825639449)) (node (lf 6510338129) (lf 8781541973183208931348) (lf 6510338129) (lf 6510338129)) (lf 70926084087873)) (node (node (lf 999903581619609750) (lf 9371954901322555981888) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1135012671898681516) (lf 990868890009583628) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1126030764565946594) (lf 8781388857392947822624) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3178801)) (node (node (lf 92919941079177) (lf 1071955127001006092) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925327) (lf 114358605185036) (lf 1925327) (lf 1925327)) (node (lf 1153054011731837104) (lf 7674737344151785357360) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 774702708119928856)))) (node (node (node (node (lf 1106053) (lf 1134993976845107230) (lf 1106053) (lf 1106053)) (node (lf 7315267629) (lf 846775146168942612) (lf 7315267629) (lf 7315267629)) (node (lf 16040714439) (lf 792714901499052046) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 9445795912016963928112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879587977) (lf 8855220865286147522584) (lf 11879587977) (lf 11879587977)) (node (lf 132504104607917) (lf 1062963873282097232) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569883) (lf 15972810766) (lf 14698569883) (lf 14698569883)) (lf 139104127525053)) (node (node (lf 10404369013426501148690) (lf 8265006130714777223212) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 138001528627387) (lf 7674584199774221926408) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490593) (lf 6936696432321592819738) (lf 141302345490593) (lf 141302345490593)) (lf 9482770506747171569856)) (node (node (lf 15101075617) (lf 9372063005305799114848) (lf 15101075617) (lf 15101075617)) (node (lf 35738221944865) (lf 7305604284502109274124) (lf 35738221944865) (lf 35738221944865)) (node (lf 1135037413930598572) (lf 8191291205416773091360) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 1080959577409585198) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 1062947928685772826) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832804051) (lf 999883785980035086) (lf 14832804051) (lf 14832804051)) (node (lf 974951) (lf 8191291226307494019142) (lf 974951) (lf 974951))) (node (node (lf 7748434236364146507923) (lf 9298239960631389061144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 5903588682303826657288) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 138553499295956) (lf 7674566191972782178324) (lf 138553499295956) (lf 138553499295956)) (lf 141304358756543)) (node (node (lf 6241624091) (lf 9297969756748374245422) (lf 6241624091) (lf 6241624091)) (node (lf 68723570860077) (lf 8191246156226359771144) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504007331) (lf 7305757414586021543962) (lf 15504007331) (lf 15504007331)) (lf 3326221)) (node (node (lf 99517413499043) (lf 990866690986631176) (lf 99517413499043) (lf 99517413499043)) (node (lf 7121298999747529801888) (lf 6493992581253686394892) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203773452463) (lf 7305757420083579682852) (lf 140203773452463) (lf 140203773452463)) (lf 3457383))) (node (node (node (lf 4764852231) (lf 1035951068926492768) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 891811143516471332) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 891802890870751246) (lf 6510272597) (lf 6510272597)) (node (lf 8523833403) (lf 140750776959046) (lf 8523833403) (lf 8523833403))) (node (node (lf 2080579607) (lf 9297942731852075089960) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 9126920200) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 8707655917696434176020) (lf 140202699579551) (lf 140202699579551)) (lf 70927023743073)) (node (node (lf 52229017165839) (lf 8265006135112823734324) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 8781650052977196253192) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407143297191) (lf 9445723842328297963546) (lf 131407143297191) (lf 131407143297191)) (lf 3309861)) (node (node (lf 6912598055) (lf 891789696731340812) (lf 6912598055) (lf 6912598055)) (node (lf 117661570228358) (lf 103363488743436) (lf 117661570228358) (lf 117661570228358)) (node (lf 62129722499121) (lf 120957285662756) (lf 62129722499121) (lf 62129722499121)) (lf 3219847))) (node (node (node (lf 1269899) (lf 8264852997332330070040) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 1112503470458011718) (lf 35737416605737) (lf 35737416605737)) (node (lf 991329) (lf 13288128526) (lf 991329) (lf 991329)) (node (lf 114852675792889672658288700) (lf 9445804936808404729936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88520954929301) (lf 9150666016837537234984) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 6493947543058389352456) (lf 8120705081) (lf 8120705081)) (node (lf 53332689952801) (lf 114359142055956) (lf 53332689952801) (lf 53332689952801)) (lf 141304359002337)) (node (node (lf 4362346527) (lf 9298276011418640646208) (lf 4362346527) (lf 4362346527)) (node (lf 8523358271) (lf 5682263784414951669772) (lf 8523358271) (lf 8523358271)) (node (lf 13429734148749317144620) (lf 96767761055776) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375413)) (node (node (lf 101716168319113) (lf 98417028366350) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925259) (lf 120955675049996) (lf 1925259) (lf 1925259)) (node (lf 1153054011597390000) (lf 8781541988576371720240) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 864774700667502616)))) (node (node (node (node (lf 1138823) (lf 864783496760524840) (lf 1138823) (lf 1138823)) (node (lf 4094009357) (lf 1062947928283119636) (lf 4094009357) (lf 4094009357)) (node (lf 1513271053890756686) (lf 990873288056143886) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980582645) (lf 108864268189756) (lf 16980582645) (lf 16980582645))) (node (node (lf 96767761809544) (lf 9298023787849274884120) (lf 96767761809544) (lf 96767761809544)) (node (lf 16174686377) (lf 1112519964609069148) (lf 16174686377) (lf 16174686377)) (node (lf 8389369947) (lf 6493947549655459119124) (lf 8389369947) (lf 8389369947)) (lf 9445872513899808129212)) (node (node (lf 981886983952621706) (lf 9298113870836938735660) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9224227824150620029082) (lf 8707601867903835865096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345375905) (lf 87971265249306) (lf 141302345375905) (lf 141302345375905)) (lf 3195139)) (node (node (lf 15235063971) (lf 9372081028500401651824) (lf 15235063971) (lf 15235063971)) (node (lf 70922862534689) (lf 84671790792716) (lf 70922862534689) (lf 70922862534689)) (node (lf 69826572574767) (lf 8707854082677108604960) (lf 69826572574767) (lf 69826572574767)) (lf 3227993))) (node (node (node (lf 11074084997) (lf 1008908580441292858) (lf 11074084997) (lf 11074084997)) (node (lf 130304812916909) (lf 1112485875721568288) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832803989) (lf 1153006175592333326) (lf 14832803989) (lf 14832803989)) (node (lf 2023639) (lf 9445669823322025230406) (lf 2023639) (lf 2023639))) (node (node (lf 99516071190675) (lf 8264925058224903012382) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7674476113383164837896) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364418591) (lf 8707583860102396117012) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106302)) (node (node (lf 4093911053) (lf 8265006131814288850990) (lf 4093911053) (lf 4093911053)) (node (lf 68723839311925) (lf 9445624753240890982408) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676963) (lf 7674737332057157451802) (lf 15906676963) (lf 15906676963)) (lf 3260687)) (node (node (lf 125905424130181) (lf 1071955126732570632) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933327044768) (lf 90169349013516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9372026984762365821102) (lf 8781496945983028166692) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309933))) (node (node (node (lf 13355901063) (lf 1135030260728823904) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 16577232932) (lf 61026184060943) (lf 61026184060943)) (node (lf 794711) (lf 936845484885409806) (lf 794711) (lf 794711)) (node (lf 16980598971) (lf 120960238452816) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 8264979106917989695528) (lf 14429659287) (lf 14429659287)) (node (lf 1564823) (lf 6051198663690790535176) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 103364025614356) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590881)) (node (node (lf 122606352326811) (lf 8855301948771138011194) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 8781713103371979554824) (lf 139101174472885) (lf 139101174472885)) (node (lf 7449976939) (lf 129752707727386) (lf 7449976939) (lf 7449976939)) (lf 3424553)) (node (node (lf 15503515811) (lf 990890333708189708) (lf 15503515811) (lf 15503515811)) (node (lf 663623) (lf 8117459182130410602508) (lf 663623) (lf 663623)) (node (lf 132507192107185) (lf 8707863092075386617892) (lf 132507192107185) (lf 132507192107185)) (lf 3359103))) (node (node (node (lf 25840603750407) (lf 8264898033328603856920) (lf 25840603750407) (lf 25840603750407)) (node (lf 11215908654132681343016) (lf 13288128563) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12691900407449786155032) (lf 990906273405468686) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 139105067180253) (lf 129757136912476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101715631349909) (lf 8855220876281263800364) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 8191047997842755108872) (lf 12416622745) (lf 12416622745)) (node (lf 6510321697) (lf 8707854076080038838292) (lf 6510321697) (lf 6510321697)) (lf 141304358969537)) (node (node (lf 53330676293663) (lf 9150548947436481200212) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 7305577262904345001996) (lf 12953575611) (lf 12953575611)) (node (lf 132507057873125) (lf 8117414157129253093408) (lf 132507057873125) (lf 132507057873125)) (lf 3424567)) (node (node (lf 792726454291169416) (lf 120958292295694) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 122055186694156) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 8191345257408394657840) (lf 2007251) (lf 2007251)) (lf 1116976279800709144))))) (node (node (node (node (node (lf 286725) (lf 783713205909569566) (lf 286725) (lf 286725)) (node (lf 1342130966160048162) (lf 130853897093134) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449862223) (lf 140746884644876) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 122057602613296) (lf 2023603) (lf 2023603))) (node (node (lf 1216014783430770703) (lf 9150359763266782461976) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 132503030849709) (lf 1112519963132674118) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967087323) (lf 14764703758) (lf 14967087323) (lf 14967087323)) (node (lf 141304224719037) (lf 130856782774366) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828746454143238280) (lf 8855247897879028072492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416524441) (lf 7305631303900850290696) (lf 12416524441) (lf 12416524441)) (node (lf 8657838113) (lf 9445732846229017837588) (lf 8657838113) (lf 8657838113)) (lf 141304224686273)) (node (node (lf 10805829785) (lf 9150666042126304673878) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 8707529812508821061644) (lf 12819325087) (lf 12819325087)) (node (lf 139104396091621) (lf 8117459193125526880288) (lf 139104396091621) (lf 139104396091621)) (lf 3350935))) (node (node (node (lf 1335443) (lf 864785695783780396) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 846775146571595802) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 1153002877057400846) (lf 14698586323) (lf 14698586323)) (node (lf 16980549845) (lf 8707854098070271393852) (lf 16980549845) (lf 16980549845))) (node (node (lf 936845490254872712) (lf 8855401009271242670104) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1482931) (lf 15972810803) (lf 1482931) (lf 1482931)) (node (lf 123709890978005) (lf 8191048004439824875540) (lf 123709890978005) (lf 123709890978005)) (lf 70927023726687)) (node (node (lf 4093911067) (lf 9150666019036560490540) (lf 4093911067) (lf 4093911067)) (node (lf 35738222026797) (lf 96766150443016) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564843680) (lf 7305703371390492999706) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211529)) (node (node (lf 55528357437477) (lf 1112470480947937288) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197744801) (lf 6936696424625011425292) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507192090855) (lf 130852622024736) (lf 132507192090855) (lf 132507192090855)) (lf 3342685))) (node (node (node (lf 11074183301) (lf 1135012668542779456) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884109) (lf 990890335050367008) (lf 130304812884109) (lf 130304812884109)) (node (lf 6376054855) (lf 990879885126008846) (lf 6376054855) (lf 6376054855)) (node (lf 1153058410315284664) (lf 9445723866517553774662) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810731505810817156) (lf 6420241649148895789096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 9445363544462503018504) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202833862875) (lf 90169885884436) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841401)) (node (node (lf 6241624085) (lf 9150620984139798331438) (lf 6241624085) (lf 6241624085)) (node (lf 68723570810925) (lf 8781587002582412951560) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906676901) (lf 8191291202118238208026) (lf 15906676901) (lf 15906676901)) (lf 3195163)) (node (node (lf 8412490009117514285188) (lf 806229005090111500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1736836) (lf 8117360102938608271372) (lf 1736836) (lf 1736836)) (node (lf 62129856946257) (lf 8781541981979301953572) (lf 62129856946257) (lf 62129856946257)) (lf 3342703))) (node (node (node (lf 10268778631) (lf 1135043454868357240) (lf 10268778631) (lf 10268778631)) (node (lf 130854635831471) (lf 12013928496) (lf 130854635831471) (lf 130854635831471)) (node (lf 8120885273) (lf 891816085010481166) (lf 8120885273) (lf 8120885273)) (node (lf 16846119099) (lf 8707863116264642429008) (lf 16846119099) (lf 16846119099))) (node (node (lf 7895918115861830975622) (lf 9150539916047970631720) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 8117233999950018412552) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051153) (lf 8191246162823429537812) (lf 53332690051153) (lf 53332690051153)) (lf 70926621089889)) (node (node (lf 855771900802187414) (lf 8855446067257749012544) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1135012671898730676) (lf 846753699786244108) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16846266603) (lf 8117306070738196004896) (lf 16846266603) (lf 16846266603)) (lf 3260715)) (node (node (lf 10920724715757726105608) (lf 16577036300) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876635) (lf 9445624755439914237964) (lf 876635) (lf 876635)) (node (lf 141303419347121) (lf 103365904662576) (lf 141303419347121) (lf 141303419347121)) (lf 102263910064186)))) (node (node (node (node (lf 286739) (lf 1008893187278503966) (lf 286739) (lf 286739)) (node (lf 3288703013) (lf 806232304161914900) (lf 3288703013) (lf 3288703013)) (node (lf 14966989007) (lf 693635708220506126) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 130853695766576) (lf 1859795) (lf 1859795))) (node (node (lf 11879587981) (lf 7084333434206809341976) (lf 11879587981) (lf 11879587981)) (node (lf 11879686313) (lf 1112511167710609488) (lf 11879686313) (lf 11879686313)) (node (lf 14967070931) (lf 14898937870) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527069) (lf 140753327095916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959676955) (lf 9297996777246626889772) (lf 3959676955) (lf 3959676955)) (node (lf 4094124059) (lf 87970057289736) (lf 4094124059) (lf 4094124059)) (node (lf 123710025212065) (lf 8781713109969049321492) (lf 123710025212065) (lf 123710025212065)) (lf 141303956119745)) (node (node (lf 15100813471) (lf 9298240000213807661152) (lf 15100813471) (lf 15100813471)) (node (lf 17114325151) (lf 6051225687487578062860) (lf 17114325151) (lf 17114325151)) (node (lf 1135039063399416036) (lf 8781541979780278698016) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 837765197531136046) (lf 1409359877) (lf 1409359877)) (node (lf 33538124849165) (lf 999897533902471194) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 891797393312530446) (lf 14698569875) (lf 14698569875)) (node (lf 16443416757) (lf 130854501072956) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161191059) (lf 9150593950447406153752) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 630578715562180616) (lf 1482805) (lf 1482805)) (node (lf 123160135155924) (lf 6493974571253223391252) (lf 123160135155924) (lf 123160135155924)) (lf 141304358985967)) (node (node (lf 6241345557) (lf 6862999539014284247086) (lf 6241345557) (lf 6241345557)) (node (lf 4094124085) (lf 103363220307976) (lf 4094124085) (lf 4094124085)) (node (lf 15772459235) (lf 96767358402586) (lf 15772459235) (lf 15772459235)) (lf 3244301)) (node (node (lf 88255274414894044026257412) (lf 846775145363636232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197728433) (lf 8191075021639542636556) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203907735727) (lf 8117360116132747804708) (lf 140203907735727) (lf 140203907735727)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 1008923973604081750) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965025420) (lf 16577200160) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1108007568553951382) (lf 1071944679626637326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523849851) (lf 9445732873716808532038) (lf 8523849851) (lf 8523849851))) (node (node (lf 954862087049461892) (lf 8264925063722461151272) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515687) (lf 891787497707782152) (lf 1515687) (lf 1515687)) (node (lf 123710025097375) (lf 8117360107336654782484) (lf 123710025097375) (lf 123710025097375)) (lf 70927023808625)) (node (node (lf 18144022454287) (lf 7084387492795500675124) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 8781641045777941495816) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400238163494748198) (lf 120956614574106) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277089)) (node (node (lf 1368103) (lf 1112485874379390988) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9445525676248111906828) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 8707800041680603316260) (lf 62129856716849) (lf 62129856716849)) (lf 3424633))) (node (node (node (lf 11342651529) (lf 6420178589958019465240) (lf 11342651529) (lf 11342651529)) (node (lf 26941189365801) (lf 1112497972228702268) (lf 26941189365801) (lf 26941189365801)) (node (lf 991317) (lf 936857579513495566) (lf 991317) (lf 991317)) (node (lf 70926889492541) (lf 130855843250256) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1677893641) (lf 9150593959243499175976) (lf 1677893641) (lf 1677893641)) (node (lf 8120639541) (lf 8781316786604770230280) (lf 8120639541) (lf 8120639541)) (node (lf 8657838175) (lf 9445624759837960749076) (lf 8657838175) (lf 8657838175)) (lf 116061638501487749844697152)) (node (node (lf 999903581552459926) (lf 9150666030031676768320) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 9395355660) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 7674638256163890004000) (lf 1941613) (lf 1941613)) (lf 3211569)) (node (node (lf 97318121824393) (lf 1112519959240359948) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695883) (lf 8781587004781436207116) (lf 1695883) (lf 1695883)) (node (lf 1085498367919390896) (lf 8117459201921619902512) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 783709907374686232)))) (node (node (node (node (lf 1138821) (lf 1144001176099864606) (lf 1138821) (lf 1138821)) (node (lf 4094009381) (lf 1112497969544347668) (lf 4094009381) (lf 4094009381)) (node (lf 16040845519) (lf 846758097832804366) (lf 16040845519) (lf 16040845519)) (node (lf 8389599349) (lf 7674737350748855124028) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027071625) (lf 9150368770466037219352) (lf 14027071625) (lf 14027071625)) (node (lf 16174686381) (lf 14765416540) (lf 16174686381) (lf 16174686381)) (node (lf 16846119067) (lf 17180917774) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131228)) (node (node (lf 102815008776339) (lf 9150449846254446313516) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001394393243) (lf 8117306057544056471560) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345474257) (lf 7305631313796454940698) (lf 141302345474257) (lf 141302345474257)) (lf 9482770506746634698944)) (node (node (lf 1008911880453079192) (lf 9372081019704308629600) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862567473) (lf 7674539165976971395084) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135039063399366828) (lf 114359947362336) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211601))) (node (node (node (lf 2483200005) (lf 1116988374428614702) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 1071955127940530202) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 10334978062) (lf 121510330785941) (lf 121510330785941)) (node (lf 2040055) (lf 114362497499206) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 9372026936926361485336) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 6051162634893771505672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826911) (lf 8117288049742616723476) (lf 1826911) (lf 1826911)) (lf 140204578824415)) (node (node (lf 2214764557) (lf 7084387489496965791790) (lf 2214764557) (lf 2214764557)) (node (lf 8389107771) (lf 108860778528776) (lf 8389107771) (lf 8389107771)) (node (lf 15772442787) (lf 8117414153830718210074) (lf 15772442787) (lf 15772442787)) (lf 3162383)) (node (node (lf 125905692565667) (lf 990890333439754248) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545776) (lf 6936714439023520940044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9372026984762366017742) (lf 8117414159328276348964) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 1080987065200279648) (lf 10134560903) (lf 10134560903)) (node (lf 4228259887) (lf 1112497970618089508) (lf 4228259887) (lf 4228259887)) (node (lf 712789) (lf 990882084149297166) (lf 712789) (lf 712789)) (node (lf 17114833147) (lf 8781713137456840015942) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893331) (lf 7084360464600666636328) (lf 10268893331) (lf 10268893331)) (node (lf 1466535) (lf 1062924286097997832) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 9445525680646158417940) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023743041)) (node (node (lf 52228882915343) (lf 9298023803242437673012) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 129751499767816) (lf 139100906021045) (lf 139100906021045)) (node (lf 1108016365720846502) (lf 122056126218266) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3326245)) (node (node (lf 11342766243) (lf 891811141905858572) (lf 11342766243) (lf 11342766243)) (node (lf 126457663250566) (lf 8707709956493916209164) (lf 126457663250566) (lf 126457663250566)) (node (lf 70926083956785) (lf 8707854084876131860516) (lf 70926083956785) (lf 70926083956785)) (lf 3391869))) (node (node (node (lf 1155085) (lf 8855148807692109463576) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 990900781685899334) (lf 62125695672361) (lf 62125695672361)) (node (lf 794649) (lf 1062958370958917646) (lf 794649) (lf 794649)) (node (lf 141304224768237) (lf 122060555403356) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 84122774184073) (lf 9298239969427482083368) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120639513) (lf 6936669400828223897608) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 8707800032884510294036) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002305)) (node (node (lf 6509830175) (lf 9372062987713613070400) (lf 6509830175) (lf 6509830175)) (node (lf 4228341791) (lf 5903624713299868942348) (lf 4228341791) (lf 4228341791)) (node (lf 13429788193594314407980) (lf 8781442900588476366880) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3391797)) (node (node (lf 101716705222793) (lf 108863664209934) (lf 101716705222793) (lf 101716705222793)) (node (lf 128657491869834) (lf 8707854071681992327180) (lf 128657491869834) (lf 128657491869834)) (node (lf 2023669) (lf 8117504237917893689392) (lf 2023669) (lf 2023669)) (lf 963853892469833752)))) (node (node (node (node (lf 1204359) (lf 1008898684836642856) (lf 1204359) (lf 1204359)) (node (lf 7315365933) (lf 1112518860265586708) (lf 7315365933) (lf 7315365933)) (node (lf 15101206735) (lf 999880487445102606) (lf 15101206735) (lf 15101206735)) (node (lf 16712114405) (lf 8707755018878469062716) (lf 16712114405) (lf 16712114405))) (node (node (lf 114359947853960) (lf 7896161310237346398232) (lf 114359947853960) (lf 114359947853960)) (node (lf 8855301943827497320616) (lf 14899634270) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510321749) (lf 6936669407425293664276) (lf 6510321749) (lf 6510321749)) (lf 9335178535360133824700)) (node (node (lf 981886983751221386) (lf 8855446056262632734764) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1126003273486450842) (lf 8781388844198808289288) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214564942032) (lf 7674584209669826576410) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227907)) (node (node (lf 15235080355) (lf 9372081032898448162936) (lf 15235080355) (lf 15235080355)) (node (lf 70922862469153) (lf 8707556834106585333772) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826438324271) (lf 8781641058972081029152) (lf 69826438324271) (lf 69826438324271)) (lf 3178845))) (node (node (node (lf 1122437) (lf 963875882702389312) (lf 1122437) (lf 1122437)) (node (lf 130304007577741) (lf 1112492472791433248) (lf 130304007577741) (lf 130304007577741)) (node (lf 134705007206549) (lf 792721498568917006) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 8191345269503022563398) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 8265105202209998159902) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 8117197971152999383048) (lf 103915996881045) (lf 103915996881045)) (node (lf 105784551419033653416149022) (lf 8781370836397368541204) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881521099733975230)) (node (node (lf 6241394701) (lf 8855301942174068244526) (lf 6241394701) (lf 6241394701)) (node (lf 4362575917) (lf 8117504215927661133832) (lf 4362575917) (lf 4362575917)) (node (lf 130307497681061) (lf 8117459189826991996954) (lf 130307497681061) (lf 130307497681061)) (lf 3293455)) (node (node (lf 99517413499013) (lf 1112519958971924488) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602263833815416992) (lf 8707601870102859120652) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9372026984762097385646) (lf 8117459195324550135844) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342701))) (node (node (node (lf 13356032135) (lf 1144037459983581280) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 1062947929356861476) (lf 3154436111) (lf 3154436111)) (node (lf 8120967255) (lf 990888681219162126) (lf 8120967255) (lf 8120967255)) (node (lf 17114816747) (lf 8707854109065387671632) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429642899) (lf 8265006128515753967656) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 6493920521460625080328) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 8707709960891962720276) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889590849)) (node (node (lf 122606352326807) (lf 9298023806540972556346) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472877) (lf 9445804897225986129928) (lf 139101174472877) (lf 139101174472877)) (node (lf 893035) (lf 130852219371546) (lf 893035) (lf 893035)) (lf 3457321)) (node (node (lf 15503581351) (lf 1112510063635562508) (lf 15503581351) (lf 15503581351)) (node (lf 581641) (lf 8191246158425383026700) (lf 581641) (lf 581641)) (node (lf 141303419363537) (lf 129753378816036) (lf 141303419363537) (lf 141303419363537)) (lf 3383707))) (node (node (node (lf 43433863667727) (lf 9371702677753190219800) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124826914795126824) (lf 13289021510) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1794139) (lf 999913472794427406) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 130856648556636) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715094446217) (lf 9150368781461153497132) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 84671522357256) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 8781641052375011262484) (lf 70925010313297) (lf 70925010313297)) (lf 141304358904033)) (node (node (lf 4362346521) (lf 9150593983432754987092) (lf 4362346521) (lf 4362346521)) (node (lf 12953575599) (lf 7674512144379207122956) (lf 12953575599) (lf 12953575599)) (node (lf 139104396091627) (lf 103364830920736) (lf 139104396091627) (lf 139104396091627)) (lf 3473719)) (node (node (lf 828759099802173576) (lf 122057803939854) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449747535) (lf 8707863078881247084556) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 120958090969136) (lf 2007219) (lf 2007219)) (lf 1134990678310223896))))) (node (node (node (node (node (lf 548869) (lf 837756401438113822) (lf 548869) (lf 548869)) (node (lf 1342130966965370924) (lf 135805658841102) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6375989263) (lf 8781713105571002810380) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 8781650074967428808752) (lf 2056419) (lf 2056419))) (node (node (lf 10805682313) (lf 9297933715856727310360) (lf 10805682313) (lf 10805682313)) (node (lf 132503030849705) (lf 990906279244038224) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832853203) (lf 1062970465587003406) (lf 14832853203) (lf 14832853203)) (node (lf 141304224653533) (lf 140752387571806) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828750302635278472) (lf 9297969755648862617644) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622825) (lf 7674566185375712411656) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 129752305074196) (lf 70925010214945) (lf 70925010214945)) (lf 141304224555201)) (node (node (lf 106113677910169) (lf 9298239994716249522262) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 8781316788803793485836) (lf 17114325179) (lf 17114325179)) (node (lf 132507057823917) (lf 8191246169420499304480) (lf 132507057823917) (lf 132507057823917)) (lf 3375425))) (node (node (node (lf 729663413244969092) (lf 1008900883859898412) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 33538393350157) (lf 891811142845382682) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 738675003700232206) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 8781641074365243818044) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111379) (lf 9150548914451132366872) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 15973376110) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 84672327663636) (lf 139103322218715) (lf 139103322218715)) (lf 70927023595583)) (node (node (lf 6241394715) (lf 9298239971626505338924) (lf 6241394715) (lf 6241394715)) (node (lf 4362575931) (lf 8781442887394336833544) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214430625952) (lf 7674638252865355120666) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3227913)) (node (node (lf 55528894308389) (lf 806229004821676040) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171377) (lf 7305631306099873546252) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203907735787) (lf 140748226822176) (lf 140203907735787) (lf 140203907735787)) (lf 3162463))) (node (node (node (lf 1220741) (lf 1144019867797536832) (lf 1220741) (lf 1220741)) (node (lf 846773498580074636) (lf 1112510064977739808) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609976631495) (lf 999887084514967566) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 122059079008326) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954846693886673028) (lf 6641611585233067819048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123072213014) (lf 720650709317566472) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 8707601874500905631764) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841393)) (node (node (lf 6241624077) (lf 9298194936729743179822) (lf 6241624077) (lf 6241624077)) (node (lf 8389107765) (lf 9445669789237164769288) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 114359544709146) (lf 16443547813) (lf 16443547813)) (lf 3490077)) (node (node (lf 8412526037914533249156) (lf 806232303625043980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1867908) (lf 96766418878476) (lf 1867908) (lf 1867908)) (node (lf 62129856946225) (lf 8117504231320823922724) (lf 62129856946225) (lf 62129856946225)) (lf 3482023))) (node (node (node (lf 11342520455) (lf 1144050654123114616) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176731410598) (lf 16577331248) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 794709) (lf 990895278289027086) (lf 794709) (lf 794709)) (node (lf 9372081034554964132026) (lf 8781650092559614853200) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1253401) (lf 8265105207707556298792) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 8191020976244990836744) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329693) (lf 108861583835156) (lf 70925010329693) (lf 70925010329693)) (lf 70926621089857)) (node (node (lf 999887088878043286) (lf 9150593972437638709312) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1135012671898730668) (lf 891789696731037708) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040943843) (lf 90170691190816) (lf 16040943843) (lf 16040943843)) (lf 3309867)) (node (node (lf 10920724719606218145800) (lf 1062947927746248716) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486246157188972610) (lf 8117504218126684389388) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057660081) (lf 8707709976285125509168) (lf 132507057660081) (lf 132507057660081)) (lf 711652313336627224)))) (node (node (node (node (lf 548899) (lf 1080950781316562974) (lf 548899) (lf 548899)) (node (lf 4094042157) (lf 806234503185203220) (lf 4094042157) (lf 4094042157)) (node (lf 16040730831) (lf 720657306387382286) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 140749300564016) (lf 1859763) (lf 1859763))) (node (node (lf 14027071629) (lf 7895990173451506008088) (lf 14027071629) (lf 14027071629)) (node (lf 132503030833321) (lf 13960110160) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846151899) (lf 1071978764487606286) (lf 16846151899) (lf 16846151899)) (node (lf 139104664527037) (lf 140753461313646) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107160603) (lf 7822284272944942678060) (lf 6107160603) (lf 6107160603)) (node (lf 94905178124558541550665754) (lf 8707583853505326350344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490641) (lf 9445804903823055896596) (lf 141302345490641) (lf 141302345490641)) (lf 9482770506747171700960)) (node (node (lf 12953329817) (lf 9372026976508780085344) (lf 12953329817) (lf 12953329817)) (node (lf 9371810785588751483038) (lf 6493947545257412608012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1080994218402152620) (lf 9445624766435030515744) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3293515))) (node (node (node (lf 2483101701) (lf 954858787842981934) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 12013748250) (lf 59927477723173) (lf 59927477723173)) (node (lf 981902380739747986) (lf 936833390257324046) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 991351) (lf 140750105870396) (lf 991351) (lf 991351))) (node (node (lf 10403111059) (lf 9298167903037351002136) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 5460866824533992112136) (lf 33538661720085) (lf 33538661720085)) (node (lf 138553499295962) (lf 6936696429023057936404) (lf 138553499295962) (lf 138553499295962)) (lf 141304358985951)) (node (node (lf 4093861901) (lf 7084360467899201519662) (lf 4093861901) (lf 4093861901)) (node (lf 68723570860085) (lf 8781496930589865377800) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789603) (lf 8707655920994969059354) (lf 15369789603) (lf 15369789603)) (lf 3260685)) (node (node (lf 99517145063587) (lf 936847137911209992) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197728417) (lf 87970325725196) (lf 141300197728417) (lf 141300197728417)) (node (lf 140203773485287) (lf 96768029491236) (lf 140203773485287) (lf 140203773485287)) (lf 3342687))) (node (node (node (lf 1543626759) (lf 1117010364661170262) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 1062947929088426016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108003719927611542) (lf 792723697592205326) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615675) (lf 129755660517446) (lf 8389615675) (lf 8389615675))) (node (node (lf 954862087250813060) (lf 8855220874082240544808) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515671) (lf 936823494652575752) (lf 1515671) (lf 1515671)) (node (lf 140202833862815) (lf 8191147083631627206676) (lf 140202833862815) (lf 140202833862815)) (lf 70927023808609)) (node (node (lf 52229017165851) (lf 8855274923874838855732) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 122054918258696) (lf 106115557187757) (lf 106115557187757)) (node (lf 13208400242012120989734) (lf 8707854079378573721626) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3178789)) (node (node (lf 3154452519) (lf 846775145632071692) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 7305757406889440149516) (lf 127008023044231) (lf 127008023044231)) (node (lf 70926084186193) (lf 8781587017975575740452) (lf 70926084186193) (lf 70926084186193)) (lf 3449251))) (node (node (node (lf 756688309476966532) (lf 7084261376612771282968) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 62125695688749) (lf 1112510066856788028) (lf 62125695688749) (lf 62125695688749)) (node (lf 696345) (lf 990900775847247886) (lf 696345) (lf 696345)) (node (lf 70926889361469) (lf 140751448047696) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2214797321) (lf 9298167911833444024360) (lf 2214797321) (lf 2214797321)) (node (lf 4362543145) (lf 9445399573259522048008) (lf 4362543145) (lf 4362543145)) (node (lf 6510338081) (lf 8117504222524730900500) (lf 6510338081) (lf 6510338081)) (lf 141304359002361)) (node (node (lf 1318945) (lf 9298239982621621616704) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 1062926485121253388) (lf 4362592315) (lf 4362592315)) (node (lf 68727060930661) (lf 8117360113933724549152) (lf 68727060930661) (lf 68727060930661)) (lf 3309873)) (node (node (lf 101716705222821) (lf 1153019920293822476) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 9445669791436188024844) (lf 1925339) (lf 1925339)) (node (lf 9445818464107209818288) (lf 108863462883376) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 783709902542848024)))) (node (node (node (node (lf 1204357) (lf 774711504212951080) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 936847138716516372) (lf 3020201997) (lf 3020201997)) (node (lf 1071978771065200838) (lf 891794094777597966) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 8121131061) (lf 8117459208518689669180) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202697) (lf 8264952076524132401176) (lf 14027202697) (lf 14027202697)) (node (lf 12953460905) (lf 1112518865097424988) (lf 12953460905) (lf 12953460905)) (node (lf 9224371956933029675162) (lf 1071986461069115406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131196)) (node (node (lf 837756402512576650) (lf 9298023798844391161900) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844221082) (lf 8191093033839028895752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890896033) (lf 7674566195271317061658) (lf 123709890896033) (lf 123709890896033)) (lf 9482770504547611443392)) (node (node (lf 303139) (lf 9298276037806919712880) (lf 303139) (lf 303139)) (node (lf 70922862567457) (lf 8117261023746805940236) (lf 70922862567457) (lf 70922862567457)) (node (lf 1957999) (lf 8191345248612301635616) (lf 1957999) (lf 1957999)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 1008905281906409524) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 806234503990509600) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916693) (lf 1062934181702746126) (lf 14295916693) (lf 14295916693)) (node (lf 2089207) (lf 8707800060372300988486) (lf 2089207) (lf 2089207))) (node (node (lf 29138736029715) (lf 7895981169550786134046) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447589) (lf 6936606350433440595976) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001951) (lf 8191075026037589147668) (lf 53332690001951) (lf 53332690001951)) (lf 140203773386943)) (node (node (lf 4093911061) (lf 9150422825756193669166) (lf 4093911061) (lf 4093911061)) (node (lf 35738221977645) (lf 8707754990291166740488) (lf 35738221977645) (lf 35738221977645)) (node (lf 1053968771944571042) (lf 103364428267546) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3211535)) (node (node (lf 125905692598437) (lf 12013600776) (lf 125905692598437) (lf 125905692598437)) (node (lf 9445602264933595545760) (lf 7305649320498383061004) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9372026984762366017710) (lf 103365099356196) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 1080987063388209219) (lf 11208302727) (lf 11208302727)) (node (lf 3288719375) (lf 936847139790258212) (lf 3288719375) (lf 3288719375)) (node (lf 8120885333) (lf 11006148622) (lf 8120885333) (lf 8120885333)) (node (lf 16980599019) (lf 9445795924111591833670) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671562903) (lf 8264952085320225423400) (lf 10671562903) (lf 10671562903)) (node (lf 1466519) (lf 1071931485486956552) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 7305757411287486660628) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023611969)) (node (node (lf 88521357615255) (lf 8855446060660679245876) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 130851011411976) (lf 139100906021037) (lf 139100906021037)) (node (lf 1108012517094375590) (lf 8707863086577828479002) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375401)) (node (node (lf 11342766215) (lf 1112497969007476748) (lf 11342766215) (lf 11342766215)) (node (lf 126458200121478) (lf 8781496932788888633356) (lf 126458200121478) (lf 126458200121478)) (node (lf 141303419363565) (lf 8781641061171104284708) (lf 141303419363565) (lf 141303419363565)) (lf 3416479))) (node (node (node (lf 147337511018500) (lf 9150296712871999160344) (lf 147337511018500) (lf 147337511018500)) (node (lf 62126769446957) (lf 1112510067527876678) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967193) (lf 1071965570347876366) (lf 8120967193) (lf 8120967193)) (node (lf 141304224768221) (lf 8781650099156684619868) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88520954929289) (lf 7084333445201925619756) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526453) (lf 7674539163777948139528) (lf 12953526453) (lf 12953526453)) (node (lf 6510321745) (lf 8781587009179482718228) (lf 6510321745) (lf 6510321745)) (lf 141304358969585)) (node (node (lf 35736342749209) (lf 9372081002112122585152) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228243487) (lf 6493920523659648335884) (lf 4228243487) (lf 4228243487)) (node (lf 13429788191944845590572) (lf 9445525687243228184608) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473717)) (node (node (lf 6789194545579406164104) (lf 135802974158862) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 8781641047976964751372) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 8191291214212866113584) (lf 2056437) (lf 2056437)) (lf 1008889888743620632)))) (node (node (node (node (lf 1335431) (lf 1080956278874701864) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 1153019920830693396) (lf 7315234829) (lf 7315234829)) (node (lf 16175079633) (lf 9932275726) (lf 16175079633) (lf 16175079633)) (node (lf 16712114389) (lf 8781541995173441486908) (lf 16712114389) (lf 16712114389))) (node (node (lf 114361021595784) (lf 8265096191712208519192) (lf 114361021595784) (lf 114361021595784)) (node (lf 1466419) (lf 1062971569863491678) (lf 1466419) (lf 1466419)) (node (lf 8389402717) (lf 7305604288900155785236) (lf 8389402717) (lf 8389402717)) (lf 9445872510601273245884)) (node (node (lf 8043618172539877081226) (lf 9150593961442522431532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126004372998078618) (lf 9445471630853560107016) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714698912) (lf 8117306067439661121562) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3318163)) (node (node (lf 1017911383462019235) (lf 806221308240166920) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268288241712) (lf 8781343810401557757964) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 110621361578709332567834702) (lf 122056528871456) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3195229))) (node (node (node (lf 10000375941) (lf 1008911878976176192) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 891811143248035872) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443416725) (lf 846764694902669326) (lf 16443416725) (lf 16443416725)) (node (lf 8658034805) (lf 120959567364166) (lf 8658034805) (lf 8658034805))) (node (node (lf 117110136283283) (lf 8855401012569777553438) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 8190984947447971807240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105785658228184424664121374) (lf 6493992585651732906004) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445881518900173848766)) (node (node (lf 6241624097) (lf 9298023799943902789678) (lf 6241624097) (lf 6241624097)) (node (lf 68723839311917) (lf 8191291192222633558024) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369789605) (lf 108861986488346) (lf 15369789605) (lf 15369789605)) (lf 3326223)) (node (node (lf 125906229502117) (lf 1153019920025387016) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 8781388846397831544844) (lf 581699) (lf 581699)) (node (lf 9372022478413690945710) (lf 8191246171619522560036) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3162479))) (node (node (node (lf 891803995751907463) (lf 1117024658312331376) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 7449468943) (lf 891811144321777712) (lf 7449468943) (lf 7449468943)) (node (lf 6510272537) (lf 999895880608120846) (lf 6510272537) (lf 6510272537)) (node (lf 17114816731) (lf 8781641085360360095824) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671546503) (lf 8855301938875533361192) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 6936642379230459625480) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 8781496937186935144468) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889525345)) (node (node (lf 122608365609119) (lf 8855446063959214129210) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971885) (lf 693631310173945868) (lf 139100905971885) (lf 139100905971885)) (node (lf 909419) (lf 140747824168986) (lf 909419) (lf 909419)) (lf 3162411)) (node (node (lf 15503515783) (lf 999897532962947084) (lf 15503515783) (lf 15503515783)) (node (lf 663561) (lf 108861046964236) (lf 663561) (lf 663561)) (node (lf 141303419363505) (lf 130852890460196) (lf 141303419363505) (lf 141303419363505)) (lf 3408255))) (node (node (node (lf 1215997190170861574) (lf 6420241640352802766872) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11216124835161333678124) (lf 13288529990) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376104027) (lf 13959299086) (lf 6376104027) (lf 6376104027)) (node (lf 139105067049149) (lf 140752253354076) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101715631349897) (lf 9371729710346070769708) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 8781343808202534502408) (lf 12953526441) (lf 12953526441)) (node (lf 53332555735073) (lf 9445723839029763080212) (lf 53332555735073) (lf 53332555735073)) (lf 141304358904001)) (node (node (lf 6510092321) (lf 9372026969911710318676) (lf 6510092321) (lf 6510092321)) (node (lf 12953575583) (lf 8117234002149041668108) (lf 12953575583) (lf 12953575583)) (node (lf 132507057873069) (lf 8707709967489032486944) (lf 132507057873069) (lf 132507057873069)) (lf 3359035)) (node (node (lf 828759099802157192) (lf 1466382) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436465167) (lf 8781650055176219508748) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 8707854091473201627184) (lf 2056439) (lf 2056439)) (lf 1143997877564981272))))) (node (node (node (node (node (lf 286727) (lf 864777999202385950) (lf 286727) (lf 286727)) (node (lf 1342130966965354530) (lf 140749501890574) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449731087) (lf 9445795892225754628108) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 9445732861622180626480) (lf 2056403) (lf 2056403))) (node (node (lf 11879424137) (lf 9371720692151699734552) (lf 11879424137) (lf 11879424137)) (node (lf 12953460911) (lf 1112510068198965328) (lf 12953460911) (lf 12953460911)) (node (lf 16846135515) (lf 1071977664975962126) (lf 16846135515) (lf 16846135515)) (node (lf 141304224653501) (lf 8781713150650979549278) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 828750302635262088) (lf 7084387488397454164012) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 8117288043145546956808) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212113) (lf 130851816718356) (lf 123710025212113) (lf 123710025212113)) (lf 141303956250849)) (node (node (lf 123705863954585) (lf 8855473106447699329120) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 9445399575458545303564) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091565) (lf 108862389141536) (lf 139104396091565) (lf 139104396091565)) (lf 3440961))) (node (node (node (lf 1089541) (lf 1080958477897957420) (lf 1089541) (lf 1089541)) (node (lf 59927477755949) (lf 936847139119169562) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 792718200033984526) (lf 14698602707) (lf 14698602707)) (node (lf 16443547861) (lf 122058407919676) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 8412724187497681911832) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 16577839214) (lf 1466531) (lf 1466531)) (node (lf 139103322218709) (lf 8707556838504631844884) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711704186634747966)) (node (node (lf 1812111373) (lf 9372026947921477763116) (lf 1812111373) (lf 1812111373)) (node (lf 68723839311931) (lf 7305757404690416893960) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 8117360110635189665818) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 1112477078017802248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557171361) (lf 7674566187574735667212) (lf 106115557171361) (lf 106115557171361)) (node (lf 140203907735783) (lf 7305703376888051138596) (lf 140203907735783) (lf 140203907735783)) (lf 3211615))) (node (node (node (lf 1351813) (lf 1008922874092453972) (lf 1351813) (lf 1351813)) (node (lf 1062952877965025444) (lf 1112511164489383968) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 122609976533143) (lf 10737680398) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708437688) (lf 8707863110767084290118) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 954862087250813074) (lf 6862972514117985091624) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1515699) (lf 738665108095483912) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 7305703368091958116372) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841377)) (node (node (lf 10478164998020239933460) (lf 9298239972726016966702) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 8389107757) (lf 8191345235418162102280) (lf 8389107757) (lf 8389107757)) (node (lf 1099008066820260004) (lf 8707800036183045177370) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178785)) (node (node (lf 8412526040113556504708) (lf 1112477078286237708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15302557828) (lf 8707655913298387664908) (lf 15302557828) (lf 15302557828)) (node (lf 70926084202577) (lf 8191291207615796346916) (lf 70926084202577) (lf 70926084202577)) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 1144052853146370172) (lf 92919001325703) (lf 92919001325703)) (node (lf 130854635823270) (lf 1153057306105086000) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967253) (lf 12616957966) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 9445732879214366670928) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 9150548923247225389096) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639465) (lf 81372987424776) (lf 3825639465) (lf 3825639465)) (node (lf 53332690051105) (lf 8707754996888236507156) (lf 53332690051105) (lf 53332690051105)) (lf 70926620958785)) (node (node (lf 999903581619609754) (lf 9298167925027583557696) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1135011022429913260) (lf 936825693675831308) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16846282987) (lf 8707601881097975398432) (lf 16846282987) (lf 16846282987)) (lf 3326251)) (node (node (lf 97318121824421) (lf 1112518859728715788) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794255) (lf 8191291194421656813580) (lf 1794255) (lf 1794255)) (node (lf 141303419117745) (lf 9445579739234849751088) (lf 141303419117745) (lf 141303419117745)) (lf 711652308504789016)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116979578335592478) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288702989) (lf 1112485874916261908) (lf 3288702989) (lf 3288702989)) (node (lf 14966972615) (lf 738671705165299726) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 8781713125362212110384) (lf 1728691) (lf 1728691))) (node (node (lf 14027202701) (lf 8264925054926368129048) (lf 14027202701) (lf 14027202701)) (node (lf 12953460909) (lf 16577593424) (lf 12953460909) (lf 12953460909)) (node (lf 14967070875) (lf 15838576654) (lf 14967070875) (lf 14967070875)) (lf 139104664395965)) (node (node (lf 6107389979) (lf 7896071249239915102252) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559963) (lf 6936714436824497684488) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025113761) (lf 6051252716781923729434) (lf 123710025113761) (lf 123710025113761)) (lf 9482770506747171700928)) (node (node (lf 15100813465) (lf 9298276029010826690656) (lf 15100813465) (lf 15100813465)) (node (lf 1581121) (lf 6936669403027247153164) (lf 1581121) (lf 1581121)) (node (lf 1135039063399415980) (lf 8117504229121800667168) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 1008901983371526190) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 16577151002) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 990876586591076366) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 8117504250012521594950) (lf 1040503) (lf 1040503))) (node (node (lf 14161240211) (lf 9150666008041444212760) (lf 14161240211) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 5682227753418909384712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138553297944788) (lf 7305631310497920057364) (lf 138553297944788) (lf 138553297944788)) (lf 141304358887647)) (node (node (lf 6241345549) (lf 9150395804158429397038) (lf 6241345549) (lf 6241345549)) (node (lf 4094124077) (lf 7674737322161552801800) (lf 4094124077) (lf 4094124077)) (node (lf 15772475619) (lf 9445525683944693301274) (lf 15772475619) (lf 15772475619)) (lf 3293453)) (node (node (lf 125905424130211) (lf 1112503466297262088) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197695649) (lf 8707583855704349605900) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407411994799) (lf 8707655926492527198244) (lf 131407411994799) (lf 131407411994799)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 1135024763170685014) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 1112518861070893088) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108007568553853078) (lf 846766893925957646) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8523833435) (lf 130855172161606) (lf 8523833435) (lf 8523833435))) (node (node (lf 1237015) (lf 9150368779262130241576) (lf 1237015) (lf 1237015)) (node (lf 2023609) (lf 990866690986328072) (lf 2023609) (lf 2023609)) (node (lf 140202699612375) (lf 96766955749396) (lf 140202699612375) (lf 140202699612375)) (lf 70927023808577)) (node (node (lf 34636831121423) (lf 9297996781644673400884) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 8707863076682223829000) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407143526599) (lf 8781641055673546145818) (lf 131407143526599) (lf 131407143526599)) (lf 3227941)) (node (node (lf 6912548903) (lf 1112492471449255948) (lf 6912548903) (lf 6912548903)) (node (lf 126458200178887) (lf 8117414146134136815628) (lf 126458200178887) (lf 126458200178887)) (node (lf 70926084186161) (lf 8191345250811324891172) (lf 70926084186161) (lf 70926084186161)) (lf 3187075))) (node (node (node (lf 1155211) (lf 7822131139562495524888) (lf 1155211) (lf 1155211)) (node (lf 62125695688745) (lf 12617932860) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120868889) (lf 999907975236206606) (lf 8120868889) (lf 8120868889)) (node (lf 68726792364093) (lf 8781713142954398154832) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84626873552489231146975240) (lf 9371954888128416448552) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543129) (lf 5903651732698609958920) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329681) (lf 8191291198819703324692) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002353)) (node (node (lf 2214846489) (lf 9372026958916594040896) (lf 2214846489) (lf 2214846489)) (node (lf 4362592303) (lf 1152998479010840588) (lf 4362592303) (lf 4362592303)) (node (lf 13429788193594314408036) (lf 8191147090228696973344) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326257)) (node (node (lf 97318121808009) (lf 98416222961678) (lf 97318121808009) (lf 97318121808009)) (node (lf 1794187) (lf 8191345237617185357836) (lf 1794187) (lf 1794187)) (node (lf 1153054011731607728) (lf 8707755012281399296048) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 837753102903230488)))) (node (node (node (node (lf 1335429) (lf 783718703467708456) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 12013699092) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 936830091722391566) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 8191246184813662093372) (lf 8389566517) (lf 8389566517))) (node (node (lf 14027202721) (lf 8265006119719660945432) (lf 14027202721) (lf 14027202721)) (node (lf 132504104607913) (lf 1071977669606621276) (lf 132504104607913) (lf 132504104607913)) (node (lf 1810525) (lf 5903651739295679725588) (lf 1810525) (lf 1810525)) (lf 9445872513900345000124)) (node (node (lf 981871590588432522) (lf 8265096202707324796972) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1126004373065261234) (lf 90169080578056) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345474209) (lf 8117288053041151606810) (lf 141302345474209) (lf 141302345474209)) (lf 9482761497348356702400)) (node (node (lf 11208532131) (lf 9372063014101892137072) (lf 11208532131) (lf 11208532131)) (node (lf 70922862534705) (lf 8191048000041778364428) (lf 70922862534705) (lf 70922862534705)) (node (lf 62129856929839) (lf 120957017227296) (lf 62129856929839) (lf 62129856929839)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 864793392365174842) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511117) (lf 806241101060374560) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443482325) (lf 1071941381091704846) (lf 16443482325) (lf 16443482325)) (node (lf 2023655) (lf 8781587036667273412678) (lf 2023655) (lf 2023655))) (node (node (lf 3556974613) (lf 8264916051025648255006) (lf 3556974613) (lf 3556974613)) (node (lf 103916265447573) (lf 7305541231908302716936) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364451359) (lf 87970862596116) (lf 69825364451359) (lf 69825364451359)) (lf 9445881521099734106334)) (node (node (lf 6241394709) (lf 9297996778346138517550) (lf 6241394709) (lf 6241394709)) (node (lf 4362575925) (lf 8781541966586139164680) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 8781496940485470027802) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 125906229469349) (lf 16577003528) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595480224) (lf 7674584201973245181964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8855513644349823500462) (lf 8707709969688055742500) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260781))) (node (node (node (lf 13355786375) (lf 1117015862219309152) (lf 13355786375) (lf 13355786375)) (node (lf 7449485359) (lf 12013830180) (lf 7449485359) (lf 7449485359)) (node (lf 5839167513) (lf 891809487940616206) (lf 5839167513) (lf 5839167513)) (node (lf 16980599003) (lf 8191345275000580702288) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893319) (lf 7084387486198430908456) (lf 10268893319) (lf 10268893319)) (node (lf 1564839) (lf 5903624711100845686792) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 8117414150532183326740) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590897)) (node (node (lf 105014166282395) (lf 9298239976024551850036) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138605) (lf 140746616209416) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925227) (lf 8781650062872800903194) (lf 1925227) (lf 1925227)) (lf 3408169)) (node (node (lf 15503532199) (lf 936847138179645452) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575865442438) (lf 7674737324360576057356) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507192107217) (lf 122056797306916) (lf 132507192107217) (lf 132507192107217)) (lf 3441021))) (node (node (node (lf 94567463469188) (lf 6420223625954293252120) (lf 94567463469188) (lf 94567463469188)) (node (lf 62126769446953) (lf 999907980940656710) (lf 62126769446953) (lf 62126769446953)) (node (lf 991257) (lf 1153030364848504846) (lf 991257) (lf 991257)) (node (lf 141304224768189) (lf 9445732885811436437596) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88520954912905) (lf 8264925065921484406828) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622761) (lf 8117261021547782684680) (lf 12416622761) (lf 12416622761)) (node (lf 8657838173) (lf 120956211920916) (lf 8657838173) (lf 8657838173)) (lf 141304358969569)) (node (node (lf 53328528793625) (lf 8265105231896812109908) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 6936642381429482881036) (lf 8523341855) (lf 8523341855)) (node (lf 13429788193594314358828) (lf 7305757417884556427296) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359031)) (node (node (lf 828759099802173604) (lf 114361222430734) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465223) (lf 9445723834631716569100) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 114361021104176) (lf 2007267) (lf 2007267)) (lf 1080947482781679640)))) (node (node (node (node (lf 1204363) (lf 783720902490964012) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 806232304564568090) (lf 33538393350181) (lf 33538393350181)) (node (lf 131956429430990) (lf 1062930883167813646) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712114357) (lf 114361826410556) (lf 16712114357) (lf 16712114357))) (node (node (lf 114361021759628) (lf 9150539907251877609496) (lf 114361021759628) (lf 114361021759628)) (node (lf 434227) (lf 15839158380) (lf 434227) (lf 434227)) (node (lf 8389369941) (lf 7674539170375017906196) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 2214813717) (lf 9298167914032467279916) (lf 2214813717) (lf 2214813717)) (node (lf 1548349) (lf 7674638242969750470664) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 90170288537626) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3383707)) (node (node (lf 1351717) (lf 1112466082901360648) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 9445426597056309575692) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110620845065368920025317422) (lf 9445732852826087604256) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277149))) (node (node (node (lf 11074117765) (lf 1080969473014235200) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 936847139521822752) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269653364884) (lf 891800691847462926) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259515448) (lf 8707854103567829532742) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108257235077) (lf 8855446048566051340318) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 76974940848136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105785658228184424395685918) (lf 7305649324896429572116) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9408965512754617893054)) (node (node (lf 4093812749) (lf 8855401021365870575662) (lf 4093812749) (lf 4093812749)) (node (lf 8389140541) (lf 114358336749576) (lf 8389140541) (lf 8389140541)) (node (lf 16443613413) (lf 8707755000186771390490) (lf 16443613413) (lf 16443613413)) (lf 3375385)) (node (node (lf 6641602578041397330052) (lf 98415686041612) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369674885) (lf 9445471633052583362572) (lf 15369674885) (lf 15369674885)) (node (lf 1974385) (lf 108862657576996) (lf 1974385) (lf 1974385)) (lf 3285391))) (node (node (node (lf 1122313) (lf 1135039056821846128) (lf 1122313) (lf 1122313)) (node (lf 104465417232550) (lf 1112497971423395888) (lf 104465417232550) (lf 104465417232550)) (node (lf 991319) (lf 11811553294) (lf 991319) (lf 991319)) (node (lf 17114816699) (lf 9445723872015111913552) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429708439) (lf 7896161319033439420456) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 7305577260705321746440) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 7674737328758622568468) (lf 1843297) (lf 1843297)) (lf 70926889525313)) (node (node (lf 122606218076311) (lf 9298239979323086733370) (lf 122606218076311) (lf 122606218076311)) (node (lf 864795044787683500) (lf 720652908340822028) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16040960235) (lf 8781713113267584204826) (lf 16040960235) (lf 16040960235)) (lf 3195179)) (node (node (lf 1384489) (lf 9395658764) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 8707754992490189996044) (lf 745551) (lf 745551)) (node (lf 132507191877809) (lf 140748495257636) (lf 132507191877809) (lf 132507191877809)) (lf 3441023))) (node (node (node (lf 1216014782356905990) (lf 7084324427007554584600) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11216124835161333661736) (lf 16577511494) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6241869851) (lf 1062963868517138446) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719085) (lf 9445795936206219739228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 720660063086346376) (lf 6862999537914772619308) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953526425) (lf 9445426594857286320136) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 122055723565076) (lf 8657838161) (lf 8657838161)) (lf 141304224751857)) (node (node (lf 53330676293657) (lf 8855446079352376918102) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 8191020978444014092300) (lf 17114341567) (lf 17114341567)) (node (lf 130307900350637) (lf 8781496943784004911136) (lf 130307900350637) (lf 130307900350637)) (lf 3506491)) (node (node (lf 3959808045) (lf 2023438) (lf 3959808045) (lf 3959808045)) (node (lf 6375989319) (lf 129751768203276) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 8781641067768174051376) (lf 2023651) (lf 2023651)) (lf 756691608145297438))))))
set_option maxRecDepth 524288 in
private def p29611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf41dc489f8042004c00c83eb01b2227a178c16d00de027c1788e11829a34be2838d2e98c301bc009801900da0262178ce0100f63184178816d100e2f2c20e880d0d8a1b5c409880f06fe0c041dc4e0786f63c82700cbcb0a2634be038806f1a5e2e3409d8d26861b0a84085830c9bcf0a841864c6182da01c4037816518c205b43ff8f1f05e201ec1b688450d8621046bac6330c911ffe0388785859a0b240b1436d80e23d32178c16d00de0bc403d86df0d920db478f8f2b10c10db6178807b0dbe05c46ba8bca85e305c40b680710d822f2c286816506da0bc440987850ffe0cfc1ce47ff80e214340b2806f05da0bbc3ff87e500d602623c2c64b0c5e01c40b6850d02ca0db436087850fb61f64353859504c2200c2cc8d75883a2032178c36d0d823c7437b8805101e0c9c31682f10c260e743c387cb8f9a1f2c31f436d86da0dc44028f1d102534be09081251785334e3c287db0fb13186286809e979705b4037809e829b01c40a68d29029631720a6c071029a05446134a67871e3c3c0378857013218cc30e8645060e1f8a321c633060a190a3f1c01300321874322830500d91d9616c83b880f7334c6ba8f471e860fac1f780711a5e318453381531c0e136478e806f179612b4085812d021a1f8c6f386911c2208742ad80750e5e1cc43d587830eca1e3c102807b07c935d60388d2f00de3d045e54a6794ce334e0388d2f00de2f2c009801f1ea6380409081271aea334c0c78f4e9ea701c4697806f025e2f2a7a8c4c507a13d3e21c80c494cf3d0c405801307860f143138a6708e211cc40787e5060e19127a6c37d07720b340b142e58f0a0b927a5c0df1e9310842264f4380e234bc0378bcb14ce004c00f8f43025a0484093812f1bce35d46698e010d221a3c0c180c31c220d7415b821d0c8a209441484750fd13d1e0378bcb07de00bc76b8cd29e8b0fac20f4f4380e234bc0378bcb07de12b47a0c12f1c013cfe3d287cf0f211df63ed877c9e7b01bc0b6809f01321074035885702fe1fe279dc1790fc93ce60ba817f101520ae42c817f0ff50dbe1b6836f10553cde1c3825e9e6b01c40378bab1712054c5af4aef825e2bba799cb85024232a2798c6330c853cbe2e985cf0b9239ba78dc6331d593c5e42e88650da2215a78ac6331d5d3c06303869691cb0e242db485180de3c023e2cf1511c9073678b86e30d9a21820e5c1cb039e073442887c5105d3c5678a8f1a99b3051466c4f1d870a3c72796c29f0565325e31a86530d6d2dfe038806f192e3cb45bf812119453cb60388151029a302a795c41d013d3ca6151835905ea189415f4f27803e004c0624cb5900e1b944064c9780e2303465a8153192d3c9679286db0dae20fa792c85f0dca210a791c16d02ea3c7c40847c58b4e0e24133475b8f8a1d6a790c3b90596097a78fc071099a059278ec071054a197c18e4f1b908a1b9c42d4f198c421a5a78bc8530d96216a0bbc177100d0b0e15182c29e2b1b34367883c8b5716ac1304f0780e20a947834f138ca61a52788c2a305ea0afa780c5870495326e0908c9a8f933c043e44f0f9e1e216436d883c9e1f1b6437388429e1b03541c5816282cf03541be816282cb059416c81669e1704ac5c44ef387163bca784cd4b17e204846cb4f0786f20c52779c07101be3bca3d8c7c50f613c16319861f05f6190a3a0cf010e813c0e29485549e031f543b94eff8cbe1aea38fc71f0eee0b123acc7cd0eb13bf609d8c969df7194c3084ef98c520b0277bcef70dbe1b144224ef790861b4c43340e381c60b8a77ac12f024232ca779c4d102d53a4e1528e929de30a9431a865f0c213bbe15182bc85830a8c1604eed842a085c5e34e938cbe3a4a775cdaf043a2ec2774c21d0ab615ca131c6530d71098613082d704c5235e24481168d3b055c0aa811b054a0c5c2fe82e28d331a742fa869891a7234c19588d69dcf18e406c842108953b96319861b11c13b8e30285469dc30a9418a4edd8c663b7276fc6230d35119e3198466877718dc0ec85310aa5041e2fa8607087d03fe08382cd01fd0ede1dd82c9076d3b76182861d0c8d3b6e4b4898d0dca264276cc96b132a1b244cb4ed7887212aa76ac2fd03f63b4e16b83b29da30c043244ecf80820f12473c633060a1922472c86510ae1b5442041fd83fa0b6435e43038606036408248e38d5e14342dc83ed09a507f631a844b0c0e1ada0fcc1f9059607f2470c3050c8d227e06a80d309aa22761f7802488a3227444f88a508a222aa46fc3070c91119e183864688ab115447388eb08a2238a22ac46711ca1154470446788b6119c46f489d9136228422a889c9137116c233889a9d9b076c29485529d97186c3204ec98062088403a8ec784f63b1639487d10ed53b0e3e7875c9d831efc3cf471d8e3a1d9275fc0f701851d463d587509d7b122c3084ebb8bae157c2c64eb98fa21d7a75bc25901011d3674e874c9d6b020474cce990ebd3ace24783f29d2b00c474a80749d63157412b82029d5f0c14756c6190c893aae17f83b89d5317142b84ea78ab615c2752c75d0f9e1c9a751c05101013a860408e9f87c2080a74ec7cf0e653a6e07a82e29d331f4439a4e978f721eac3974e9583521cac3a7c7c70e9d3a4e1c2831c837306bc0dc80249d23015c1e941d783ae154a747c0d908950b9617283210739) (ReplayFast.packedGroup 6 0x35dc3c3c2270ae51dde39487b507c215cc59a8bdf0ee700a403a476d87c21be23abc6390c6a13723aac6390c6a134a392c2d30c1a154a384c1f100d91c160a28ba48e071abc26c46ff807601b233bc6770d06184237ec25f0b791be637c807487470e8c1d782e28df70aa415380248df33a5c2b946f58f561db235dc6bb0dea13a427a8e768deb1aec72f84e11ccd1aee27584ff09ee395a328c01f002a01da324c04508720f0a323c03b078919163d587b889b7011c1e344d789b60f9c26b463d87d20fb426a45ab81b6112a22dc635070a3bfa18ac6350d750af61528351057e0af418a80430362114e054802482f301c41528178873b3c9442088630dbe21721ccc4350c210dbe0ca8e9486db18cc323436b8e661f3c390416b859a0b240b542f18a1612b20e5c78f07c905fe39887830f2d05e61c18314829b1f1c392407b84be076c2d9406b82da01bc04f814d1c2201ec035816d029a1c141db834f06b6381c1b68167900620040ff8804829b01ec035816d00e2059c0b2814d101605e43818f4e82cf01bc04f83eb02ce107a0b7c3ef07d613647a084d282cf01bc04c83ef002600641f5870306da05bc26c407b82ce01bc0b6809f1a5e01ea0b7cf0f05fe0bf4036416782ce05b4038816506dd01ee0b3885900de05b404f806b0a0601ec7a2870908e2218a035c16702da0fbc03883eb00d605fc0b287ff02de134c31c81cb1086216443386d500f61c44323861d08ca2122159c73505431f443da41cb80d605b40bf87ff02de072c03883ef02ca0fac26980df02c60e0c1b584b305420acc0be847110810b9623887f8856720f441c885710b61944316847708d61aa43fa88470fb2040406087db05ca20d2150c06b02da05fc3ff816f039601ec37f817883971b0478d87c482df05b40bf87ff00e20594035816700de05bc04f80cf0a1a01ec0e58f1b05422184367885c85431b4c22941cb9dee217a0b7c16d02fe1ffc038816500d6059c421884503961fc406a816305b601bc04f850d00f605bc08041cb82da05fc0388165098e0bc20bfc06b02fe072c15982a082df01bc04c80cf107e1b2c420816f07390ace03d816702da0fbc1f582b302ea053426e86390732219c3fe80cf02de2184229c6e510c90e6631c816d0d9e1b4c06787f710be05bc42e42b382da204c36980cf1019072e0bf807b00d60fbc1f584d9029a202c40386d5102505fe03583ef07d6380426c814d17963d142ed82611e86200a035c167039601ac0bf81770de216ac421417f80d6072c0b3816d1e3e3bcc1cc86ed056605fc41e847510810ace3fa845b0fe505fe0bf82b2873320ac421406b979601ac0b683eb07323c7c20f4399839605dc0b3839908a616ae79187fa88a7072c1cc816d18c201ec035863502e232d4757880e873b1f8c7934399839605dc3f88807029a1314178c4611075072e0b6806f013e05b40e58f1f02ce0bc4378850d06df053440842f182da072c78f806b0c6a059c03d82f110223c940a68863098a0c1c322884f0c3a114c42442f180f605b40e58f1f00d618d40b782f1196a203a178c17102da072c78f82a1900e05346978bca839701ac0bcc16d00de3d1404f406b82ce05b4038806b0dde1bec421885902f220ac786881080d7059c0b6806f0026006403d806b039605dc779809900da0a844158f151e7a1b9c42642b388c2212a150c5031079072e0b680ce80d705b403580cf80de3caa035c07b0a0601ec2d58f1d0c6a059c0b6806f00320fac42c883d1072194c1b78399072a0a8404c806b00be206c0e5816f10ae18b40f287550fb61ddc16280cf0c7a0acc22f846b0202212c42382c70592188c210861104c611342a783d2856702cc0f287570faa1dcc159846b106a0304423416f860e3ab20b3c16d00de004c33382f1179605bc3248f4502ce20f437c8f1d0b560264035836f10360e7403d8a6707850e761768f1d10720c9c36086f5073a215c3c3862d0c261f2a37cc64905e2059c41e816d179605bc7a2866707de01c400c83eb10b6317436481650ffe03540b1807b09a60b6c16b85db1e721c420b3c16d05e22f2c0b78f4500e21be437e816718bb192417883ef07d6202c26c814c8df305bc17f816d07720dfc79046499e9e05bc5e582f10cce05b41f7807100320fac32481650ffe03540b182db05ae1ac41be8f3b09a519263248bcb05e20fbc1f586f909b2107c2ed8261100613b4702825d18b91be63248bcb05e20fac20f86f508e2203a324cbcb05e20fbc1f58179029a13647a6847110821bd420f416f97960bc41f586490df23bcc0bb8f4702de3d3e281807a82df192417886f91de61fd40b7880a9e9b0fac7a3c6fd083d3d0e62f825d1c151be617886f9109b212c23087f48df31be422c87f288b7116c3fc46f98c9205fc281847508ba01ec42686f910751926178816d07de01c41f5864909a605940a68809101611743f246498c923c845e582f102da0fbc1f58f4109b2053440587e5083e1c2423a880e9e8301c41be80df02c519265e582f10cce05b41f7807100320fac0bb81650ffe134c31c80df02c60b5c3248f3b8e221c4c2ed8f398c8e17e42fb844d0aa60f4a324c63900f619243e2417782ee20f479c87f482ef05dc79d87f082ef05fc0bb4f2185e205b41f783eb00f60db426c814d10161b1c4094f0f86fe)) (q (ReplayFast.packedGroup 6 0x1ea63df87a885730b8c07c82b901852f2e0238437174f15141e44ba588220fca565c48715952e260aa82e28f830f9c25547ab8f561f02597c6a30b41014e029805505c5072631086948383072400b81c09607108c24a4acb890a18423dacacb02721ed2565cba7025a34523afc7130ebe1c523a1c7d10e8529c65388131027a3452538cd8f02463502535c5370c8d29a669b811f19b9299e5338ba3171e04945e74a6794ce048409d8d3294cf35e40978d1093eb1c8c394c7d10e51238e24184aa90cf197418a48658cde15ca13fcec504fd218e1258924908b0df4422816886330a941c1831890c30c2c484485d90ba04e4091813d1729217642e814502622e2242ecba9025a345a422c2cd0761210e1c8827c82bf057c1fb840118f91fc63e587f08edf1e0c3b7482b88421842400c03d0152032a3dac12317251e1e3da87d110211bae0918135193d057e0af8e188cdb1ed43e8879282bf057c333826907ea1bac422866d1056101c2028843100221743378e550f0e394a42ece431c821e1e28686af0bb61c4c3868301011a0ec41be837b09b20fb43c34801905610144218801028a04e40968d83027e34ec67087b980e205643dc485b85b20ec2422c8450dd6057c42e866b10b6144c63b84051c95217663984051c8d216e335885b10ba10142018c7490bb31bc2038e4890b70fd442d8405109631da42dc3f51096392a42cc437086220e2427c4391091213602383c49097176c20f4849808a0f22423c43110792116375815f0cce20d62838781890612b2399c6391e951136269863901be113218bc2a5062d1bae0af86670e6638d441a866b0f0238e42418509095214242418a7107ea31ac2038e370f961abc375473382be0ff4399882a908738ec3378e4685e3120c178473387fa0fe43998c6e908310ec219883d90720fca41dc6391e9120e62b385650c2119b6335866d1c7d20d671a866f1c5d20ae639866f18d920065ef866f17b11fe621c84b08f1f1d243c0ce31080a31aa3a4c3fd07f231ba399c3fd18e60ff41fd848302be199c1fa866b13ea31d463b85090f961abc25486eb9e96134a0afc6eb02be318c70d8e130e922f34399808d1aed1cce375815f1c26318c70d8749179a1e3c70a87810422012c3a48bcd00de101470b83e10ae61ecc3e78733026e049466a8d31091e02a408b81490fef095403e478f8dd6057c7098c631c361d245e683e10f1e1f3c3d9879f842215ca3c7c4051c2e120c28384071c3a0fd439984ad0956188c3bb814904aa01f4025878181122c9a3bbc4830f963c4c26c4749880a385c2038e1d14d229ac1fa82290eda009c018802f1b6233541e183c5086a10f429e84390c223854097848d0ace34c4155c07107e5057e375815f0e920aaa3aec4f709411d261138749011a38d2155c15f055602341f086eb1c6a15cc3d987cf0eba1ccc63582ab02be0214597804b18d61014718806f07c21e3c3f9820500fa34e41848149091e0462381c5110e051c1635a84d885571bac0af82ab01261ddc3e8876b0f0209f412a87048f03057c37582ab01261c1420287f70a1e101c3cf826907ea0e3c1c983250ff2176c3c0815d02b2092c77089088f0f176c35785b88f03176c35787cb0e26136438a86570ebf186434d470598e62d943ec8aca85572f5c6358145025a04fc2028e2f1a72337c71884890a163b5a0afc20d0e0a04f409a81230722057c03782ab080a0f8412a827d0ed61f443da875f0ae61e1c1028d3f19ce123c18480a902350d2632c8316855701bc1f08c73185630546368573015200f424487b702361efc184878106920aac21c80ca8f1f0954635470582be1bac6c08c3f0f1e02243d987b516061f3c3e887330eba1dac382825504f91c1602584051b0a101c6c583931b1a1abc28684051b0a0fd412a87f300fa344c0a4848f09b1057e3a4826907ea0f8404f8705026a04f41c8880102722de45ec807116ca27545ef80a90912101c202857311ae046c5f08bdb0f6a057c28387d1095612b43b5843b0866196413e8695089a09442ed88e290370bfc1d847f387c21fca3fcc7f916711fde7238bdb0fb22cc23cfc7f7166d1c165d28705027e360c3248cae8e93089c1128bde8e631e0c39846eb87c20ff43cf86eb18e6318c2b983fd07f231bc3a48c3f02b230ac098812918da30543fec50b09063b5a3a4c7b70f7e1e043da87d10e920ff44fa83f918de0fec63a814907ea0e4409e8c6d090604e45b2806f024604d46158c1502be02a401e87fd023631dc18485050692060415580e501851ff635784830a1212ac3fe84d2902719841f9474b8f7e1d2a408c76b04f920363ae87cf0ed1200609c812317211e763e8879c8ffb10cc22646eb87fa0fec3cf83f907ea1bac63a8c6f18ee318c3e586af18da04f461f851109b2123c0988c2a8ff718e422647f99caa1f645f147f79ca61f645f047f3861608123f0c48309b11f2e24186af0a1213623cfc20d0422386a375c3e10f9615cc3db87bf0f3e1ed43e887e10d820fe41fd83fd07ea0f7c63a8c6f18c60e4c3f98c3f0fe231b427d84a108d61baa3f8c50b0fe11fce1fe87f3027a31b23f9c1350c9230523f8c48309b212ac25686b30fc7188c34a47db80e202a446b47d980521db23e5c3fd18e51ee6054848f022d1e1e1f08e470f0e385a3c7c3e11b12) (ReplayFast.packedGroup 6 0xf92801c7292003087403a4ed18422095413e876b0ed23ae474e8ed11f313ffe247815909a93ff60bf841881f703ec15b80c29ff71cbc39d8075000201fa7fcc55b040d3fde35e86b7059217d47984ff5891e046232bc6550cae0fca7f9c18302d13fc6008801d038d3fbe12b8204878f3b9476e83c69fdb1c54389861911c10abe32582ae9fd736846d286691b2d0e7e3648371073d3fa62af858e9fcf194c18a4fe580220f4a7f1c4831fc3104c1f94fdf806208bc03a47d7846601da0f2c1e50fad1dd61c586be8c7b0fa431e84d307161ae23adc75b0ee93e3e7c78d769fbb3d7c08b4fdb8d5e1c527ecc48909553f5e1f684aa9fab14247654fd3807a01da7e8c43d07313f3e2478d769f9b122408d4ecb88263b2a087ceb90e52156c10e83e500ea043c00182069f973b042504f4b8b26163432a8f4a9f9312a43cbc5630ac210dc2188610814b1cf43cb400f814a003a3a9c7530f750dbe10a836e835306540d44fc7805215c474b80749f8b00bc03a4fc39d3a1da27e0c52d0a5200941ea83d3081e16aa384c0fb0e113efe28484ac9f7b095474e8ec30eb23eee0038f989f73103c7734fb7881e0f4a7dace9d1f453ece24781689f6306f4063489b8422012c44d82550e3a1cec03e4faf8422100470d4fad8abe16e271cc0411c71204e40983169f5714a43084fa9891a122c7c3477b8ab608442b886450ef53e9e24683f29f4b156c3bc4fa380a2100403f4e398152200471c80769f43156c1f241d98a5207640d9819c9f3f12ec22083d09f3b104441e4f9b84b2020a7ccc55b0422080a7cbc2551ebb156c1014eb782363d7408b4759880e3ada316c2eb0c5907963ac81e49f2b12b425586230caa18427c9c65f070a1ae27c8c48902d23e3e1c1811a9f1b097475a8d8c9f17041c2b44f89892612447c3c5390a7e1842762c14b1a65003e1de80510296003c762453183b214c40ce4f85806e10e442780c5019618a407d8eee9f07037c2274ea98ab23aa27c0c6210a8d3dfe20187789efb0be415f4f7b88521fea7bcc0a902353dde1f9811b0cc20c5a7bac483095110b6055844508593dce2ae82029ee3011c24984911b120f227b7cf4d07e53db641c8ea29ed73a640414f698e961ce27b3c03900da07bc04f4f65880a054403f443b8d1610ec2574f638abe3a8e0388ea29ec3103c1f94f5f895e046c7aec38306913ce679c86109def150c77b4ea18a86213a38dc4e50941069e12a81951d4102d60ca820b034e02d438d4f5b848200fc03b4f598abe2e927abc22100e93d562028153010506b603880a9018606b40124f53818618ac0624f4f8a2e12b27a6c5631e9715843084f49818603147a3c62b1ddd3d1610a8d8d8aba06546c64f43841e15743b9873103953d0616c82629e7b01141e24f3b9c020dae1b580609e7302ac21640cd8046070a063c0cd002a031a795c4910c213c9e3458acb07e53bde2af82351ded27d64fa87728f8f1f1c3934f258d0a162a3e5c72f0e4e1c7474e87ca9e47001c0404f218a86191a752cea51d613c7e023854307913c4e38b87150ca61afa787c3850cbe1afa786c5290aa5360e74f8d148f63101c6c142c58f620b1277ac0471de93c0e210844a9dff157c77bc5d90b1938062038e009deb150c1e24e9b81fa3a6a779c6230d2d3b46003807c9d9b00f40654ecb8d5e134a762c73500fd3abe33485cf0aed3ab60ca82029d47104c7594e9587863a3e31385469cef015c0124e678b7e15c272ac6690b9e15ca725c2111c93095472187350101390e75c855b04aa0f9400682029c73031431481bd05f23bba70dc2551d6a226a3f8c4130fe1385e29b8ece9c27080c708c767039538060258eb69b1b09741014d8b832e00926c4c53d0a8a1842381c48f0e05361635787128573010c15c4d83809609740404d778152045a699c04b00fd03e6114877281e303c407c82e29a5f10441e84d1580960202689c0a90189344624284870a7a184265ac0750002020244dc55b04aa08123ecc65f070a0c5a3eac25918ed1f4e2ac82590b411f462858483082613623e7c54907a51f3602587271d3a02023e5c081000e080a3e3ce9d0f7b095463b47af84aa020234ec0710d391dde20987768f4b08a43ec470388261c0a382c4130e091aa61058eec8c7f049c77a41fd8c6a07f223ac4751135152e318854a8a9b18c42a6462d8c5a18fa353c62f0d510abe31786a6853f0a7c15742b1853e0ac21a4c2a506911e0e20987ca8e331f3438c47678f061d9a3a9c7830ea51cf63c1873c87cb1f441f2400f8fa2003a3a2c7af0e891e663ea87d28e371f1c38d478d8f8e1e623bcc7cf0ef11e2e3e787bc8f131f3c3d243e58f160f923bdc78d07c91de63c483e4858b1dec16247198ef20b12007c719001d1c6e38d800e995f01c40b24c7788023a8a2d5c4290b55098e31a826298df18dc78148d780e2235a46fc63311bd31863198eca98bb18cc76848e18c66238261fc6371d9904660388118822b01c408a411b80e2046a08ec07102391ade31a86b6863b0a9418e431b854a0c6a35fc6350d7d1ae631a86b8822f01c408b407780de01da320c6330c811af631a86bc81630aa405842bf85460afa2aac6370aa9075e31b81d68aa718dc2a9419d854e06723dfc6391d1d112631c8448889718e4225444f8c72113a392c6030e49))) (q (q (ReplayFast.packedGroup 6 0x8c0df50dd844619142ad90dd1d4d437e11388649d4f084475350dd8e3a1d440d4826f1d591d4e2ad81a90ea615d23d0c7a10c8a3aba839c80109123f4c8398f5e86c30aec1b050db85421daa86cc0a908d1435e2448118a167123c85950d59f2a0fca869c2570b3d43461be83b0a05340a481950cf8f161da277ec4891ef1345e09c813f196118fe31f8efd0266050468b4efd8c7e3bf465040cd802a0332866c2a3054e071a64dc1390266326a6bcc3a906d132ce1f6858e995b32cc0a28141195932ce6bc813f1965432e6bf81451b35367e27184fb1b3d43266cb8141196d431e31b83d6a18b08e48354f73832a3dca861c58b07da12a2860c219165542fe10a8d64a17b2b8408f8af49eff11f42ae8f7ea1770aa4152811a9a1f358c0978d0ea17302a402182bb01953cae2498f2aa06713c481950b787da164285ac793206942ce054811ca16318a477750af8a4612b27e0c69105e12cbe2018b2e9f5f0354080459787c2165a721c5ff1f81003e200800e835b010c0d64e1b8422386a6c1c2111c85069e10581a68ce3325c3384cb587fa32d247fc25d1b050cee19d88fe9c7338e480d47d380a23eba316c5c50fa50bae175862ca09f120c82746b18a221ac207dc03701f53fce1c38ff28a8300e42a0464b86e2192a810c40b204122ae20888aa9b5f145c6d7470382b21c0a312c3590c4942b602083c28fbb0be43ee464381b220ea2d5c6390b55186e30d8642a1570fa42c750a98aba081a853c4891749429612e81511b05428e06a8168a1431224256509f873609f284ec37b04c93cfe348908e8b3711f425d45998b3212f22cbc47d09c6165c2cd90351e7e12f284dc037015203dc048806d01860bdc0d681f6a13300dc07b8d1291cb23942d950978a52075a84ac4830a1612aa81cc0432071424e0208076a123121c7c3508f891212ba846c30f02ae0452845c1592113123c08b508789da110c1ff84baa10b096476450838a0210627ddc7911d3a1e4c75c82551f761eba840c74f0ec1129625283f2a0ff012c7b24f5f815212247af8d76a0fb1874320507b87c615c241ec431094620f283ac537109940f601d83c28e47054420284e708fa40f2390c40500fd069e3908e9d0e463ae40d34e9f84aa3a7c3d747c98a0e107a2ddc421089116d62dd83e90b6918b683a87c90c5941e605481149b17016c6c54a6781b20402338c6bd08b60dfc1b2464d8c9a19c242ec07100de1df642e8a6680f70fc41f5807b04c11dc63be877087030e0412f507780e23b8418d82c90bea0db283ac6150561189617a86251ddd1c0638083011e353dae3ff80d50209379e10b8bae984718643204c0780e201bc61c8b6f024e308a5dfcc07042e2efa353c64d1bcd0e261c486bc8c971b2432586a69e2f0e042dc4d83880e3dac6c648378d1212b20e6c1cd1e2d1c6630f9074809f01340278718900b1c9c74e872f0e3a360a0bbc16d195e05da3f7c8370fde05d4402507585f60db2839c35d095d41c62f186870b1d41be14985b8a0db0fbc28a84aaa0d71a442c75069841e09543d78083000e042c100506780120202802c4092009419630e8466a0c7076c13246b18d62057426c506185b2112a81ed03d09751eb639e87aca0bf13a420c505d81063f0c13e505b80720ad40f881bea0b309ec176827ca0af13d420c5055832a3ac27abc0311ead414e3478610a0a3120c205904f8a0e1362824ce0104b2412248ac4051229413612a904b8f5e41267e1827aa08700fc821504784aa09ea822c4fd0831410e11e80769fdf15747f7470980721c22820c01d07760f4a3e1c59f0ecf1d9c3e1503f88123a4281ec7ad0e7a01fa81dc0ad02aa045a81cc2bb037d40de1d683688a8307a40cb81be8a77150429d8610a06b138c819c3f9083140c61d683a90bdd152e17c80c10205149e0e785270a9540be1fd85c3083140b610780748fbf1f7c353502b842217442ad8419205319b42b84f9f88fa1e2474e84e71eca05440248f9ea04f08a403a50258a7214fc56584a8a0470f841178570a04314342f0841ea03f188c21f501d874a0a6a80dc0410791406616c82c90209405e1e8841b081e148a80ac28f076d404e01181c497a700ec1e4491582a634ca485c6230c420f02266c4cd120f0e2c35e40bf8ff63edc22540bb817e02ec01249019b12136a19dc33b06820cbc4a548ff91fe0c94195890091ff23fc19b89068f330a941518bd2845708ac3cc4905a026245448283211215404e8098907065a2402809c327067223fa3eec0c10fb9035e06b80d30049404621c80450195403e1fe80809d9b0a8c1548ecc9b5f1a242584bd3875a1a241b1422b845208aa55bc5d51fd126060258051156d25e606d80249157153c1eb48a587da0f9c31b86350b791f7631582c084571f746f2822b1b5d1f7611282211b6d1e664bc8bd3043e2eea03ec04b00f90abe32582af0ce21e643ee48a19156260445084711149260623b8473130122ae22c845f08c222aa4bdc3fd010525e61148223044e2eca316c6150c5925de31b86350b6511d602c83d288d3010c061445d80ba1bea22bc27d1f8631da228c45108ea11a422e845712f511a64bc8469130111d6237847508c625da425c40d109540362ac83fb0ef1402e2e88418a0130f7458b5007845217142b9500580ae0f421f2c47d07f2) (ReplayFast.packedGroup 6 0x9a416882c7076229bc03c839100f209a416982d104be24b412a89fc925b0a941518933065624b219cc339064e253203cc9a91492277403c89fc901701bc8dd46fb80de010437d4603845e296a03cc60302420f6403c91ae82cf0b4c16882c705aa170203cc60300f21c9c7d98a311fbe288452182310272288a03cc60307fa0b1c16a8e9d1d86059c512805700f201fc7b28149101628ac01d91890c92282408080e900da087414587e880f3180c0038a290292054403c880b043a3d72514ca291456015c16382d5231219240808a0901d21f92515c2a505524442514c05705a20b5453b8162944b059c74e83fd054a0aa45128071091204740a490bb00fd059e74e83fd054a0aa40b3807f1eca05245398a2d00ae29da405c2a5055228c451b8a9c82cf01248db816714ee28c20b3c049000e3b0c30183fd05a20b54152918907d601c41f883d102c628a410e8f5d04ba13f47cf825100f228cc4058a2b02ce131483751b78092289453bc071231129ce5128a3714ed180e3018a73235f3ecc8d74a7393c2180c7d98a72a35306548bdc03322f529ce03780351cee46da301c603235229ca8ddc0351ced46a604383dd024a26ca301c603235246ce11b9092a353021c8d4400f832a00cc00751a9858e0b5415182a90246047c8d48a10a2bb1e448174603882e180c04d49c19f421cd2301c11f13820b4c16882c70c060a8c21c915c93bb29244d482a5054646cc4ee812114e646ec11c869106cd46ee09189cc94e704944ec49dda36629248dd8a729387052415282a9137e270c0a8811d091e277285dc04923113ece16882d5054a0aa408a8fb3217546ee8918a2c9fc3157c7f051b9846a290a539d17313c229cc8dc4fb59f6a1c9a8dcd18900e228b2539c057027629ca8dbc3d9144929ce1ec8a72a36b0a9c1518543038d46ce4d491b1810e45ce16982d1058e0b541ee85c0948707bc8b94a1f8282049c5219123143d46be1ee89a4a35b0114012499d87ba267273bc2a7055239da52ec2a7055200dc73b4a37891e04724d4ca3700d629741ee89a894bb462402b83d914b946ae20b851c8c9b185c32651a9807a469e08280c2a34b090c03b5123891242ea062c0c505f2032a74bc22f1fbe3a5c89151a3800a40328d0c0092019467e054831302350d861188360a33b14bc2a9519b8a8e0f02789c2c91e2546662a18f3ca32f0f6c5705195885e42b28c9c3db157146462e18b52a1231214848518f8a0a171c20c456f8cd215ba8c6ceb900063d728c5cf4d2299462601d86faa30f085403a51858a5615a42fa8546a3070f64734518187b22fa28bfc3d917b93dce1ec8dbe8f8715743e18f72a2fb10bc5e950a9832a42a28bdc2ad035545e63369122a2ef085c0d451759436286417151738072451a8b8c4fd09c62eaa8b7cbd102462eb2687c13b1a1d45b60908d4ea2d703547a4515f8b020fca66dccdb0282457a8b4c215043236d2780c5f91e01329e0908133194d296e10a8a5aa2cf1a4485051618d124282829c67d20a5454e10e9152a28704ec6764e239ffa01d20f6c21d03d90bfe17f81009b6f450c8b08ad695df10cc05580c483cf2bbc09d812115ed03360f380cc9b333ecc08d41ed843236da0f3c1ed03ce0b8a6becd7d027205146cc4d7d9afa04ec71151659c56171c716516385ba0b2c080514f8432453a8b0d143027e2c02133c2cb04cd457e09f8e2299b7336c0a28cf884cf0b24133469d8d3a045a79cc43b095e19e479c515d806e43a406582a905c5456e11c85930d1a3d2a8acc3ed095d455e1fd8c8c91c7141c47151558152030a6dbc2151b6d0d4e1a980caa2a708546e05151842a359a8a7c215161d4536348859095df2bbc58348db91d223bc36988daa2970dfc2dc42059d3208128a4c383022d345e68b8e1ea28f0a8c15381bea28b144c8505143826604e456e51419e363cc430e84ae8f93102c3e4513f87560a6a89ec145025a3502470cf131fda23842fa86bea27712541f95139880a1de287bd0f70e5d3df63148f7ca26f015c1ea45c1936e26d4171456f8ab217042b751358a2a12b2899c13f1c41336666c8cf6a26318d42da512f88fa128200bc023002e032a896c2a3054a0d7a67ec13f028a33f2895c3e309410ae605482b8a2533ae410151278c6618d438a51258ab2170c2b951238ab2170c2b8512184ba1f2e3e580749e4701d439787270e3a3a747918f5ca23f144c425511d8c5e18c42ce50d9857643627bac5071ee94426884844aa237112421090e88fc3142c3f05119875a064a88bc731204d44562e28e6aa1a71cbc3d590d2a227066401244f389e60e6c0c0509f8b9e427a15ac2b505c54446244811c9d8f3b1c813510b87f6442a887c50b09061c12886c30b1fdd442e2ac859ea213108406251078c7218d426b5105844e19bc2bb4e1384ae15740ca8e128de71bcc131510388421efc061510186fe1af287fc66106350f5e2a883d6a1fb066429a479f8ab61e7a87cc39121f12c262718b089f7f120c7df50fb8d66199287cc257041a09f287bc6450aed43d63d980031f333b0c7cc50f38d5e142438a42eb86720baa878ceb91eb943be15182a7038943b627e8df8a1d715742cf50e9806e03cc05380c483e307c40f482e29087089c42150e78ab6085c75650e58b86382a871c5cb1d11434e2ae90d2a1c3)) (q (ReplayFast.packedGroup 6 0xf0c7918fc5236e330c21c8dd09e47009c6ed8f231b92174421d8b17231f191c29b91698e5e191475345bd8a5216f2791c43b162e024c6b2908323913b1611482551e4510ee0138ddb04521dcc3938e9d07ea01e462a44338bae107a013c4330876347c01387271d3a0fd462a91691aca3b140a58b170106025412a8daca2d3315421980270e4e3a741fa91d69ec3158c1f48057207a3b2c21083d0887710ec8e38d6488773d846e8918f18aa123c038816d08763f846ee443b804e1c9c74e872f0e3a0fd42ae825d0102001c101843b22d22ee27b0cf611986471c09b8d64a38f31547b08cc3004e1c9c74e83f5238e2ee401791d1012236b43de8255041e36fc3e585571c25474662a80270e4e3a7458b87b123a1475e0498097162e01e46d651d59eb23dca8c7c0270e521e4c1fa869122ce0bc428385091aca37246ef8f63231e37728e8cf631bb93eae8888b169ec3123c03880270e4e3a7462a8f61029235da7b0c3f501063e8c12e8dbf1eb23772709c48f00e23d82013c02717723eac8e44027a3a2009c70951d19f563744709800100060fd410491b7177208ec6d691d11aca315409282550f5e347c39a8eb91d62080c6ee85571d4547467d58dd1236e2ee412191d09f57384c8ea8fab04120004001806f047629346d68ddd1d621c7439d875918a9475670980271f572ee4017904e804f009c03b4e139c2610ce6e491d51ba210cc5dc806f0876022c04282f118aa36b458b86850d22377c6da8a4d0ba60e4c6ee82591c021cec37a8a2504f910ee6b291d31b6a048c09a8d1f198610e47af4433a3aa37442418a5914ae3eac6b28133027204846618db51a3e10ec3488d7700e2459c84784cb08663dba7d5cfab05e21a446da51d5a3aa46dc5dc51d5a39635948e891d38486424a8e8d1c71b6a04c468f51c7810a2c5c62a804b011636b41fa848f02b2045c7fa865106123d8c1048ddd0f5e3a647f74e13a38e2ee40468d651c2637448e5c13d2396090c6da51cf826e330a709c08d1aca102c24185071c26330c08f8d1f22ce04d46da4e1380de384c7e951cd9d3a1d628e5c13700ee00f466151c780ea471c8e4d1b71ba1471e2418507095a1a448b451b7827646da8e2c6f504f9470e008805b1e1a0f128e0c5590b8a437a8dfc5c5108546f60ac88d69f5704fc0968faaa36f46dc6b251bb89fe10628dbc12f02823eae68f87b9198536162888d84956f122c24683ed08261abc2ea8ab70b1a16cc33f8faaa36b3eec62a51af80de42b442cc8591fc5420e099904f8c92330a703cdc907ea420a403ce1720551e961218687156d0fd63d28d65209e2ee462a84071bba10146eb83fd1b920fd44038dad0bbe107c283813b1ba1201e3d28d65209e31541fe8dc9080a375c2038ddd22e6377c2008dbf07ea09a41cd809900ae0f448d78ddb0abe175c751841f1a3e130426384c502963d642dc8e07100d46be62a84011b7e101c6ee83fd1b9240fc2a7856b21e11e968278bb918aa0ff46e484051bae101c6ee91731bbe0fd4287841f0126025c2df85d7162e36b46ed87a50cce19a41788dd0a09f31541fe8dc9209e02346b2504f98aa0ff46e484071bba023c6d6904f1ba210146eb91731bbe0f848af8ddb0abe3a8c8bac1251a3d45ce286884aa2bf084412a8e5521b6427a827c06f18aa101c6ee84051bae0ff46e483f50a0e447c5268fe3083e377c6ed85a5011a023c2df904f1aca36b40a4911b87363b42888c3dd1b9143c63238e8f207943261ed8b16a1773e1c2c5506f8b960fec20c50698c923742709d15f09590d4e05483531df91d6e1058e1285d7446c22742b18db60baa0f1c2b10eb6078a605c2cb0aa51ba6096813f1815071e0e386e912ca1b4c4c846e98da21ba44b941c78dca1b8c36589688087010c15d81c69f87158429a4f9fa1e21cd2765cf870c8d1cce2418ecb0e661e0a264c4c921922eb2264c4c917e204cc67b44c9826e04ec5c044c38992130c1f94ebf8d0a2ada708c42901b602c23ebc03f0fad1c860258720996b18747984a9da2e60436048800e82170ff408787350ab6087480080030002001403f810b021a38447fc410f8e524004002810e950300dc15182a91d7d29de0018eb0946b123c15282a9146929ce1078a6294b7295c7a28aa4949b157c7f14a3d8e6a1ca48164a33953e28cc8b94a3785a60b1c8da8a37046a07ea519ca331dea295a519c00f010a27840488a6313fa0ff45198f570e5e1c9c38e8e9d0f7a29ec73b807120d228b251bc2a70546150c0e24a3582b20472519c3dd0076059a518c80d04f5288e3c987910e523a7465a49c3937e052c4e14a2189060fca506c26900d3105c04f406780d2019c0124a0185a2097a4f9cfc304f101e602587ae801f105c03c800f126709a404f4065808e08fc8da40338a860912007c07904d20b4c16382a705461bec0208933001e08f40df806503f5003e02086fb14463ecc019800f146a283408f8a2080670a8c15480630185003e4998a231f66202c8498243006627cc16982d1058e0b548ba8a811402003c51849f380f21bec405804907b227cc1fe82550f5e282e74c90e68067288c40589332126090c03c8e171416293451e89f100661ef486e873a945309a40504a258412424a511c079141309a420b80a093bb0a8475349a99f86210a499c0791492) (ReplayFast.packedGroup 6 0xd0c198894a866b026404e826f8a2a107a136ceed1dd509ae137826b102e09b440e426b84e609ac418426f904e2054137881e86470c8c19e8335129d2ece0e3879b8f463b643cd896e83db38a40f68217176545d616582dd0209445e2188f9ca01300ec80451159eca0294819510f885e1282885c03b21cb015c03650e3965637960f0802699af04ec0998cd6946f08646f247a38d3e1e8a2dec6cf0b7919360238a36865b0cb432650c98ba24452853c5d121c5420e2e890e4a0e701c48534d9f89fa367a316c4070c59415610590549f1f02a47c74a1f8266287a216c48b08593fce0ae910e9ef703547f944c781be131a06dc0db1ef528fe0078a3e952328cc5484f7780e23dda7cac3ed1f2941a632d83f28e9b1cd43948f5683531ef43a681a8a00f189c21f4f9b8fb2135a0c3c489008a10e43ed8ed7030e344a74fc4e91c4d39262028e9d0ef200247b24e078b86442a6f2c21d041e37926efc00100063a7a0d4c1e10416385c0d44ddd8c16151a6edc5851d9d375e472825e9ba316cc472886694af004452b83c2909714644254dc9873638b26dfc559200d36d630585f7087d36b6630907d109135962038f9a9a3f01141e14d15843a4482661c5831f01315622582d9062d2c5e06f811c94b3016405683d101be235a52bc3cf08ea3c0a263c4c71e0527ce164825e933700c403a49998f363b644b8c79b13311e8e4b88ed90f361e8a4b8c6cb0da61b144b849998dbe266a3cdc6e50d9e1e6a3d1c6cb0d8625b23cdc6db133116f636186cd12cd0fd616a860f0895039e12a89f30f5d009e2de8bb91c0e372401384091b7e022486440278b7a2ee40378e071b92009c6eb83f514b2295c3cd8d6500821e8c6618db51a3e345458b80e707863b3c62a81511a661ce43a5808f1b5a13cc6ef81371ba21224218851307e614ac7ca4db58f46330c3cd811f1ac91e8e3d190689a2b16f45dc8e07011237223d1c79b1aca45d42de8bb90f3635947038dc90112424c0478b1718aa36b40258a3d0f46374251ec43920e51e8e0138dd7041216f45dc83f508fa04f46da82431c92376a3cdce071b9216f40468bb88b7b467458b90831ba231547038dc9004e375c1fa8a5914ae473c661804507860f1421a843d027635943d18519147a1e6c88b8e9d1bba1c8448a8d15081a20e40a48d1f04a235dc83c849308b616f43084a3d9c0e37240138dd7210637448e78cc3008a0f0c217813b1aca1e8c28c8ddf09c210d41e2847d14b2295c2508145025e19a46da8d1f1bb6413c7c347a3a10637440138dd7239e330c02283c309c23154217813b1aca467458b919f0f4637748e58dad147a38028e5ce07012e372288bcc55233a2c5c3cd8e9d0f611e8e0138dd72106374409d8d6508fa381c6e4840d2396107c25080970bae1e8c6d691171bb5473e84191cea397381c6e4840d1096107c6ef85d70cd2376a8ced0831ba2381c8ce8dc8a33f420c6e88e071b9200a458b919d8276024c6b250839c0e3724841919d01262c5a8cec6491986381c6e490830a2a009c52c8a57024e347c0388489226a40ec25586230862112c1ed8dbf08120f447ce83cf07e6016c8ce4e0787ba2c5c70391cb1772374409d8d65012236b41ee8b17207a381c8e58bb923a210d43238537004e375c6e884e907ea296452b902b1bb60514097919f1d95472e1ee8b1707b236fc01d8e071ba201bc8048085239635928cfcd1f1b6a413e249919ea013191c02b8e4321e1381e703904e9e732b2c79c4e079c0e347c08f812707ba35945dc8085162d381e8048e07091201c40138dd707ea296452b803b18aa475c5dc8085010e01dc6b28dad041205441ec8dbf00ae40f43238431086e390c7ce90f11bba469412c8db5072241728ebcf85198600ec703848900e2009c6eb84e9082e0fd452c8a57005e10641ec87931b7e1ca402b903d0c8e04cc03a8431086e390c6b28209027e3e7430890f11b6a158c7a780910bde41aa7c2c03b015210e47c2835386a6423a703c48900e2381c6ed85c31bba0f7458b83d91b7e2e942b290f09c0f381c80451d58476424a703c4891c0e35940488dad0ba6377c7a7c6851e9d381e703848900e2475c8ea8ddca3af172c0438daca3a3330c8e7c1411ba1444629b901a9f57406c8498589095d3dce7c38ece887732cc2564027887636b48888b17012235940138fab1ba2473c6e481251a3e3dcc3238e130a5643c2888d111239f3eac6e8843b1b5a025c0478d6502762ee28e4c54f1d1d3eae7d58bb9087636b48e48dc9012e420a8e4c02707ba0f6458b8dbf0c8e103c87891c780ae14a41e94fab887636b404780871f55420e8418d64a36f00a468a91b5a0061cd27dec03b0c8e0f0c3138f238a56151a703d083177110ee62a8f231ba2120c0138ddb087637742e28fbd0f661e7c3338e070a0e12b2703c0271bb610ec6ee85c51f7a1ecc3cf866707ea3eec7918dd10906372420c84df095910ee0138ddb07ea3eec21d8bb9236e37242e88e07236946de12a80271bb608447918dd108762ee41fa8089011a2c5c6b2804b0f5e1cec37a909f223e377a791c43b17723c8c8dacd65010a2c5c04691109e4745d4247843b17723c8c6e48089162e315402580271bb60fd470d8309023602a48e74f23804e376c1fa85d1236a411221dc43b162e009c6ed82290076)))) (q (q (q (ReplayFast.packedGroup 6 0x26b40148297008e26fa14bc407046a2a442ac9120850b1e1c158803f02ce18242fd82d1058e0a9415185e50bce1ae479885c1008e233c4f0864f134226f41428283052208c44d586950cd6097449e8931064224da142c2b1007e451c142829704ba23d447e86cf11f5193e01f85c10c9e14dc15888cf0ab216fc7e348cf807e179454f45c185a60b1c16881670f0e0b544fe85c113c21dcc397871d14b51e1e01f860d0bf601044f787871d9e17942a34787807e01044f7832714aa0c9c3c389f68fbf14dc8bd47878562101c37d80491f19193e0238f23051a4332193ca9d007d0ac60b38aa4807f298c01f81670e4900fe32789ed02ce16fc16982d1058e0b5415887870bc22a944fe85c1153e09642038e010096412c39a873b1e161ca415086f504fa1dcc4f08de7007e14dc8a385771c3608f41938a6e8f0f27f415889b50562012c0b385bf154a17a41b88ef51e150ac64f6903f0562059c55289fd14f6185e01382eda0aa1c7439d87d4856327b416982d102ce09941638787154a27f45378259056224b404983b085630e440498a4883c70a9415188cf05da078c49889371292251419086150fbd078e17682a505460ac44a18935125e073c193861703c50ac615282a30db60ac471683271255233e46288cf056223423efc1cf03c51e1e3278aa90072451c2c285370b7e08f44fe8a9f23fa2782327c16713da1c9416382d303f640fc0ef85bf14c62a944fe878714f50dc612c84072095013e1fd85590f661e2c88e87bb0ede3a7412c862d0eb2020c13e905906e2468425b804f0c9e1f7a554c03921dd281e02891cc93db059c5468a330ad617aa3c3c05108020964825416782ce175c4e14167953e059c3c3804113da27be11989bf8532451a3c3c9bf02ce16fc16982c703f61e1c53189b5151a27f402583fd13de3c2c82649ef9bce14dc159cea705661eba3c3c5db1552298c16382d3137e07ec0b385bf054e0a8c4fe89ed007e379c0df8537047a09543c38a6e93db18342fd85471d9d26fe0b389bf13d9270e2b589c293db02140078a8c937f02240b3c9fd02ce26fc4f08a8d04aa28cc1fe855b1d8a000c0008203138b3a6480749c394662a324dfca6302ce2a7454641678bbe059c531427f94d615c20b3c1670bb6175c2df8a9f0126270c0ef89bf04fe095413d876b0ed21ca475c8e9d22d109fe50389f102760e6c4fc827f005e19244f749c38b7e175c2ed816701262a7c15382a3240200e40e285370786480c4dfc9ed137e27144e1911aa4073a9c8fe87bb13e21cc409d8fc513f210e44f752018bae059c8ffc5fb0c1a457e2a3864682cf176c2eb85bf22be059c54f51fd9d4e1ecc3dd8e9d1d861cc48b4cddf204d2a6e8b480f8945b095475390db04f5059e4fe816713c203e439787270c8a156c74e85730cce2aa472a8a93224628b448a88351535457e2ef8a62a2a31dac7b7ceb91d593c8e02390ee9e1737940b34de7807e43ba6d5c25513ed1e1e33583930f0e15da336c66d2015282e27f8e0c8e3f095450587bc86eb0dd4068871e9adf14fc7b744e79ade139c6b64d0f8af23c8a0f5c2d703d60ee25c5c48f1ef12dc65b88ba1024a2e2c10b8b9a972b45648354b71842a343a31fc63f16e22e545be811f17511806300843e832f00e40cb4b8d8ab6457a5b8cb711e162dca5b8c137024a2dc248cc12b171909b6108826c922f084410b8daa893f08748a8449d893a251a24dc49f0936247a24fc49f093a245a24dc49b12312e866f38ba0855f1b0c15751fb806a01da784c20f04d9065e0f4819686e73c241b98b99027634621b9c3731e11450e8a18cb086e704940978bac84ff40b4107827e861b0dcc1864bc79c5208345e344e789ce138c6b551f995ee2aec0968b28948b378c0a28131171902e617c80b914890f5e02d841107ad065e0cb81c2a3ef101c8fac5591a290d1e8fa8347066624228fac925065e257a3dac7b51c3d47ce89b83d108220eea8b7d1f322de2e628f9d1f31a6a04e468c51f3825a04846bd4d998c6618d43864a6d94da35ec69a81251c4129b65368d190262365a536c13d0246352a08ac11502c5291615f85f9016104566cc81149477170c73d49c79476271c4ed813d139d28ee51d8a6d0272291251dc13b028a28ea0eac379062d074e0ea81d28f4f159c1f9459982a211f41fe84fd0e6a1e4c3d380830b3241120eec3cf07a214a40ee86111e1a124c2b38ba49f57120c037884f08723eac25584af0a12195c0e451f180961c8a8f7c64118c218642c54fbb87fa3eec80551ed8abe122411d85d90ca23adc2c751eb82a235920e9c1d3004947a62968024a3cf196c35b5141860245028f2c02d00c1478e0138dfb03c22d226aacd5502a230d28f0c43d20353b8e2fa8ee2a3bf14b40ce513b8c16181424a470b8e16147a299c19d0c161814299913aa3bb05440a58d52889f10241f943cd8b5600941e680e1089d476e716830b1ab906a601681a89edf3ea47b751d984ba2502409c48f1aee3de40b09043102515fe7d4857f07e5475e2bd83f2a3a3056c0ae81f0a39f16e42d981db0aa9472e7c78f76a2bb01147c383c4a01b40348ae51878062461a8cfc2ad1c59467629b9179a2f240ba776c2171b193bae205841e9db31094211811a929f090c7e9494b9dce16ac40bc1b922150d0e36989928663) (ReplayFast.packedGroup 6 0x9744bd40f58076122c32390070785013e07b804f0a162dca027c2a901ee03d401d809316ee103c209864707862dcc06d8537084a0214058815921ae0bc488384d70cbe199c1c286b91b123e1c04886c11392009c7f0804f13bf37dc4cdc3d91bd9013e0428093043e266c4ef8be916d630040278bfe9337024c7f7899b219243da7f7c093230639327f0ce291bc62f4463389ab1c552dde154801f01ee00ec32383c316e610dc212848307e61d542958d1496e700ec32383c30c4e109421f494585aa0b1c081492980e212247ac492782b23fd2491c55f081a25122a0c2cb057e1502490c44b1c261fea48ecb7316ee04e409e813516f91b8e0ed8c6f0b651b4649186d112421b2c48e46d18da21b8c49449239246249c366891a9f8f28c41e24ec7880a11f47254cad8b8a08a41b8825900023b1a53dc2a10f3a13ec334912b1ca9246653d89191785013e2e2804f22492dce6568b7716e6050c5d44cd78cb21a6a5d1cb75026e2f0a5bbcba319ae2ddc5e74ba3995a2e8a784d0ad13df36d4747477f8ab627ba3a2c2cb1e190ec617a83570761186e30d85928d4f0fe482f41478d4e051c3a2877e996b007c00980c28c6312b408341d18c6207421bac301196907460e883749d5706347554ec58f0a43420edc5b303b616e274cc5430b192dde09b813d16ed2eee2eb8546840708a412a8ec50ab6000c00082031d321eba354c26d1e121aa45dd466d89f619b47574f8d8d0e0aec11f90369daf08fc2c944e58a6e1392688c84f1dae2f2c6884043847e010a7a2c4f51c470ff47114f2387f213bc2e9841893eb26244c586db12c50cd619a812713ea2bea41bc517106d28be0c9816b06d927d64fa8a2f024e351261ac4a7207928be09381331a3202445174a9d9ffa3d5a517ca9d145e29ec09981271a3200bc61a4f0ba07a10c421b864700ae00ec1f383ef090e2e8473b8e430c21379e1fc84ef155130d67858c350ba208a48138de70e5e0f84322827e9e170ff46ac8de78ba208a48138aa90e5e191432385370aee199c17884e91aa530c6630907d07912aa6813817f201528be093813f1a6a049c0998d1914f600bc54e8fc10ad628cc554820900ea1ca43c986470a7214fc6a983f9145e2b2c2748f4f0832174c6ae4aa9841e01d43948793145e3f04348856b14662e5425684af09be1e5c83585bf08320ff41fc8c30953b049c69547799d3a15643bc80090eb127d609981271a32024c093833515f5193e12a8ec8866b29ec1ee8133024e346409f8a9d1a8a0cd4075802f15521454204809713ea10cc013864f1ab527d60398f09004e012c4fa806103c234aa19acd3500be02cc0398aa90812025c19a803f1742011c28a8409078621346f384310a7a0fbc82991349bcf2f2c023884d083e0f0c29e803f0862345431c82e1059e18cc08188a09a2b2b2c86a4ba18c7218dc1e74b95a12242da554c3db1a792a9634886890bd12a760938c3294f705040938d4a94ef26444c986db12d129ce2ec8fe894df153c87e48479596211a52dc2cd059205a2521c69117290d4e022843906a528c67d48fe0943f156c10b85708e3711f4334871a93df454413d47c384161f0a4f6c03d138602823f1c6570fc507ee16b82c903f527961be816893af157c2eb91ee9393120c41b49c3847601da4dfc06f201126f62ac83fd043a09743e58003000227147ae49ab84523aa43d987bb1d3a1cc43ac8001204d267624487db1f1e05a225ec4bd04a21a7c2dc493184460784498499988160fca4bcc49f174125d6083901a9293102c24583f28aa3016c2a883d2928b175c2dc47c384ae1f0a4a1d0d3205924f63118937884610fa49aca3120a9139623e8eaf0cd213943dbcfcb0f6d24c62e290488f1709642e887b30f761914027878b0ede1e54316827d0daa40ba497c0d7020121962ad821b10c924b61d5870e9257157c2ec90c4907b10dc41e48fd8c8e14a487848cf878600441e840cd841e29dc81640439e3e150c21e843500863d340cc85910cf61842056c0ad01991f361808f308f630dfc433461f8076074c37f42fb8c3e0bec16040e181c225e23c3c421017d1d7e8f38c970b1d193633791248c07084c854443b841a3fba193c42f22210ac6121869108750a9e204841e8397156420381ca852f0974148c031042a1f2a086c10d15190a361468a6303c6025c524813b1526192450f8a16851b2a3454e8a62850b1abc3af4283805234520f1c1e313c2023c54641e3801e022c086899c82cf1e8c4cc8974807f059c531803f0416009c0f18167007e082416982c703f60a0a0f1c03f03c6084454f41e382ce00fc2b58a3314e62a3404489e082cf00fc0b385e503c60a14146821713c90a3601f81670bca0a140cf8602850b00fc1048299004e0a0e15382a3008e06fa0f1c08f02cf270c0b3803f15220a0c8d881e28507059c548803f050608744e44283807e085c54841e3842e29520b3c167152200fc02389ef043a27820b3c03f0412290c326403f807e18342fd8285052e17940b38a4322bd059e158816704ba27f20b3c03f051a0a441418297050a059c39285e70bca017c8ff819f046217ec3048695058e3cc453781e312590a5e1938a8c850b0c9c1588787050a27dc4d689d7052e2954327cf451d321ec22e0c7cd0ee50a5e01f82b1064e0a144fb878713ae)) (q (ReplayFast.packedGroup 6 0x1bc7f180851a86048c6c852458e86346a05ac02d01693fbe0a88feea4833bd49205243866a04b464f524187b248de63e9241004e3ce601887ae95df00ec07b8aef0872213c2248f388f8f0f6491e47af8f8e40b2382c7af109105760ae87048f5f195c7e840b583c21ebc0d380b50e6d3af610b8ebca28706a457a40b5816a018279ecf3d07b2396279ed23707b248d48a19243248a3cf491f5199825e346a79ed1991e7a0a341ec8a8f004e2cfc7c48d7702923e8c39a8729248f08543b95245a46e490c92083d9027602446c95243a286491492183d917d2022c4f6524587b2490c0438be8a48748dc920c3d91bed450e8a192410282465e1ec9196a28748dc9209243012249041ec81412285490e1ec81411991490691b83d91bee33c45f4808b026e364a91fc12f1a89480e0229202a46f0f6472c9235248248dc77a923ea4830f645468a8f00a210043d78735028a05043948e1f19e23d5c0218026a47f009c1ec8041234a387c0d48b3f010a04f46c94f9b9f361eba91ec3db167d10ae24a85330856009291bd237239948ee1698c6f1bad48e635986ab0a3d02ae05580a90929114e0388452a46f46042eb855f081a25dc323809317e227845d69233024a2e622aac5551baf375c2db4ebb84823aea8afc65722be1a5a91ac3d918f948ce0388f8907e5438e8718de2a45f48bc59f519387b2464a49ec93d203548c680d858b0c46195c34b493d927a162a917cde51bed48b616b8c6f11c93aee2a18ebaa457157c11f8e98a22726f45aa4ff180e202a4134828d008e08c415d90b9222614f47f84ed78a863b5a8fccafb025e47e2914c12f15f5005e21c8016a44f0aec234414784521ca403a80031d720a843cf8ff90666051a912c7291d720332911c1451bc5488609d813319f1005e1188016a43f04e490f5133827604cc67d50b9a09e3f4485c4cd999b20504899521f8266337290ec13b027238920adc0f702b53d7e07b90d89daf1a4476b435388720d4c7af4017a0720aec00b521b8d82148a901cfd1078544be2ea920290a713fc429504b89c644ba809c31302313f262188f1e9f4f005480945638ac63e9a50fc7930542287a2f1c6910bc60eac4b88a4320961e5a386c6850a2e32cc6cc8fc90b1d0ebe2188f870d561c3438983af06d942d628b91669e7314fc29c8f3881c73a6c0714783891220da0adcfd50f062bbc0ad87fa87cb0f9485a5219937a316a90bc62b087d48568bd8734a42719fc2c552119a56049c6674a7b844200c42e984fb1c4519b627d900b0f2619b453d917d8a6e45f27cdc73b04aa4712088c5090221036e8de850b02b23fd406d8f9aa41f216484a4285842e0a12906c4fd2305482e314901aa4133794695520786121f4a15cd03b057144ae337912b21bd085e2098216a40b04f4714416385c20b6c0b187569faf047c5c04f6f9ede1ef2420c41309061d540378fe310823f5a901c55f1e4946768ce8646a403082403b51ff8a0245e28fecdc91c1a0e546f14f6f841609547b78734a3c30354849464da3660282116c22d0c99472e05491ca93531f5412c89a88733406c8f08398a3e70f6c5a451cd87b62afa6e4c3911b913af620989771d7a0fca579c13d024a2bca8e1c5cd09fe388a7eec5d91fb946c601d81ef0b2308d478f854308621e5c2c88679038546b6118913e9fbb08e433d8fe89ebb04bc68c477f8d5e1472129c2230efd051e75c82a10f3e043c7d08f5d1ff2126412981469eab084c6c6474384aa002a255c0af1fb9044639984aa80170c2c24081531eaa1cd43a18eb9001604428d4c20d1d631e4c3c88eb91d3a3ac40038758a343089c32385372199002e00582008637198c18d518387b2361a8bdceb920a944c631b9130846f08dc03b516b842646a27eac4831fa945a67e984391f62213a4e2c25d138a36328afc5f9092924d612b81e1041624d20e1c1c3038206643158610a2a302a48d6514b8c560bdc1604e959d2a191a788c62b1e21451e03884931f3920ae313882a857b3f4c037848901ab02a401e8f79022e3e3c0b48a5b01aa03747a982bd018544762538368814b02948f5511b891202a475b8f8f0fb600f47bb84ad0996062c888ca5b22d605a2886cf3f1ebd441e7c98a4d08b543f617b81b72161219e1258880862b219c8348314a1ef2afc877c14115cd27be32389ef2079435620483d123860f3a869ce8f078943461d68716a19b15643c58570a15f110c391c0510e453cb673c8dfb0b8a39ea42dc2cd10b50ece16782db07651dc60918ca8861b3cb43b8830ca1530d6c80a4a7194e2387a848c7851f5d41c618587d286fb11f43ad411586fa035408a505fa0be37dc8648e68a0bf429c8418e08a09718cc31a870ea093095c12e8c58a06f1fec06f84d88c7b0fb431e49c9841a44324b8c23920e11bce28489c883d70b2c0f5433d80ae47ca198c33d0661034e36989708173034c05c4433881a10ca2a8c4110aa10dfe1bf86f2a01f01bc35440b58e9e02d2803c485215d25c62df89708e6714243994fef82a634627f0c19107713b4e0c7852496ef0dec8a542638716098a5b9c55d005e44823d3c2cb1da51d9620082028dfb18dc16d82df0c6a1bf23a9c6790b1d197e2e58e8c842f12343d341bb842e1d4a0d8c1b1037600920bac0d102ea03ba26bc2cd0ec9122e3c88e9d070b) (ReplayFast.packedGroup 6 0x336625e806f1eb215ac51984110abe17644bb823b1966195c2c686210d2e2adc66c8d91892a34ee21190ac99b3157c4bb856b146648ca3c4c221032a095440244bd897a08043c48e3299471b0428d4789897a1e245f44c9b8c922dea3c4c78902f2326c495809c925324a46a24c9b8f1212f470f8929025a35123c4c1790f120272382c7050b151e2625e8be9097a1e2253fd23324263caa3c4ce59082248fc2af85d912ee09a414692331dfe0f1411c804519b112f60bc83dd04022ccc0bc83dd157e05e404e84bd12520f740bc892b15f604b459544bd804e05e425e83dd16910c161828a7e897b0f743c48821082205e46518ad1193611f427180310ad628cc2af8b23136e3d5c11087271c4616fc25e815315f648cc1e2804521ed328e1ee8789104210440bc8ad1194611f4271855f0bb225dc018856b1466085403a87270e5a12f4760815315f648cc1e0858b085e3642651c17907ba1e2464dc12f0abe2d347518afa8f130f7464d44bd87fa3a743c484bd12f5326e0bc8abe94ff08e480e482182f208043dac3dd16650cee0178cbe82f31ed419d882102f107ce0a58151194505e619d81791a761ed419d8a7f00ae05e43248c9b1a5e0b1c53381f29937326c19d4a7f867605e453f8d3b9256027a53fc7b50676015c81e84311a5e1efc0f9482180de3c2c7ac433b8f6a0cec4058d3a867729fc4108e5902762fa20f9c8211c3e1ed42088ba100ae34bc3238539207a00ec0bc910b013e07cc1458295021a29cc19d8659105529fe0bc8821147e29043da84110abe34ec3e38a7f14e12086410856b14661ed469dc06f006a34ec2088ba11f8d34ee2af806f174a021c02b903d084646046974c9b8f6a104449481790906058c81e8647086e10c429c8f850c2120867918d3b104215ac51987b51252192453f8c9a9faf08847114f85813e19e435985d914e60a047d64f239a761ed44108929173219247eb4d3b904215ac51981791a76192453f8d81996e04fc6bd4d3b82f22eb268bc03708a520862b58a33104229fe3da841100ae05e481e86470a7234bc5d0882b1fba027a4e3c2cd1e9120862b58a330f6a10440bc855f0efa271c3e3d2330c8d1ed61008e33004e08046388a7f02f2460c3e387b50402208469e814b04aa25ec39a87291eae047c5ee894f19c929fe0bc87c70f6a009c1008c7119d601c48c1856b1466080453f8bdd1bda3d5c12a87271d3a00ec7e3897b02a23912675c035234920861008dec8f8f080471982010f8e05e48c18e19024634f23e8c7d11b4e08346d847d18426082c6f147c78f8e05e48c182010fa2446c71e813d1c311f468c182011c3204d467247c78f6a0804122802717ba157c75188211d7e33aa3dac1790402021c3e887b512561f1c5eb8c6f9a7204bc71747c7a306345c71e47b58fa2021c0bc87b504021f440bc91830f8e345c3248c6e9a2f049469e4c6f9a76048c70a47d1810e05e410087d1125631bc5eb8d81027638ba637d183125608045ee813b1c79303e5eb8cdf028238ba577d0fd1c791f4604387d104023e14410cbdd221a38f23e8c201010e05e43e38d1717ad1f1e0bc91830402021c672813317b910ae1fe8c0e875f10ac24a842707ad05e6042817885ef08546d382251b6105e617b83af00ae104481e8e911e1634bc2a88ba1125210c47ac809122863f047f9824502f2097c76582c7007e298c0fb826a82f319e42af82451fd2169c33281791dc21f4483043af85ee08040488e3314fe2f742b58a3300760ebc3e38fc119d6009a3e3c03b0ad628cc1d787c717ba2bbc013821519d629342858245104a208427f8c6e99d700c410a80750e521e4c7288e451e4637b21d7d12f0baa145c342853f075e0f0a637d19f19d516d663785b485ef024485e8057207a191c69785510a7e108421f82f701ee0b1c0fb910aa30315448a1cee7221607dc166844a85ef191c81e80571a5e14e42088ba1105610842a8803b020e03dc88581f7059a0bdc2258cb51f8d42f685e82011c6542f61008e3d040229fc85e820121fa08042b58a330076443432383c30a7e14e421a8611209e04bc69e510d828a386287ec14119c942f61008bdca09740d43ca86f51e7b082c8234d918cce412a55bc55f08262adc1f94cb18f7230b20f9c1f321fa3d1c1e44aef858618ac29f8bd28dd30cd43748c128f8f1ff4577420184021f1c11d80870bb20f642af8f3d011643147e991ed1c3e0f6465883db217932c668c812919611f1e100855f0bb21f1c8628f3c8f8f3cf48c087c707b2364468b84392219364610083d907b6024459f47c78f8e3cf25f6c031005e33023e3c3d91a8a19241ec8e1f0f8e0f640968e1e8f8f04a45bd420184023d6c3e34b9382622e4a3e3d2412301080679e820124690aa615482a305aa0b1c8d3420187b237dc9208d910f8e3d8c1ec8e610402460401a83d9234a387c7b182bd1b2604d46784201891210041ec80851e9e2edc5f6844309d6065410587bd1ede095439a873907c63ae43d484bb0402052418490d69b23157c9208d91232601bc7f183d91cc249046c8919307b2450c8e98e1ea2870f648a1820d2489450e8a1820b0e85450e1ec91429b2349041ec9181010a00d48d28e1f1b223fbc7d187390f5208349228f6f04aa0f8c00590871a3136461ec9241230200d48d28e1f0abe))) (q (q (ReplayFast.packedGroup 6 0xea46bc91e71e0a02aa2d0c7670b411b9e64b898c8dab0074055839d013a1af48f386b705ae0b242c586070cba3c340fb83f3082a442c3df9136866722741998df68cab08e41d4875f01563c146bc44b99e3e3a6432a8ef2865f263445f84b912fd0cae197890306562422197c341065e2532366c95d065625520e3c1c702f21b3437386d5132d1b360bc81c712de1b344b543338b9239aa198c331066522762e985c71c151e9644e80251e0e1992155c7a505563b8247ed07d1e3d029e0539226897b43fc25e48ed87ce3742475c07323f120ae8dc91b08957121425541859bca2d5208ac185022903d624180f48dcb4874865450598c21b921ccc6c10a090c8e36f839880cb18d4191404380ca010a177c639105505d6177817491cf275c00e47499b560a321c5c56707150fde1fb874891b33c7488348d580e245420eec07103b9234e24b8b708c3f0844516426d8ad609b202ac0550c3d231e47e903e902701c440942db85be0b6c12f91308f371e6c0978335193917de2fb86050d2d216e5e68d31025e3852410cfa7017a485a3ecc12d027e32723d1cbc1244637aa199c96d066625623cdcbd916f204ac5c8420d841a378c1078bcc841b083410c8bc08eff0644256474396ee0cda188c55f0cf60c441c546fb8822015c1bd85511d3601b22dcc9890b72262a372cf0511ce0702282c5051b3e13bc6ca46dd89ce13c487646c9931a262c36489628d9f0b241b641af8822015c1bd803900da34bc0d780e103e1176674f8e1e8bab1c5c3bf870e8b7b005487045b98d862632069c0d31c59163642d82fe8b0f384401245339bbe01d225ec7d91e2e3b821d7c9f5075e263c3728966875f1b7c36e86d712c90e6636286dd12d10e2e24690fa870f29dc2de898f0d9225921bdc639218d007677a801c86f30e4c4b1433981ee439219bc1db04be16e2198c33912ae0c844af42f585ea387a194c38b070e16e20b3ce2d0652059c5fb4329828a04b46a843238c463bea18dc31b17ca050c5bd431b828a04fc67642f5a27a2e4c5f242019e56045a0cdc6af0a221c520bcc1c71db62624367896282cf04c45cf40d399fa2e1c0a18bf680b7016c482833112a60ca44ad40ab8f46059c3cd80d30dae25ca02dc38f0646241200ec05b040238cc25e801d00de3d64243855f20e602ac4a782430d224534073831d01ce0b241bc8ef906d1039e1b3836505ea3be2055c01d0abe104425e80ab00de3d6437e864900b6387c24284871ee6066c49440ab84d20a3446c401d897a474c07384bd0082007402d8e1f015601bc208855f0dfa05e47e38a27033704a450a4179897a01bc7ac801d01ce0ebc4ba8b032035039e25e804100b602ac208806f0abe1bf40738a8d1f8d039e25e806f1eb200740bc80ab1fa60c6c020805b1c3e48bc0fc84110abe15448568ecf0a66189c21185890b0a12546eb865d079a16e41e8825f00360b241bd90b106da030c38789ed11a6063c35d833711a9007602d8179015648bc0fc84bd212608240378f59091e016c70f801d05460a9416882d3051a36ac37d89f71512097c024840501ce231c19088c4803b157c20884bd21261bf40378f590922124c247805b1c3e3e1c0cd801d203617542c386bb0a3610fc476862b068a2352055c4bd04d20a3411d8eff14e618842ec806f1eb210442af80ab0732163475e40ab897a09a4146806f082208ec53986571eb202ac6c884bd04d20a3411d8eff0822157c2ec897700de3e247ac405b80b6208229ac20d0e85016e01384bd23a623ac25e806f0abe016c839817907ba293429a8b2a91d712f402d817907ba15ac5198b2311b301bc7ac8411149a157c2ec823b14e625dc75f8f270a9e37423d2c663062d007600e819a80b7016c013458d8a9e16cc26783ce80b712f48e9805a873301bc7ac84110f4a090c2af85d91fba29cc4bb8dd10d1a153c69d861080b7016c41040ab8abe01bc20983f3042e176411d89770731016e25e805b19b2010403784110ad628cc2af86fd1f8d016e0bc8cd90156016c5958b230a6b087c5688b4d0e862bea22ac7d91e2e0c5a02dc4bd00de336402d84110ad628cc2af86fd00823f1a1cccab70b19016e0bc8cd9097a016c2ea83990a6a02ac0378f5903f2236402c851b11d6125422585f5020e1152475c5f9084e108c22ac64108a9236625e80ab008201bc475439980b6175425e8dad0d76146c03784111eb202ac8af817919b215ac519855f0dfa0e6418d81f911b2271c8f14399a27619741cc88ef8b0a424a475c4110aa20f4c69785330799236646c88ef11da23ac36191da80b712f402d855f00de3d64382c93d075f14fc49b90ac80b710442af897702f2336425e81f900de3d64055913b0ad628cc382853f082225dc020913b00de0ebc02d90ad1fa2197432b86630b72097c164837b06da1c3c28d86bb176638340f091db11b10ebe20883af0cba16cc29883cd1a5d271e904813121c50ebe20883ae8b1b163478c8cb281573c8c25e8ddb212500760378f590822157c71c8fd3087a1bf42c28f2b0156153c00e8fc2915748cc76745359bca14d2055c0410922124c2478399015622ac3df89c712413c8e25e856b146633640cd4a7f85ba112c1eb45359bf6378c0a18cce833710442af897700de3d64919923114fe10442a785350336375a584c4fd1611) (ReplayFast.packedGroup 6 0x18ec3878522877f296c7d74395841247ea1c4c05102a23d9439a873905421ea483d908686f30d6c60b437796ce1c7c5db43758f5a166a1adc40504050d6677286468683305c0a08c7886631e3c101432f914611dc4c143238fba452c0364321844608a45db42f39c06398417982c4860320e453742f3860202147308e8105e62fe2180c3011d010c361c8855b04aa3e6c421800722521daa183cd8900ae189c6979147060b015c7738e11102d0c067308d9d191614047dd42f399160ba61fe8202858b0f745a642b187b2391214dc5ab22110a5608382ee839f09ec8678e06809b08a42e2855904b2101c4d58cad0eb218b43ea8d6520b2167c0e78527009a0ddc162428784c2250211ac6891796011c1d688371b5e145c243848515961c5c6c481990e323b740e241ff8f663b0c82a41cb8e7a072a0fbc69b1dbe2e9a0f5c2290ab61e7c12a90f50df107468218be718f61d947188057028234bc67785ab034b03dc91340ef84d20a3411a8bcb0a863f247a540d1a04a430a058cdc317c22a746f840a383fe1b0405180b101a2162484940d180820f24253851a8163028c0ff80b1186a1b0428d80a2816302c404e40a3803a1b040d280b109de0a6c35180a301a2474c0e840d1803a021477a81f911d2061470540a3803a13bc0d2829b0d461b040ff8c970162034405180ef03a324641db83791ae503be36086910d1a19040e3835906b6255448d8ef501de068447482fd03d607da077cd691baa04ec5de40d1803a13bc0d2829b0d461b040ff8c9701a21a2c77a8641038e32440c4818d0c4a0cbc45f88a912aa16ac0a980b711ae404465440d1803a13bc05881a503fe1b0464b83d905361a84351828702da1a9431785f7052a017c77a8aa3184626240e38189031a1e9c84e8625117e22a42a9894112aa02dc06882f3130e074439f80ee852b1b046118989038e06240c687a71daa22fc454855311d203441798987039e153455182c4850f1b043468641063e26240e38359069e06240c6895512ba22fc45480b705d2185418641ff803a13bc0d281ff0d460a6c05886c1050e0a5429186c1003a0ac4254851a85633d6c36083430d7a3c3c8f3910105ae0b242c5846f03ee021419890e311ba23c436d88f2852b1b0429186c1003a0a520ffc1a509de1b0400e81ff0a46007427781a5050e07fc36082b100823d6c6518c3103220d0c78786b70c9217d416183311c550ac600e84ef016206940ff86c1052b0efc1a191e72202162c2a186d4850f069427786c1003a0a1c14a85230d82262c14d83050d860dd44c442959dae069427786c1003a07fc1df83430d7a3c3c8f391010592162c1b186491df10a1e0d284ef0d82007428d81ff8d82262c14d83050d8631744c441a58162007419940b1816213bc360801d034a07fc3518523053507fe0d280b103fe1b0400e8287192e148c27782b10602071c1478295123623a4183862512aa068401343078a863c7c7508f1103810c0634586c10c810ac6277856b14661b0415881c7051e0a5448d84b911d218944aa81a1068236e2158c5f71e0218cc78286191e361c043088955060e258c32c88a912ba0c840bd8d7e850f007405881a509de1b0429186c105360c1434f85b906020c8c1c441a5816207fc27786c1003a171c8b28da3072a486c1438c97034a0ac436891d5043230020d2c6c111fa3c1478a8701004e236c4a881a5034225842c489108563071c36090a8850f13bc360828722020ac2143c5c709de1b04143813d1cf60dd426689930dae2642266c6c50d96263a1bac3750f9a14fc86142678a7e162a058c2670d4607fc27780b088df150c85843bf8d820e9683e8c6107810a6e360898d2202325c15840b18b8e1b0400e829b0162325c0c788b319461a2c253864112fa11bc4cb40b1803a171c14d86c1074a12a41a186bd1e1e479c88086b70ebe133416c82d70592162c1ce86070bea1974104823521ae477c7778331095e10e41df80b1004a012401389c518cd12a683e915923dd0e9600e8ca305350d0e0c880aa85371b0414d86e706450c16360830486471b0414783058d920ac67fb83ae850f0c8c1a1896684cf007404883dd16a907fe27786c1003a08e4158826703fe1a8c291829a83ff099c15886c1003a08e43af84ef03fe148c25441ff84ce0ac4360801d04721d7c29084ef0472246c3608305074a0a1c4a083890b720d3c0ff895c87131f3478d853f0b250c1627786c112c61b240bc868d11fa3c547828f3111d2255418381a1115205ec6b44267803a1d9c36082390ebe13bc32a851b07521b04133817885631b0400e85c7060a20446d18aa707120ac46ad8121180120468d98305003a171c6d18c010dbf04ec73d43058b8e00740b68767003a368c360801d04721d7c18286df0da6146c1d484ef0d8205e41338992860b1b04277851b07521b0400e82390ebe05e4191896704cf3c6c13383048c37095c107922510210e26134828d04720e22254c2390d2232cc36084a90b720dd436443898d223cfc8358593200e189c7a6429b8d8224144c6838f192e0e241d7861b053524de8f386b70cba0fca494c25512750de61bc8d7e8563148c1584919876e47f44b14909805e40b22d0c55d0b4241521becc4f06fa3192482c98d2202258a481c0311fad227648c8b748ecf1b0434890c50472)) (q (ReplayFast.packedGroup 6 0x39621eac03b207a191c02b853f087e108418683eb07a10e560d98e6d1cb20e5491f40bfa07a191c8858f2100ae10d429c81d707aa02fc312c2dd22850e565408a8f213210f421a8f4d028a387c343904f21750bce1fe915685370964203855d041e48943e58735053508d60378394836706cc0058e08836708d4312800b05e637dc14680a10366266a179c00b1bf6189405087990c4a1474179847d00161b741f28e0d046a266c81e86470c4e010403780571c861474146830d0d42382a3ccc625046a002c1798d6b1be6316409e8e1f0f3237a432690430ebd1e661de815107fe11f44e08fa28c4b08d40058df707ba18923c6cc5f1c163634013473d8f7e0f5c0784625810a2c8a11ac235013d0f962e1873c846b08d43c6800b0e8905fe817817f1fbd0bae2ad83e5200108d63c68235001638345e2861d05d505ae38c836d22aa05aa30ecdaf0c4a18741d686890a2e42848328a2e85d70a341758dfb0282333a3c7c3f9206a05043c9810f19310bae07b82eb22161a3602b803b0ebe0aec0f4868d1a5e0f54786864685d70f646f58a5f01c604bc69140e381ee01c405482eb211a03ec02a80531712038a3c6c00b1bed1dee0a08cc901ee1d7c86c812f1a491d9e1f38836846b002c70682f3013e08d404e474587ba2c8a11acdf70e8a378c14683d9046a2f042748f0b207a191c21884370a6e086c1ec8bc11396145c8bc8bc91f3a092c4124235843a378c11a899a8e7f18dc1ea4235a07a10dc21886470ebe08d429e908305b618448a3873e8ebf191c01d90091d2a0fac8e34745978a378c0a28dfa8e7f04b4695473d90aa4032026c6f50f563a74026472384523f1238bc03905b613c60f886fa814b13c405247139fde01fa373c2491d260d9235bcf8f2146436222ecd771f1e43a40b442b385aa0b4c22e400785661ecc0038f9886ef0ddc5eb40a5814a41ba14dc0010eb1072e1e784750535051e0e587d48017002c0a386b70d930f6472646b7828e2a4436486b70dce06ce32489bf00de010481e830d010a191c02b9093036606d41838025221616ac4978745226d1b9e0378041207a0c34323862700ae26fc21f9093036606d405d910a8db7424c7d8901a8d931b2435b81471522002c179809f17fe40f421886470c4e3c2c36d90a715423a2c7ce8517106e13a41258a3710491b6e7458f0b106e38a411282350c5d1b5e84b8e908d9711dc47d46c9813e1adc005814705e62ffc73c80570d92429c2a881411a0a426c0978d588d93138c1fc86c58282051471486c52012403c25c46c588321e4c36192250a671e4474e87931d721ca42998c948d8710643c88e9d0f263ae439480571a5e16ac0d28c1f0a67083c29946b78016051c355c3dd16a51a967dd8c508c0317cc3004307a07a191c16d830687cb00141f2469b9f7631c20a3c14700160bcc27483f9100d0c9e88283272255051e04f82f3028e002a345d00f201118ee45484771311051e0a384e90b373eec5b5414782da17441fc84e920162aa43c98005005e051a11ac51700760f0c21886470a7a2f2c3248057046a092c2a088271cee1a8478691370b561efc40b4593840627e2266c64915cd12d62748a9c85733e3c15c43959e564782186c057084a108419e80248017002c73442bf828a05040978e2919e63d7c6a3423d841e411a005c2f3047a18ec26682bf219239b459f8593072a410c70f8a2500de2cfc5478a8d0d162f2c28b8c7d080a012c12a8e1b00160c246a28fcd09123f642128f9c857f133431d823d05e6166c186854d1796410c70f8a2500de011c352869b168a26bc4d68acd0a2e09540058af509123f64850903b086219d42258f9d1b12098415f8941127e0e3c25a8ed08d4b424c023884f087245a476681bd0196063c688801b0f820dea34dd0431c3e289463e84050096386c1928f9a857f145c89391230912428475b8f9d00461a6c0e287191e260afa186c4cd0b36410c31d82f3061a2cec35287b3159a11f42ad8ec7001244e2352ce1f10ca2cea186c30d05e51a8616d8611082220e435586570e861c4a11ac799075a145c89382348d3707ec470468d8b56440c06544cd8c7608f41798e6d167e027463e840500961a348498247075a18943448e1b0e321332346cb3f00963b1c72c425384aa094a345cb3f061b3964186804b18f918ee11e82f30c7619560428be88c770d6c63e462f89724022312c5170d12434230cc5f91bb9166e179859398fa0d6c5f4415782ae0c3c08c44b98492209a23cc4b917c90de61bc8b7a847b08f4050439587b638ca186cec718f908f604f806f05e608f48648e6d061a015c323903d1a5e252c4df43899dce205a186ce3308860ffc6c984ed18fa054439190ad1f46396421787370e7210e43c6874b0f5233c484384bf026a11ec34f8e1f0d1211e211ec09f05e60e243238537137e0c3428e823d1882363c202847d09c221543bd430d8c8e015c020806f0c9201dc0d981b5004a442c2d5892f226e34bc3a2423d8a3a13b42cd8209047a164c70f8c79080a0c321c4c09f05e60e5476785370711185622f88ae861b0c3463c459b8422246a2c9c23d027a387a2a6d23d1c650e266c98e33071231f2293c14119e113be23e84e10cde12820e9c1d303e9133618483628973080c63c44a98e76020a23cc4ed01d2060423c84ad071e) (ReplayFast.packedGroup 6 0x379c6e188591b790ce60198321074e0ce41748c52867300cc19085cf04520e9c01d86c10cd20ddc336839501ee0ce41fe812f18490e9e5358f570e5e19142e7902309fe2a721bbc229028210ac336432197d200cc2e783a706410cbe19784610c290c86190837719362f921bbc3770c9233045f686470a6e409c86e872e86ef3964190c32102822fa2190c32100660ddc07b83c686ef0c840198377078f33045bd84f708f10dde01985cf064212e480480330b9e0c8424b83c70d8219a401d833906ee125c27b86af08f319a42e780311eae1be4397872d07c6191476084a122fa3aba1e3c6c11c3e19ac1cac24f0d3224921bcc19112d90ce63dc80a9209e1aec28d8f530d26262a106c37919dd034634c904f0d2500ce0428032809f13d471e4033809e00740198e0d1806324c14d8e8c80670344019804f003a0ce4106899a86730ce4323420d81a2013c00e820d0065010e63a8e4107fa13d4021420d80763bd41e28339041a45fa19cc40f1d220e5484b833907a908361ec81679c9e009c7ab872f0e3a41520aec2590b963d5c764872703be3a7403680490eb1013e0278e09009e059c0688033178a383462f820d081e298c02b837b02ba26f4705420d87b2331c62b820d137a37c2106c7030669013e0b380d1006608345488bff0d923a2c20780571d22152407a837b02ba1ac483190a72082013c60f8c95005e0fec4a1404fa14e144401d804f1d110836068816700660f1c1068c03081e03d474885110d6211e483185930c3a2da43798647207a189c2948f0d1d1e092c2a0461d881e3a44831840f00ae174401d90411802013e12c883112820094239804f1121164e5b585d108f2144427a894104b2300223cc057081e0dec4f0815c841b0f642e88b7913a22d945f1820d17c211e45ec86f323422f3223cc51107b213d41f2847f02862e4425a8bcc841b0f642e88703172211e45ec86f31fe62f34106824b1dc2218223cc3d9092e1e6a1e3c0d102ce0ba42e88c1d074f463c39143a187b231c20b3c0d1006603dc0b38e0d14c61ff41d08a6107b20e9c6f543a181a200cc0b38e0d074203dc28883ad03261ee43cc83d91a4604bc5e043a7881e3a4488584790c390e860b380330f7229120b3c0d10066059c3fe8593074239fc5fb82e919110e8674583a1078e2dba1d0c7b905d204bc61c42e3874e0e8417145938ffa03dc28883ad03260f642c987dd0f3238fa3eec3d901ee14441d681930ffa1e643e6cbd90f830ba4636459381ee14441d681930f72164c3cc83d917be04bc69f459381ee14441d681930f72164c3ccc057081e442c1e884d11fd9164e1ec81cf16ca0f1e27a8fba839f0f64097879882cf00cc3dc81cf0ffa059a0e7c0330ffa1ee41e381cf1c5235340968bf2839f0f1c06883d900661ff407b85d10b26276c5e789d916d22f64113840f1d22442c0ae854903be2fd412c81ce8b270f1c06880330ffa03dc3e68057081e3a44885837b0b2627e43e0459381ee442c2078e9107fa187402b840f06f61ff407b859308f11f3601980d107b20f1c2e887fd18da057c10143c781a200cc1e38a9101ee1b2402b840f1d22442c1bd87c182ba18721e3c0d107b200cc28887b9078e1f045e689cd171e273c0ae847f17aa13d41f247c18ba214443dc80f70f82442c27a83590c751f061ec813117210f1e06885d100661ff428887b901ee00dc0a287c122160f1c27a863a8f830f6442d479998562e441748d3e8b0f0f44820858681a30214068470d9a8e04ac67940d19bee03445f446afa3323712350c2d71e1903460688c7d0d07007414d8e6a81a303446fb461da12e191a25ac5110969057628884790aa203dc74d80f502b903460688be8896b422c0ac804f223111e635780570a22442c69785511fda111c1d1433788fe392a11ec1df04790346736833708f203447374479866e00cc30e847918f21bcc25a8e1e88f300cc19b861d08f20a6c3414339806e0ce2341c6f31cb911e61148e1f025a04fc34185c50ab2096420384790102000481386f90e5e0cfc8e246839a921ee467a461d8c3a0504097868305363522341c7b9053633d225ac12d027e12d230ec141025e12d66588c1687e3051470f4337896a00cc30e80570d5e104c01d8e911a5e153c72c8ff30c8e0cdc1e183f10ace4624177461d82b60eb46c28689017d056e70f870324860bd401b815a896b00cc35785110c3a12d41d6819b1b0a3fb43418467221512d624b84b500651876381861d0cbf04bc6a3461d8e0618743b2812f1a711876381812f185912d638182f488f309642e282250e6a1cec15086f51b7e0cfc13e40d1853631fa05fce5b1be638bc63c840108f100ce04281b3003a00cc05f80b107aa0e5460140bf806645fc0198be8816303dc05f4033836615ac0688a33016212d470685170d0a18743868d99006512d600e86a11e420e54742865f07f212d401346a18c920f646728e510a2e1a14293d0a1066902c606881b30162149c1ea899a8a4f06cc00e80f7017e03444cd80b187b202c429383d51c89149e1ec801d01ee02fc72240b187b202c41ea8aee8163007407b80bf09d2149a021c3d915063904058814500863872293c3d91c9e41bc9128792872b3c2c7a740d1872a06cc5468e6d151e145c342861d0e1a00ce068879700663c921cac3950a4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56e019815b0bd607ac112808500ca145c34290a10ff20f6470c917f07b21f62112c15b03d608f41128c7107b207aa112c3d91c3202148bf83d9044a013c720814119d1013e1ec82591446013c837423d83d600cc0ad85eb0b7e03dc04283a122fe0f6401d804302ba083677a802683d700cc0ad85eb00ca07ac04286850a2e42843fc8cf1066a2fa20f5c65507e239620adc15b03d602148bf41f1810a0c6a0f5c65502b700740ad83d903d619243648e1907b204fc1748c1483d70f640f58c6305d238a20f5c3d91c9a0f640a287c082b700cc03281eb0c9200747348e1f00e604fc0ad820c83d7007403983f1017d07a65e88bf90a6a2e620e6c3f905e506f612b8c9082eb1a1428b803f047e3f04818883706ca3c3c2438485216e1c44319853a818f015c208837b007213c205bc66f0f6e437a026c229009a01d2053c211146e2f1a051c3d70b56362a032c5f1003a17ba026c72f009a1c9a019c03300ca029c02b80b714c60214790903d0c8e14fc29c81bd086237dc051840f1f820dec1228f610ea6184205bc0a700ae019400e856b010a3c8481e86470a7205d451981bd086202dc2078fc106f63a446b78245187e075c13540b780661b040538065037a031c81e84311e1615ac0ba8a331e42007404280b70d2219e42538c971d960ecc0e341bd814e0194323801d07aa05e607b80b12216103c36b40b78d821dfc36a40a38146380a053c0a71bda0f646fb80a7814e0e840ba40a780ca3bd4032801d00661b04199817507b2021401d80a71862393c12c817922fe0ff41ec8e4f04b202da053c0a7053645fa053c3d9014e2f820bac17518f905e600e86c106663f043488261082a251c36a8831126e07a40c885b882eb0194042868317d102de17b8a232375029e6e18a7b1c8101960328e0900ca00cc04280a7016e19245ff85d3191e0ff427f8ffd1212341205bc08500ca323c5ff803300ca02dc0538a911cf20ff40bc80850ba613fc1fe84190f2a1bd40ba81451c5206f414d8532837b1b0402b840f07a2111c1bd85510e2e0b8c16486b51aea071c0c7823d221505e60198065014e02dc27f85d31cf20214362417597fe323c27f85d31206009a05bc0a700ca1b22053ce6900cb0214190803b00661b040538bcb186202dc53181751e16191c81e853d086237dc2e68065037a12b43bf818f0686442c77881b506c901965318de3207a10c4323853d0c9200ec3608c31179605e434a84a700ca19640e3818d1e52442c0da832a82f340f421886470a7a3c2c01d86c118622f2c3bf80ab04963bc41a3417582ea02dc4cd41759bee02de05b8667014e00ec01986c1064230c45e581751e16191c81e877f0a7a10c4055839d0c6a39dc7ce86110cb60fcc20786bd03fa0b5c2a9913682eb07ac01980b70cd6199c2e780a700761b041908c3103e20f6463184ff1f7502de0f580330b9e029c1908175016e015c323903d0a7a10c40bc84a7037a214c8c441bd8cfa414c1778637226d05e681e84310c8e1924785803b0d8230c442f82f10efe39dc18380ab08b619c40de836282eb00cc2e780a700761b041908c31179605d478586490c8e40f429e843106ee1a5425385fd0c12196432981c7039a1e9c0c48f9d0cae435c2a9840f060a44da0bac1eb0066173c05386c106422f2c0af81750d2a17f4304865922fe13fc2e7817507b2402c3c987290542173c11487230aee14dc5e9884f094e33541c9817882eb0f6470c839309fe05d20f5c0330b9e029c01d86c1064230c40f586670cd6387c0f8c2f103d207c40c8834308b60d941b181bd0c8d07c636084ad075e1ec42dc41e98cce1b0426f86d90dc21b1c256896b0f62265a0bcc9631a223ca4366417586f2262a053c0a7006605d43348dfa82eb05e41ec80a700661b0450585cd064205d45e28dfb028204bc6678f5f1a5505d601986c10d32262c0c787a300ae442c1ac817482f337dc053c0330672029c33486670d82173c1ec87cd00ae13fc0bc80c791be031a0bcc1750c7606341d741758d82146c1a1840f1ea1031e1ac910a816f13fc1ec869a814f0e5418f80330d820c8419c85cf033e017c0ba80b7184613fc05380f7031e063414f817917a6194c2a28692814f015c88581df03d20e5c15d80a70d1a031c540840f0c460dec34981f105c6474432c8653071a0d7c128820904f61dac37a82a10f2a15cc1f0900a872f40f414fc623020e1a4a05bc5cf09fe02da0bac33907b200cc27f869a816f1b044c5851b031606440c788c112da22c41cb83a71e0a255c05b829f0e8205d21d3c995068613142318984872b00cc2e786c10d320dde1088862867300cc0f586691cb107ae01985cf17d207ac63e4321810a00cc190833906ee2d841fe86470a6e13fc5d885cd143e10621bbc37700660ce41908649072a313465e802f04da470a1cac6470a6e17347ef872f0e5219143c9902323750dde1908bc506720c8401986c11416009c2e6822f0062388c62d8669006208bc7ef876d1ff90ce66fb832180660c8434585cf0c5d0c8619c8bb906ee0ce419080330b9e088c25c84ff07b227544e982230076191c1e1853722f22f8442c83f720550dde0138339064200cc1118bf10cda0ff45b54339864200cc2e7822909720e9c19c900909fe0f645298a51045200ec3248647078632fc29b802f22f2) (ReplayFast.packedGroup 6 0x5044de8ae8831703140c590ee82ff2b4c0bf8ac6839f157414b418ba4522b441fd89b7169a3fc40b580270e4e461a0b5ce9d04ba419c7bf415582aa2b42062c0c521ed05568609120818b105c04d8497018a23ac55a8131155d03160628155028a26f4564415581521ee403885c3008a267c55a8abd0d4e1e4c3ce82a109de08b42178ab31ee2362c15c40c5818a125c4758abe818b031435540cb8b2e25ea062c0a90f720114062843d086a0f1429c80cb02aa112c0c5818302d622820d2cba102b5032e0548d7704020f9c5d040c5808a2124062846f0195038e33080e282b714fc0ad4179862e19841554175886a10b20b3cbd102622e620aecf091d9d056e7a6923282af0f6c5ee4147802a0f12056c159091e422c3ab9013015e3624118848f02ae02b4845410b9892007462540fd891e472a07bc47d1c91038e33183f2818f1adc6bb40bf8b8a470412c87bb0ede210a058c5c51351013e54e8dc1153a0cec554404389060bc428584130eaa414a019c3bd08fa051a002c0b1010a00cc03280bf000a010c0f5917e8087013c00280bf010a45fc1ea8033010a02fc002804f008601948bf803f0bd6031c3af4043809e001405f80b1010a00cc01f804307aa1d7c2f581d7113a2fc45fc84e30b362ffa027c0b101ee00cc03283ad007e013c28881930086015c207910b07a20dec1ac91d109a21c44343875e809f02c407b804322161a3400e80fc808702fc042917f000b02c40198065000a17ac3438043009e42d428b87f92421013e019804f008600142f580bf07aa0f646f58141198d013e01980050bd603f40e880438066019405880050bd602fc1ec804302ea07ac0b34043806600142f58179017e00cc00285eb00863bd41ec85bf18e20ff40718e4f09ea013c1108dba81c70f640718a9d1b75010e05f83d9006600142f580650162021401d85bf01ee3e34638804302ba009a002c0bf00660194058803f0b7e00740ad810b000a073c02b8d2f03e216ac0eb81a5047a37ec3c78141199908f66fe814119a1073e01980b100ca056c085800503a1042e01f87671b5e20dc1f6848708621bf40cb4005817e056c00e803300ca02c401f85bf039e015c69781f10b5606940eb80051d020fe427483350d850016002810b05d23202085c3f909d21a9c5548793005e1ca4650810b1831001600282e90282306a002c3f908fa138c81a8aa90f2600147d041d780ae34bc2d5803b053e08f20e7c0bf003a1b2417483a082b702c4042803300ca00740ad875f039e07464cd80be82b70eb40ad41cf817e0f6400e803300ca02142df81d10e06073c71e41d187b20fdc72682b109d20f6454e86a481c70f6454e8141197d02fe0428be9017e00cc03280b101c637a40f581d701c602c40198065017e37a40f58df3003a07420f5cf0b106d074605f8de90ef602c2071c03300ca02c407185eb0d0e074485a85170ff20cd467841d18066038c2f580bf02f238ca071c0bf00660194058801d03a220dc3798f0b01c507460f580bf0066019401f81d10e0631bc0f8c1f1018d0746058801d03d608fc73181d11cad08fe05f801d006602c40f580e300ae34bc01f823f0b5606941a084050406197c72d423f810a00ec7af8c0f00ae34bc14f85ab047b423437d415b8d12145c85087f902b507ae0f58e610826007405f803b1c660896748854f1d2907ae00e80bf09661d7c071cc6b066238d205fc6551bee31f401980bf0d0617aa05fc0e3016200cc03283ad010a00fc00e80bf0d121d9c6d788370a2e10e421883ed090e1bf40ad81979b1221320adc6e704921c4417d836881c700cc03280b1007e1e0c91b80e30bd602fc6fb40e39ebe1e0c1d686871e3e150c11f8601032e42dc1b4815720760ad205fc03300ca038c05f8e6102b61c0c19a8cec82b731f4381801d0eca1c3205fc0e302b601cc1e5801d017e0ffc1a08203057d056e1a08bed0f5d038e058803300ca038c0ad84b51cc1038e071815ba47e3962071c0b1006600fc25983cb151e038a058c15b03d6056c01980b103af17ac0bcc3d501fb05e432340b1806601940ad8085016200fc00e82250ebe031c07e81d7113903f602b8d2f0b5610441bd8551053e442c07e8ee71ee21a72112c551010a015c84d81d7148a2f0a0ebcde3148a04b4693415b8162266c6fb80b182b6015c0f580b102b607ac0eb8085047a08946328b630282304a112c22516d508f602b855121360214633822516d204c45ae4225828a320a0ebc15b00ae075c058c0b10bd600ca0f4c057226e1e1c81e41d783ae056c0428033007e007420880651d22169c2d481e91c520ba45e841e9810a08943af80a7018e092c11e8bf104d607a414fc0571a5e16ac03881b90c8d09ae02b8d2f0076442c37d818f031a060c77387bf071a126c2fc8cd6847b0ba466d4225810a015c2a8909b0ebe07c40f4814505d23a0429a8d4c83e3015c07b86ff08220dec69785510a22474422383a30325075e0ad81d703d700cc78581eb00ca3d3c2f541eba07a10c421b8f0b00ae00ec019803f08220194748837b0a2e168c2a785a71f3a184400f80210cea19943d290770e21075e0ad805703d60074058c3d50c8e03dc05885390dfe103c0eb8e9083d700cc2f58e1f03d607c2063c0571a5e104422380f50d62031a0f5c15b0aa2021402b909b05e9)) (q (ReplayFast.packedGroup 6 0xb16104856b005e407c191813d03da0eac1b442c3805e027405d919c853b00bc04e8068833709a420b809f03360734134856b082e3b3c29b81eb03660e6481541eb882e17aa0eccee70dfd02ee27a80ba833700bc04e8a0c817714045d4409d80ae103c1e884451d2201bc76790ad0c4e425c21f86ff01760764849402f805e0ff40f5402f833600bc04e820303d5066e0cd83d90f69066e0cd829d09d20b12003c255000e3a9a0cdc3dd157e066c20783dd005e105c1618483053a137c3aa8269014226d417442c387ba0b0c14ec02f013a3eec0f5c3dd15a1066e037840f013a00bc2e8819b03d6120c285909505e21d541f99093086e10c43338557041215cc14e8d15056b14ac767429d87ba00bc04e829d13421e2c4dc41eb83d6410c1ee82b5058713d45a442b587ba027401785d105ea1e4c3ce82a1056a0c9c7dd8ace856b0f74017809d1f762b220f5c3dd013a00bc2e882691d9e14dc0f584f5159e2d2c4d88917219907ae1ee809d005e174417a89dd0f25066e504802e8313140427a8c4281df01bc0c3909505e21fc4163803f0fc606241b6819a819b410c6bd409d87b21ed435583dd1466033404e8417003a00bc1348f5b04c20bac0f58ad5030a095407741eb9eb6009c0178ad1082e00747ad82eb008209a48d2820b20aa06543b08ec30e9e1da42668f3d1d9e1f7c871409d805e105c134809c819b3bd406683dd05862d2420b801d05d600bc0f58ad5163606148258b5083d7105c00e8041234a0bac01781eb05ea1e4c8bd82b48587105c00e840f16aa00bc56880270b960ff410587c305862712066cef507ba105c00e802f04d20bdc1798417003a033417bc417003a0baa179cacf15762c4c8f190851695033601784f505ea1e4c3948eb905e60bdc0668eb115550bde56a8ac11636061432742f5805e106483783fd15a90bce107820b15650bae01785cb16a90ba6037920e83cf1e243b940ef805e09a47ad81f9082e01048d2801d119a17bc050868501de079c28b88d1047e232c46283450bb1042e12b810a85c7389c1be8c68837b09540de42d782ea123405e42b181da0ac2161c0490f9d0b0613484170b7e174c00542bf84ae1d6c2d084b711fd0ad658791a9158d03be037840f09060fcc2b085630a163d3c31e875501dd0ac60758cba83d713d415841d18912472a0d8c1d116522c1c0918af6830f0bc484a850b090601bc20987550fc6061c399402f805e1d120c3c06f1fc6159420890950a160bc47ca87e3088a3f52077c4451f2902b68218de280ff124c05e402f87ba02b41ee807f005e2d240778041046e133409a8b2a82ab2cb409a8aea81ef3ae407b40ef81162c2a017c3dd00fe0a34017841701362b445a48abf02aa03bc0238bcb136e2b9c0938afb00e2122488b83c281df104420b801d136e2b9c0778517024e2bec038848921423f645d286810aca211a0aac0b3099903be5a9802716ae00c411791c2805f0f74568828d07ba01fc5a48649056a00bc55f86ab082e2b9c0778db702660cd44d38e130f2e3cfa077c1b11b6d00be5aa83fd157e133401780ef0d56061c2df81eb0aba05520c3cef5005e2d342748e23066a08248a783a90d220d940c38d7881df103c35580ef1f82453c7e2872f0e3a03da15ac3dd22262afa158c4e9168d0aae7cf8080853f10dc48584ae852f085c135c175017908fe1618437241508f608f8d4e847342b486b87811f7e3f34263801b202d08b60a58d54841b16ac58b844a81df120c285875501dd081e0ac90d681df011c2c8829901dd07c631c873e83d708e486283e903d6290a0d8c6910472178c29181b0830f061c79f8313086e10c416082cf1f0e462a0f5cba10f2d079e28b86850ff106c625683e717422e5203fc07f0e89062e2df85c7036502f64808d89087a0c047e840b9831602e405e86da831706c4849417f81da03ac655410f8b56112c24881168197105c2df85cd036501fe1ee807f0159031674e80ca815b0f64599407f87ba01fc8d9808b165604f4585407f882e026c062818b02fe02b455f8b5515a22d4c2e68b5700fe2d34381922880ff48a44db807f004e3fc487b407f843a156c23e83fd1fbe065439787270e3a3a747d2820700120c2403f814920f243ba056c28d018a062c0bf8abf03ce2b4420883fd16a607ac056810f0f26415a087c10f15f502b605687b903e2050456c41f1806208bc7a241eb96a62d3481a87930e520baa0f3c18b02fe2d640f38b5102822bac3dc922883cf26ec81a81410f262bac394812f1fbe2bf47f88b1a83172cac0a28abe82ff105c00e8b54818b03148d980c503ce03148ea817f081e022c24791cb031505fe0bf81e7811607465798b01026234620bfc08b02fe2b2409e8ac482ff022c584849702fe062e0c58143026e2c020c5cadd027a2b5a0bfc08b008201bc20b851d00ee1f5c06a8209052611ec1f28b0d169e429458c40f796563d5401340cb82a2032c07b40c5851a2afc062818b03a205fc24b81e682ff07ac27a9191028205fc57489bd15a105fe247840f1aee05240bf8ba11fe105fe1fd84190f223a741c2817e83d7123c207807107e6155c568820d07f60a5a0e8c18b018a074491441d7839e009a0e8c3a9081e01c424787b9211605643ab8015015e074411c83f31ade456c7a683c90af618ac1b441d195a2) (ReplayFast.packedGroup 6 0x27c821818b03661b041db86410a46071c0fe86bd0d4244da0c5c06f081e195c2c383f30cc208e20c4c75f005d032e0658e4d019600bc043917f137a31c20b5c08722fd059e74b810b826632fa065c02f082e0fec034803b00ae192481e8647010e14dc048810b0ebe07bc7b3810701963df40df820902ce31245d78b731971059e2ac85c30ae21eec3988bad1f8a32da085c02f00d240f432380910a6e015c0438649082e00ec3af81ef1ece041c0658f7d037e082408591ff07f6323c5b98d04821714048bc8bfe819708c40654107a0823ee419e40cb81960fac2078ee7067a416c49740cb80ae0f44820905b14cd02967aa908122d501a61ec80691c7a01a405280d48183024401740bb83ae2f72052c417005e032c05280690176030408383d9241a460c62b8c63018a41bc3ca86f521f1041e8c183fb07b2031482287931d720304083810b23523bd46d3410b9dea36c2083c3d9033e1f446c640c1a3060304675802e818b172c6f640bb80d202941d0802f010e0fec0cd917e814b01a405281072305029606284fd00d20f640528df118ea3eec72940a587b2031427e8069017637bc639906f014a04943c88e471a7e3a746b281491f9e04dc67340bb87b2031403480bb18e213f409e810b20863eec6f1410b89fa40bc3c98eb907b2042c5128d8c82171a946d340bb87b201a405d8069137a45fa06ac3d91c9d03160628087005d031603480c1827645fa05dc13b16c901a608380c11b2e030473d8069018202ec73980a5190502ee05d8dfb018303040838da3018202ec08380c50b9635c2062c02f0182070408380bb082e027c323816700d2031484985850b12098406a810b093a2502085c2590215035661d84e723b1030606a802f0c8e14fc29c8107017601a402b81f1082e027c060802f001e00ec0928137027a469469b823519b9030601786470a7e14e4083800f00ae07c401d903d0176105c04f806f061a184403480c11e4205ac2df85cb0b8e38347018c5f0ce616648558eb904121e320b5c4fd005e01a40e681070176191c01d8417013e059c79088ef04c221544a0813d234a378c12c82e282cf01a408391aa81ab041c05d8069018a03547078e87058240cc64a879102a23a7412a897a81ab01a405d816704c203520b3c417031503560348107018a13f405d802f082e027c03781eb036604943608521128203041f381372126059c06a81651aaa22fa0b3cc1f04b23342060d0ad1d9e015c74883d1212e0762034c02f020e027403480bb82ce030405d81cd02d6320c0cd8e7a82d7030408380c51cf1059e0b380c1820e03040b5813b1b4505ae060802f01760734083816b03863c840c441c382d6070608380c51b41066e0178f2103ad05ae09d80c1805e021c0838bad005e021c08380c517fe00bc3238539207a003c02b81f107aa3f4409e8373209e2f4205dc0bb020e368c08380bb02d600bc02b840f001e07c40608f610f8e04846ad40c1820e031474480bb820e0fec05d81670182066c62181cf1ac5030605d8167005e041c0628f21018208c46be419b8176059c1fd802f00ae103c08380c5001e07c40cd8f610f8e320c09081cf1a39066e1fd8dd3039e32120b3c02f010e2fc205dc107005e02ec06080c5010e059c1188f211af9059e0178f2117fd02ee1fd81070176059c0c4c027039e311a0b3c13b017700bc043810701762eb2089c2cb125d02ee083802f010e02ec02b840f07a21114062800f03e2044c2e381ed17fe300c7b081a512e2059a089c3fb005e3a442a4805703e210643ca87ab02263d843e3812505d243aa089cb6d0aba044a083c02f082e032e0488004818b041c0e6819b0ad6105c06280cb0dba10643c9879d0542027c0f581b303121b046ff8df918b635b429086a302a222fc483898c8313105c2b581eb036642b421781890e3638120c4c56b082e3b3c0f585370ade06ca062c107005e021c06281891cea2fd46438d9b147640cc88a87930002400a0c4c0c5005e021c08386470a6e06240e089bd188507062e185590382087481441c1937a32020c4c5c317de2ea45b48151091640ca062c0c51b4604ec0b5c02f010e3002062c107018a04ec0b584e3137a31120b5c21d058503160178107010e07348b8902f0f2203145d5816b16bd03168b8902f0f222fe40628b6a820f041c73d81071b4604ec017809d1802041e0e08107033648640c48209045e03040e1418983820624161d179053b14dc0f6c647005d070e4de8c528383041c2e183fb0ab200bc2078e910a92027405d8b69205e1e543d5811384ba167a083c113020e0a742b581c10412030424f41c1831240bc3c987910e520a8403a91250932468a0c4c9bd0311044e09d8107853a00bc04e856b058608240608979053a0b0c1048113018300bc02b840f07a2111c748800f013a00ec20b81ef1ece041c29490410aa606fc1658101018240f2083c057081e0f4422281f100762f4c0e181c10182041a089c2c304120fec2ac85c3005e103c7488549013a02ec81787950f56167434f87930542015c1e884450ad600ec20b853105d601c42478d17058a00945df85250ade136429b811317a604f480f832306ce07b2175c56b11a50ba612e8b5c858b00bc2078e910a620b0c04e829d00ae0f44222803b00e2345c1628bd3212e14a437f8c0b125d))) (q (q (ReplayFast.packedGroup 6 0x3d4083c00f1b2500d601a864702ce06d403b40f58c92003c2ca804f010a022c6fb8cf118fa2cfc12c8e0101d600ac02587350e761cdc15086f5029a01846f290931eb6410c76782091cd2417c70f853704fa0cfc2bb40d9801e153206ac40f1441034676790d500820f0c065cdb505290306038848923ae4282034cf9306321f82027c00f17d100c613184d2805f003c72c401784160afa007c02f001e0f64638802f00d2003e20b8017000a003c018804f013e02e62088e910a9e015c697803b00de3b3c85682ef061a085c7739061035d01a620b8069009e00743644069882e00bc00b80050182034403480170a0202e40658fbb178902e602780d1005e1044748854f0062015c0f88d2f082e005c002800f007603540378ecf215a151418682ef108e02e206ac0690a023eec00b8bc481a301a42808fbb07b2005c6f6406980d2105c0178017000a460c04f80cba08600c2034c02f082e005c0028069018301cc04f406980d2125c20b802f002e00148c18031009e1044748854f00ae07c4697800f007603040378ecf215a151418682ef017310fc10b91470b563b9c05c8468818300bc20b8017000a2eb2034c417005e005c00291830062015c0278d2f00d216ac04f806f1d9e0e248564069882e00bc00b8005230600c402b81f1001e013c034864917520296037829680d300bc02b804f1a5e111401881f1082e005c002800f01ea027c0378ecf0a8a3e72018c04f005e1044748854f082e0074878401780d200c402780c1002e105c00e8da080d301a4052802f019607bc88580c1082e043402780d504620362065c417009e0074017875f00d1029600b804f082e007473c406987b2013c00b8417003a393200bc02f00d2005c05280910276311a052c0a501a208c401781ef002e105c086804f0122032c88580d9190503460178417009e007401d810701970e8400bc0a500d200bc20b810d009e007400b8497022607bc118810b00ae104469781f10122442c74886470a8a119c10e80cb1da604ec24b80731b4a3fac27d891f099203441b940cb8a9e105c2ee83ab019644fa089c02f082e013c00e803b020e042e00b80c1230600c609d8068802f0294034802f082e043402780c1006207bc118801700ae104469781f122163a4406c86470a9e365c29b85450ab60874233810b0b7e173473e83ab235a032e2d8871501961752085c1130ae1005e01880c107b2460c71e802f03de01a41ec80a5002e04cc6724031805e105c027801d007600c4083c411044900c62ad80c1230601a420b804f003a0f648a983fd005e09a402f816b0b9a041c6dd80311fbe0a44397825b0c8a1d4438e86470a6e05cc2ba410780d2105c027801d07b2454c060918307fa05ac2e6855b04d200bc02f86490c8e041c29b80750f961cbc12d86450ea21c742ba810b02e706541b78ff903560b9c0f2832c82170f64085416b8ab600bc089827e81b3015c69780d908223a442a781f10c922f2c81e8101108e008482d411387fa19143ca8ffb02e61062052c069005e02440528145027635ea06ac04f005e015c0348073082e043400e875f012203547b340a5809e0294017805700d201cc20b810d0122044c7b380d51c4204e46cb4113805e105c027801d0ebe029206ac0571a5e03642088e910a9e07c43248f0b0c8e2f2c81e810105de211c77382c90ffe159c359817909b2129c33240a580d203048c183d902723862034c0c1014a01a406a40cb8cee111428e4069805e032c0438bad13c601a40928b991fe2132206ac02f010e01a45f840cb805e021c5e8802f0182021c0348bf1027a2eb2034c02f082e0434027803b014a2f2c0f7806900ae1924785903d0c8e10448858d2f17420244218853d05de3b9c5338f9d228e1acc16482f90f0a008426c81bf094e08c40bc838a814b105c027801d005e1d7c034c16b005d013e06580a501aa01a40178417009e001401d864702ce06d403b809e809f013c065c0cb01a9013e060804f07b200bc034811303de393c0b3c649207a191c885853d0189044e027802f0ebe393a06ac04f01a90296017804f0ebe0352027c3d900d219240278ef5014902ee5bc81351799029602780cb0176044c01786470a6e0292089cef5005e00ec8d28bdd004e00c410a80750e5e1c7482a8dec8177013c77a804f019602ea083c03106750296638802719ca029470c40bb805e021c1fd80bb18e1032e2b58a33005e01a401d841700ae1924785903d0c8e3c840f88797086214e476586790196001404f818b018a442c84b91370c4a07a2065c6470a7240f404880c522160a64145858e818b00ec08380c514ce0364165855303d1031602b913707a23c341f58112809f032c0c48e4d00d2013c0629043005e192420b80cb000a06248c181670a6e05f410891fe82fb105c01780052306331c09a8de282cf3b3c062c0cb0312031414e8167082e00bc002918317ba08748bc817d0c35059e0178417000a460c5e08501043a45e2027c0cb031239340658189009e066c017803b02cd066e70b804e82cf480420b802f000a47fc8c1404f819606240348417005e00148c180c507f6191c324853702ce37bc5ef8501009d059e20b802f000a460c0b38bb51782088c8ff4189882e00bc002800f00d200ec02b86491e1640f432381f1086e10c40c48d890bd6) (ReplayFast.packedGroup 6 0x36e77a840b0a1e036c01f841e81b7024c28780470b2a0eec42683c30a7a0ef4025838d07b61bcc06d8d3d1c9a042c70c43bb8126213429b83ba877b43541d682ef090619d431843bb964626ac5a943af812e06aa1d3c5f30bf217d421e890081af41f463084da80bb035c02e428380a2012c56f410381ae040a0d5c337070a0a0c77a829b000a06ac2038e09065646da0d5c29b03550a0e1c28ef5066e024417a84070ab20a0c0ec4337870a013c77a8097019e16541d3833705322f045ef8bdb01262604763433797fe024c1d787b9019e025c2038bc5157e2e640258336875f033c24b8595075e0a641d9c09306850ebe2ca809306860eb602390d5078621342228545087d0e9e04991cc87472e040958b988343101c0d04385839e0e145d64389804e3d5c3938a071c890e161c28389039e009c0498abf178a0e8690a8e008733024c55f43978a7e10f4424439587b636ea1c6d1f31c790e2e1e28e8f0a5208b21c4c097070b013c0e7c1cf004d0df67f283c486f703ac1b241cf880e073a1bcc3db19c90dde1ed8e4c86df024c0024279881a007210fc391043e09e21b5c13506190da607a823f019d0d9e070844a86cb00b402581e11e750cee0f4811f051508fe11f82dd8b2a00d408680d505ba0cec56842dd806a0b721a0c2bd0816074201ac595006a0d0406a836504b20d9c700873b0dea0f6c8218e191eb646fc7264367a0862cac5998f5b01622d4a1b2c08f06b10d060b687d7014100d60b68595006a0d040449043061a07047ad80b105e90d06043808903c908fe11f859505ba2b4408680d506770f6c63842dd8112043211fc23f01ef05b42ca82dd0682028406a802706b20cec02091a516661f5407b873486830b742ca834101aa009c1ac8617166624c4726435996460d1e1ed8dec868305b405042dd8112010416e91a5061a192409a82fa867b052c0f542dd804e1d7c04481e505ea1c7c0e0423f847e023c086423f810e023c11f42ad82462bea11fc649008208dc186823f00ee0a04013816d01fe076417d80ed055a097444440cf819e2fc2116c40914ae0f4a0d0c25d1d6a3bb2067c0f5009e0684012cb6b004a0d1c11680cf0b2a0a66204884d008e43541e1853d0842112c144c2dd0aa611d2116c0250a0e05b432487c901fe179c144829901da08b46014299955a2b0c074822d84ba140c44740cf804a0d0a02dc1c90156016c71640bb8a264582012c02516d500e60a88298804b3c8404a803902da165405d8409200a40fc02b8ba1004a01c4035826104b20cf44178507019e32bc41888030b8a08b219ec46508e611c441687eb20ca20ca012c3bb004a0f34214850709061c944cc852f1f2902ee19e8095109a192481e87c90a7a10c42dd83411782274c4ea8bdf17b62de412c85590b8a47ac39d87ab023e2cbc05d8b9117c6414c8a243418f9219245e28bff17f22e0412c85c502a2110c07488a3127e3dec45e433d812a16542f48513007e2134324903d0862278c6c4867521420d0206fc5130816120c3aa884d207a10c46c486ad01be134a0d0c04f01ea0cf40d0834782da026214cc14b172d06861a184090342165432490d50b5605b45c08341026a122452c88d702362f4418781688347228c7c188728343141c20584830c923bac14c85e7052605b407f8027157e03b4601850310f21fd444081a303420fcc45388950c52343a1a1d1cd17b90cf602780f506862dac19e8649207a191c218834713c62e044f0811f1732056c09a841b22ce2f421a3c027178a1c7c5ff4345891211721a1c095009d0d065c0833f823e2e6219ec16d0b2a03145ee433b80963804076802d03c20daa19cc50711c61f8c3c040df9076037c8284333957a0f6c5ed4331939208120c5cd8d03150cb64e48224806300c426a400f801e48ba195c00f20910c9e00786ea8647003c5384321801e1d2218dc00f1cdd0c660078e6a8627003c543430d801e387a185c00f17d50c1e0078a88860b003c50a4301801e2ae217dc00f19e10be60078a8a85ef003c52042f5801e39a2179c00f16810bc60078dca85d7003c71a42e9801e398a173c00f1be50b8e0078e5a8597003c54242c5801e397a161c00f1cad0b060078b3c857f003c677429d801e33d214ac00f19d90a460078ae08517003c664427f801e3992131c00f1685096e0078e5c8473003c7384235801e37d2117c00f1a8908960078c9e8437003c6a34215801e3522102c00f1a3507c60078d4283db003c6a041eb801e34e20f4c00f1a4907960078df683b3003c59f41d7801e39820e6c00f151d071e0078e368387003c66f41c1801e38ca0dfc00f1c5d06be0078b048357003c58f419b801e371a0c5c00f1b5106260078b1082fb003c6e24173801e33020b5c00f1b99044e0078a54821b003c63e410b8ab2101c12e821b0616081404040f58216365c08580f5011a2fc2085c0f502162eb4044859516160f6c6c380d5881201bc767804121aa0f0c31c904108620384225850701aa1f24295803f1f29031681f8649207a191c84b8529018a442a085c0f5011a192407a810b021a2dac28a859513c22f145c089e3157e012c075802b1c020f6c39b8bdd029a102486a8061083e379477a8bcb008e21342f483c30a7a0bbc5658675106e42845e881291731043604980f48217025c07ac00f1cb2)) (q (ReplayFast.packedGroup 6 0x2c8a084c00103c9033601980010c9237ea019c00102762f12012c40b1d65000e001802501ea125c01980050b2a0424066808514920342066c1090066033401280050b2a02145258a490521033615581a11c021cd415081090006009407a8005019a47046d042ab8342380439a82a1021201040128005078a14dc1558d67144a3aa2155c3a103410a46020806f1d9e10241e190d5208210d40708d6f089506860128157800200146b84109804a000c0844025806603b4000859507b6009477a815700de01048568ecf004e14e41b28a631bda102486a904105de108407085630895055e07680030002055c5e240258066000c0d0829105ba0092148c1a1052200cc1ed805f0b2a0aac156818b19ca04dc1c642ad9c021cec37a82590002165482182ad03de3cb44218e20855b410c1ed8595027a049470c8d350812204c14c42ab83420a44019884d0a7a0f6c0018595019e27845ee8bff13c602fc0c5812517a242e45cc429180660f6c00180010b2a2f146f680350812062c14c8dfb102609f60928d2a8343068407681568343012c00080270342382212ec49706d1055e1b280268067017c004c001000a0282001c05f0002001403980988003055c019800300123bd40008b528067055c0048033005247dc09d81ef1dea192411dc1331a0907be77a8e78839f11140cb416787b63912001c157012a000c004813b0065000e0f78009000a165401781cd02ce20ac12e81c105ea31dc8fb821d231a1cd2000c40704ba47dc10e800300020aaa0d7cfbd07e5055e0e7800881970f0c06583c48067002403983851dea00ca042c3db1b0d00ce0048033005200148fb8da0806700145858095020900260048157035e021411d808f1fa6017c002803305f5084e0a1830c835f02140278009019e055c09281e300be06bc022834307860f144f18b99081210d40ad41af9702033c09b815782124754042c085011e0bd40048105010a055c002805f0c9a062609e830c82af1f5c004804b06d206840be4105800a041a042c085019e002402f800502120494027818902ae04145cc4161860640e2082cff121b20b84167810482af00240428109009e0624067812503c6011c2ca815708120f0c14c90d5109a14f41778b990152384c0b086612165055e0ab800880bb01c402e845282c3123c0b08f768313033c24b805f0b2a09f2084c005175902165ff80090096068401340098212021400487d7060102160848085000a00240c48301035e46cc186821311fe0ab40a481511f9e0b0213ec34303170eb414c4085810a042604a808f157d02160028009060206bc14880338c9a0daa004c087009d0016002816d021100160b68005011a00ca002c009000a3d6c1f2400585e60bc40278009009600140c58e0101031cd475c9055004d0016004827d010a01048d2830d065a1384195859504c2012c0028407001e07e446581910102232439a8143064a3ae43018172865b066c11a837b057d0bce178800503b10bc60b682f10116013a178c08f006509f60b680f5021301cc01940b78b92115a004c009011a0f92004c10902da0f9403980f5010a0f9c0049043061a0fdc16082f308fa138405b40098b2a021400b816d07ca01cc07a80090096424c104837103c2066c76382f0802f16fc797800a801305b41f2807301ea021420382c105e606242e28ec70012005a05bc5c50ab2465405b410987ca036e0438004810b0f9404680db07ca474c1f380db07ca0c340428e010e6a3ae408487b91eb64154198410987ce021470087351d720c340b683e500e603d4084822f02b23fd4184843a8213380439a8eb9061a0424095832c810b0c341f2816d00e603d4042827d0f7204c457d427d861a05b403983f101e9062e203808b1fa63d6c104832b1d6a062a06dc3e5011a0fac0b683e5010a12cc06d830d2086424c10483f91c021cd439d82a11d721bd43d5827d20aa0bc213ec2590ab21714316857320b209f41cf8cd30c950fe620382f3031215642e287c31ede06842a48b3300923eda06dc3e502da01cc07a80db07ef380439a82a123820bd206dc16d07ca01cc07a808505e647043d980db07e3050c14840db8f722bec23f80da87d70f9404683e687d3022c0f243e783ca022c1f2c16d006502160b6808500650ce6205833883ef011c0fb43e1880a1c4a0d5c607035502e640580b8845709a4115400b84d2002a053c269014d0f761f688ec874f17ec1d343d9811200721ebcebb00390f2e1dd922a879309e47d643c7924600721dec43300390eee2eb801c875f2dfc03883351e6a01bc08f8b9702a22d720eecba103b90cde21b8846835717f48a340db880e1de2026c425104100ce1c2833703560ebc06d804d1dea165414c83bb0126192401943bb8b2a0a6404983ba806700cc70087350e5203e41bb4033969a2ccc5a980331691013606d8ef50f721ff4049840b0a1e011c2ca804d07862e844268eeb0a7a00fc2f48fd10d5a123426c81490536101c1de80291a661cd439490011a5a04bc6fe43bd964204bc578404d812601321ddcb2300520f6c20391f51bdd036e06d8ef50b2a0a6404983590b2a0a6442685371356042e1bb8b5281b7165404980db092e0eb477a804d821600a4026410b85362c8a026c3db14f229f46f6804d1c99036e06d8ef50b2a143c20585e9083d) (ReplayFast.packedGroup 6 0x159c2ef81e3083e2e8441e83c307820044023861907a23154106409ba2461034038848907e615945d08337211e0f0c1e09053008e186202ec05d013637ea02ec09b00ba079205cc0b9201102b67e890ac80bb08c4044823101363824000805d015a2c9470291f107b6110486a8df0815b017411d80ad00d6298c1ac81cb881a01047678ba1078618643138e8f1f3a44ec29481dd0f7e072a02ec0011c1602b402e80ed1645017611d806b09f2097480c805d042e102c0208a631d9e2e841e181750c4e45cc83e8e8f1f3a1a4c7068eab0a9e0f3c26784c1070d097611d84f914c6010403582170816299402e8ecf078605d431391731d1e3e7470686930a9e19a445684c1079d01765328a6300ba09f20fbc65703ed02b609e80ac847704dc6674231813606e60648bc482c306e4463409b8136021c04d80bd812a0324027409b8136023c264825d019208ec0f18265068600862068175039e2e8405e823105760a5c16b86b3004232d47b5816109b90a460e781890ef9097612e84c8850f0a1c0e7425d819208ec0f1826504ba0d0c143c3a7046201142ef840d1a3e2e8420f83c5086a147c29e80bd0cee0eac91c892d06c23b94331903900423e72132c0c90476078c12e877d03120d0a12ec1cf068508ee047810a845b00940d590ac8217000460040f7882603f204dc02f027a0c348d9809a8193032470480f7012a0324085823b01ee1024064828d0c922e8412e85df0f92107c116854f194e01c441e83c3008e01c4244883d053e466a11dc12101ee025406480f7051a3564132810b04ba062411d42658192042c064825d01ee48840e7cd1f008a10d40e783c484bb0004744425985b620f20dcd03d086a191c01d840d200a015c5d082970f7e16ac0dc806c8193032412c81210266329212cc6490242032409d8d4a839f189c20685df083e0a345d08e8f107214a42d9822d098a0f3a064c0f70192073c12c840d051a01c4323903d012a04ec12e853d1bf6299419b425d8c8e40f43138095081a0a3403889ef09120fcc218856510722eec16d4259839e03dc00080951c15084e0d58024839f03240e7821302662b9c01491b520fd084e07b80730132177c206841f00e604cc264850719fd05fe074817f15b5073e06481af8266000468341ab9b6a3e2a0d0c2b101d22baa064c0f701920254324813b1bf503860008e0a819303dc06480e1051a062409d815683130e9c2068d1f03562e8421a80bc81c304ec00086491cf50326070813b01ee0a34084815680bb01c402e8ea3042e15947e8405d909201140548ea30aca151c31480c922ea477c02e4109808a103468f8ba1078a10f421a8f6d239208b2070c00101c204ec1a9810882af19241c6410996960f6c72040e181ee102403890d5008a347c1e29041086a4614070892081ef03dc09982fa820b015c20883d1207a10847ce41018242085207bc13b059d02fe02380d9109a0f0c0e684110a7a0cda002c0010631000e10e8772800302fc07b8089000a000c0008b0a81ef000408240bf817e00040018005070a03dc14d8f21156103de16080be81a3073c86a40bf8002055a058c49702762e8a040c40b052100ce40d83b10185001e82184831f9e02a44098eb709964282000c0810066000400380890066000c058823f169102c60198595092e068400b8ecf0a860b7200bc0411d9e03441e1853f002d001e00080810066022400340178c1e10fa003c0810002005c0018b530102001c01940358c1a3a3a00bc2ab0065002606a80d0800302040198001000a002405082fb1dea03dc0178ceb0425002600b8081006604240048035016208fc01740b1820202fc17a80b1031102fe17580bf0313410c186410183820bd4067c71f004d00d62ca89bf006a027200bc081002e3bd417d8033000203dc066c137005d005e00080050b2a042412c80170bd6002c36085030a460a1a019c101019a033c24b803303123c841ea825d004d06260c480cd853603320c4c003157d040601981af0c8e14dc08082ad17fd040614d80338066033c066c0010266333a05bcfb51fbd027e8b1826505b20b240804081819a020404f8189016d0a464a780fc83130a440c486490112000c5a442918112000c2ca82911dea0b76001861716650a46037840b0ac600f476783c321aa14e44da82ee8313253c2ca8189011213e400182ed027a0b842218b268313102486a8ba107ea0a4205bc081013e033416e8ef5019e09640028595035e19240c482f1204238f401380b71cf90bc61c491eb0e9a009a176c003169902de110839b016d0b7604f808105ba0332170c40702a20dd48f542dd9dea16540028497035e0624013813b04bb0bb45ee4189808a102402b904108a60dca04fc081013e01cc12e802f129e0622167c649005d02060668081059e02240018b53000f17142038e17000d0b3e06682c1835e191c29b82ad05362ffa156c4070b8a001a0d7c001000a0262040c09f019a09640008005080e16540409043061a0e440d780a10c920b8c16080b1044e41740df8151013a0b0a0d7d0430311020604f8073019a0974017807304ba000400284f9014226fc0d78081055906be16085950bd601bc12c8261128214747e7848f099606ba04fc001000a027a160c59520bd0ab63ea833d1ac9033608480cd055702240d0c0010006)))) (q (q (q (ReplayFast.packedGroup 6 0x39620682968093033401c80e5009233e409e8e2920860572024c0e500aa033402e8039011201241418105023a0f6c671411d87b63b1c670410595c62b948578ade8093039402a80cd00ba00e404480ff008201bc2068ecf0786189c6da843f1d1e108c21083f3079e34bc2d78049020a03b408e816503e60954435411da08610942118ed922923dda082cae31d8e2b92072c055019a017401c808901fe09a41498165008201bc20680e5056642b408280ed07b6284c671883d046d04162dd89a315ca2b7c41e84ed02a2110c45d40e5808201bc2068ba10786447c072850315ce10340768a1723ba20f443840e59a06287457684ed02a220f40768870819b00e40728b83244200e40728b83019a017413480991432286c323903d0c4e10c47b68ca681cb0154066803900ba09a407280990c8e40f43139173087e108480281050eca04ec6704105970e2e345be40e580aa033402e82690132103424185070eaa09a4323903d0c4e10c488f87c90c8200fc42c825d0f9216fc323853702fe039488581df0c3d033601c8d0500aa00e402e8269019a0264323903d0c4e10fc21090050209033602e826500aa00e402e80cd020b04143b28b80820b338c2028162819b447c81e84310c8e189c01d840d04d21d7c5d0900500ae3c2c1fa844b1dce01b408284d7036e06d40bb911d014e3724411405585f600e609b8055007239e202ac05500720174066811d011203fc09b838d008201bc20980e91d9e0f0c8b98627087e108c2108949079e34bc0ae8c610b5a012445084dd09be052410682338302410c6e4420d8e8e3a743fb411d819a00e402e82690132191c81e8627087e10848028137026618fc76c920717b1033601c80cc80ab00e402a811d04d9015601c8055041a022409b813317e5083609b82e280ab017401c805504ca047609b80411d9e0f0c3138db50a8e04d48218e2080ab00e4074805d00aa01bc04480b9023a04dc0df8647212614dc104820c823b04dc16140cf861a410c38f819a80ab00e402e89330c8e40f4313843f0846109421080cf0c7e401432380e904d201c402a811d04d2084412a887d111a117c12484591126223c06b87070dee16d208ecf3707020472067c039019e18fa0e4c1c91c8908061018bd8819f0efc81e86470c4e10fc212860f1b6a18041004039819e103401c80ff04fa08cc14bc4830a0e09663aa91af007e1f22119c05d04d20a4c08f816501d209a41198d53009603a41348151080a09643f380b52086009a119c06f15f226941198236852701bc206848922460fcc11985651fb20cdc31c8633114109f601c826d80ba09961348098819f01745148039819e022401c813317fd033e17a8039819e0224067911f081a03a402e82690072120c28387c90eaa00fc0bf8647207a00ec618843110b209760f186b31b120924354823b904a11c441441e38a0e120c226905082ff1f24283911f207e05fc2d38fe31d46414484887850fea35d4172405182a2110c45a403981d2033c01c805d00a205940f191dd1f461cd43948723067d078e88f903d0c8e103401d8c310b7609a412e81510476043c0f1826c84bb04cc5ed423b8b7600ec2768151021e078c7de8e9504921bf4306883d116d078e218853d03c617f43048336821f202422f880e80a340f42188647223e1034074807109120fcc2b38fbd03c6014408781c98eca2fe2087c1511eca04cc39c8c030e9613ca01cc40d00ba40fc80280571742153c1fa8647207a00ec3af8ee7066e01b40878caf0fca06d401c82290fd1033e02e89330392033a106c051080213b40a884431eca1cd439c82a10e961ea427984bb00160f8c73340cf838204d41869043019d078e09989d313aa36220e4c06f0171070e5c68aec83732cd47b78b1882ff40fc2d182a682c7339c1018b78821f1034043d00514b216ac7c8810e80bb021c070805d010e06e40e1817f047601ac7f18565042e104c2418a6303c6058c19d83370a0e406c7ba820d039218843bb85db1d8a1e141b690f283c73f8c2b282170826120c0f188590142141c3aa423b94c60284118c507108105fe02e8649010e06e40e180a100ba05fc07f823102ca08ea12cc151046e144c8fe83b710d908ee0358a63046608dc694811f199908de276815110e108ce206841d04b242b2118c087038606e4050840d00ba08c40358a631bc6424c1238bcb046604d4507423389120fcc2b28337095620e2118c06b081a12241f98565208642b47478ece838706e404481c2841b410c7c084ae83c7406c7ec908f0a123e0482181c8838706e4043806b0172277a0dcc0870371068e00080bd86d60a72043c0bd010e01740478001008208dc1868135034628f414e41a3861a03260918214817b021c064810a810f017432480bd010e068c05e828d00ba010411b830d064e010411b830d00de01dc1198281052644c40f181c3082241cc2b2833720363e0484741e3826a465a0e1c36b0385068e04780bd817a017432480c9009e032411880ff00ba10342ef911f083e1f2426f820d02ca00e40d18ba10fca078c41e83c110de31842358874834700e411880ff13020ccc20283e10e721d2c3d4818103462e4408f8b78841b01742ef87c901920d0c04d820c83470ccc1ed8443158612fc36981a2846303a40768aac841b1034038848907e6) (ReplayFast.packedGroup 6 0x2c82180070112068405d8087073603fc04140879bc202e45ad408384d2098412a888a80a7120c283840b0062078c7a0883a8017192401c80011a0e000401c80330016001c01c805d04d2000424480bb09ae450417f805500a603a468340558176122489180710816141c012883511c61d54018868f069e108468a811b0a56051a029c4d70912125c18f910113ca046446b830f069a0d3c1a583b905fa16f4354888310d222144438613029e0aba005c0390002002c68581331809002e01c80011a0e002c01c8001006501460a581511aad00ce099811f1739002e003803900ba0004683800b073602ec0998c088017001c01c805d04d2000407481330132002c28388350d12302428185cf154a258a005c007007200045fe84ed02a206043a38e9d1f462f842048086800f0144003803900ba09a4000800b061a0474029803d1fa6032424480a91f1e00ca029c0390346002e000803906360174029904302d6088c00582390ab60954756880d213d014e0008039061604cc14e8101000e0e3c00080390636017400587db047205247978ed0800f000401c8053061a001c09e825a800f014c18680010072032408e805300aa0af4003911a80ab000401c80bd00a700e402e82690002014400585ed04720e6c79782611251014601c800104b60144092821480a3000401c831b04b6017408e806704fe123c0288d771ef20524184889b0fa6098c04e81c680a3000401c825b026e0a72005c6890d823efc01c805d04d217ac005403980ba09a402a805300a2029c02e803900aa014c07d826900a2017c063808301ee033c53640c7818e026207dc05100a601542068039010603dc7d580890361033e0378338818f00f403785db0a1a0a141548840816f168c227408380a2014c02a803900ba09a404c80b704d219248b98dc9076e1df48b98ea301063ef205bc2690c9221740678098814f45cc1db408384d2029c12580830a0a244a041c45f08d611dc487890d0c8621fa028c08300a202dc0b340838072015402980510106192402f803514da00f41548188816f00e4041803d00aa0144076805f00a60174276815120fe1ce43a582a907b606041c886491c3203340c48a6c8107014402f826c80a3014c02a803900ba020c0288089006a02dc7138b4f162a089c06340b7807201540418051006a02240298157215e04f459340359a3e3b3c01a80cc80a30174132805d00a6020c02a80390c9204440288e27016e04e45fd40b79c4e04f46e7871f1c75014602e803900aa014c088903d0b7619241348083049e08ac05b8e2901f60e440288e3e816f01741348053010608ac127803900aa044481e85bb0c9202dc1c88051027a1014100405180a2110c422890e816f054405b90af02762f3205bcbcf1c2a02dc6d940838106014c01c8e290c9204f40f74111814e015a07dd0af02762f7a041c03900a6015402e8083011203ec088815681f700e402a80530106022402e80fb022304f40338e2681f719245a389b31652062429a8af68107014c02a803900ba09a40418098819f29740b040838c92029c02b808300ce0722041c0831c761d945f74083880a080c5f8406784aa0544202847d0106360c39a405380ba014c821806701da0412033c05500a6019c0448b5280cf0154029803901120174821803d0552033c1188b49171a019c38f8b33081a347c0ba843d174245cc0928f6d15fd033e0298039007a015404482a92086017406680cf022203b407d80b91b8242bc6ec4111969e06e459a815107c6421c3d687bc819f033c0769043020b02e401340fb81da02e482186490729033e8218089007a01dc10480c7004d033603786490395031e2ad82550e3e3ab4598871d02a2101425440b980960442033d1731639014e02e82690132019c09d803900aa019c02e8053017203340638125172242bc5cb40b980ba00e402a806700a602e4066c125173502e602a805d0172031e8b98125171a2e7a05cc05500720174108805680a740f421a843d04d201c47d9816100a62e2c7b6830913aa1f4c4f3406780ba09a404c805500720174033864917e219240908d4a80af40f43238627118e015c384836d200a0fd47738161221606d43f484771051019e81e84350c8e189c324826900e23ecc0b0805317163db41848a750fa62a52029c0711f66058481e86470c4e02a407d836d086a0114206844900ce3ef474785ff23d214a402980631142107447240679f66019c06383ed0df9015602e8269014201540678323019e015402e811d00de02e482180cd020a049410d4105a086049408240cf80aa033c186813d005d033e01c811d1f6601c405c805500ba0c7c82180cd02c6033c17590af05d1058e821904f008a01dc0548b8b1d460d442b2880101863f4403182df033a2352067c1c1215e033a08ac0a906ae0d34061811520f1033617180cd037d0476499805c80cf02a4038804521720aec86c853d0332019c0e2411183c2069c8f2410583d61c7c10240cd8e3e05f203ec34d03a9015632480388093120c088403980ba00e402a80cd0092039404480ff00fa04145748cf919ce06a466290432409041603e837922e6041203ec04100de103476783c322e6189c21f8423084225241e7815d18c216b445084dd09be0524682810501da08cc3a38e9d04aa01f2082c1c315c5)) (q (ReplayFast.packedGroup 6 0xf0c25183bc8103157c00e840d00de0fcc1dd80810e0901b6211805c806f002c01b863e80cf147c1de4037800e007401b806d000e002c01b808101fe0594043809911ce02840338013016102d6371922d1fcd02c61e184a707790286134828d0abe007420683bb12ee3fa42c585390a7e12f456583f3202a1fbc1ce91da810f001c49580988103447c00e4067803a10342af84a5077900de003855f003a10341dd800b1e4240f488f83bd0f9210c447384a302ca0fcc01885bb075e043a018d03d012a4604802401785460a9416382d11fc20d8a005c007001600c402091a5002e28f44e1808701120204000806701c200dc04f8001166e42bc5a84017800e00c40058001014202c40028017013e2bac09b8b4a806f00047128391006d02c6018800b01120012050c007006201048d2800b0002475405880a101aa027c0aa40b1800e00c4675800b0112068a04fc3db1c9d02760008b54810f0004005831880db1f242f2809880cf01142048d1f174243541e2843507ea056a031c2d505a205a451540318062002c08580010dbd00c600580310c9206ba018c10b001701c4003855f003a0eec20683f309221224005831f006201041eb80550786017680f8267087d01562af801d00e210341f984931ec60eec054845500b900c6005813d00160c7c003855f003a01c420683f3091212442498039000e015448e400b800e157c00e8071081a0fcc2498f63077600c4054800b129e00f422a83d700bb41e41949110801700c4003855f003a01c420683f30922124c02a8fb3001501562af801d081a0eec4bb915d01320146134828c8073157c00e8071081a0fcc2448a93001500c6003855f003a10341dd8977007200c402091a5026e28444554039800e157c00e8071081a0fcc2448031008246947104031807209940184039800e157c00e8071081a0fcc2448491000e191c81e853f087d00c60038031003a474c0478de28063001c2af801d00e210341f9848900622474003855f003a01c420683f309220eec4bb828d2466456c0584031800e157c00e8071081a0fcc244891d000e157c00e8071081a0fcc2448491077625dc146923322b62f0c0998cca8017157c00e840d077625dc3e34009812a0072003c039001601540038063027a00040918d4e800f001c00580090062102c07e403180a20174033839100aa00e409e80368013019c01c805500a2001c0008031027a2a5c004838c806f00045a580371ce9019e005803900c50156018800b000e01542058fab0072001c005803100ce01540368001010704d43b8406d8816000469b811f1f56337202ac06700a200e402e800100aa0e4403680370246355a036c00102462bf2033c0070062002c01c80010682018c09a8d0680c7000471540558002014401c80310016001c59683db01aa3872028c051006301741348031013100de07684ed02a241fc7b481808063002c018877d0c92018a018c00b0072000402a8007006e102c00581d100ba002c0008039000e00c401b921f081601c401281d113d22e1407480670a06302406280df1f79019e6028bd5044e141c1348866806f002c01c8001006e0156372805517e900de018800b00c600dc05487db133a0d140618a5b01ba3d1c0d6806c80c7002c01c8001243e002c01c8001170a04d45ea40318062002c01c80010276015609e8bd48063002c0038039000200c407980550dca2fd202ac4891dfa26747c78349106900c602e82690016163401c809f0002092c90f8001180a2f541c8822704aa23d2005c00700720174005803100aa410c0448063024a000457e80ed00cd018e0008b4b01da018a033cafd01723482031cb4b0172375202ac031001600e4029c00100a6049409d8b9c80a745b45fa40318062002c003803900ba09a400080710152413c02a9043007a022403b8261022a019c06182b706ba0d445c5907900a61dd40e982550e32061403188ca80cf00c402a8007209e01c401c8067004a0ad42b4406780ba09a400380550062022480c803d00ee045401c8261209e002c00080530d7e428c83c835106aa2004041825500cd020e832806280cf22e40b8893880c7147c20e870e80ab017413480990062015486c80a9001600e402e8269006e030c13082490d52018c5c5834b04aa21f40bd88f480c700e402e826904c20004029825510fa23dc0bd88f50e161b2a02ac05d04d2026481e8647006200dc7d9904f015201c400580390002018c8f48fd113d604ec54c403180720004683800b0062000401c81370479014604480068063002c003803900e200c41168039001600c4003805d04d202640388213207900c60058007007201740008031208602240d080ff00a233ec68580671a010146000813704d2098473a8b4b04aa3754202804b0fda02d2018c0010072002c028803080a713b427c8e7480a344cc09b8bf48063000467d813b1709002e3248007001600e4028840b0906141c41a88e30d1200c421080d500a5014602a80070016022407f80010072068402e816500a2021c041850310e2107443985cf1a16047c6af40878002144c11b8d01023e355a041cd0d023e358202ac0070016022407f800100720684821805d0176021c1cd85030106141c02a88968107001c05d800b00ba09a404184d713ca435c46b834d0ca1020e02e80010072) (ReplayFast.packedGroup 6 0xe001807b00560724701402b80561014101807b00060d1c4ef800701262c8a01bc40d0a2a00da03dc00700060dbc015807b1c0608a40eb884b01222d3407c872f0e5a3a143228ec109ee19a47578e550a6e0f8c88783c08123104400381d7174239cc28a864900ae0cd467f407b80561014101807b08222e840158003051a04bc0a281411bc634ac6678071209e011468f8435087a480c1e280a103b901ee03d8405000600ac101800708222e846fd85150c92015c908407b880a000c015820303c900ae5fc802b08fa10140278003000e024c55f804b1c962f12015c02b17f101d6108904c8057013c0018007012600ac1a14057a24600da015c00701262afc5f8840d1742012c20280070a2a192488f826f007e00dc5e28b8118062e6401580eb09d624540a984810e6e1ce40a687a900c212ec6f2845f223e1034023884d01ae14f41e18857066d000e003809703ae01d402f80d900f6015c03a8145061a04bc0a0822f000e0ea4202849704d20a34048851b05f602a4846821d0006170439382511d3a1c840a48d7703261244452873c81231774208807b00ae01d40a2830d028210140038269051a0bec02280a9209e423410e80030b821c9c1288e9d22621c840a48d7707da12442db8a7f0a9e3f440788d1280ff01c402280a30572124403f407b800e025c017805700ea01ec19a805f04d20a3406c81cd082200dc244807100be10445d2883d0aca456405f8f81078101d603a81d880f7192417d40758122001a02bc007012e013a01bc0711fb200d60058565066d0026334875c800f000400380091b4500ce111819522ee42047cb40098066001c01b8009006a015c524803880af002404c80351dee00cc01b8027000e09a4146800916162eb46cb855f081a0eec4bb90bf032a491c4028251078e16dc0a08cb7010a10342a7841f2472480a01cc55f081a01bc1f98041077625dc76783c3083e3f1c91980ad00d900d601a8009000e02145854035806e015c7678537011e002401980070072057401a91731616009c6d08d711fd600b46f281ba807300dc02b808f008210345d080090066001c5858da11b2e29246b8804b1d8e36748b980a501ae369407f80390196173c1974057801200dc019800700ae25e403a8b0b175a009c0f38d7080eb09a40e784c880af00dc0048033000e21345858bad1b42365c52485370052087403a855b0e5e19142ba8feb0cde02648b98d7b04d20a1c2644039807e3b3c8568627008201bc206843f0196108c05b83ce801300dc04a8033000e00241ec8f2100722eb40138d711e72361a01cc3bd1e420eec04a903d0c8e0f548028435006213042628f59078e01ec058885c801300dc0448037012a001c01c88c700122eb201cc037012a00cc0038da1175a365c524821d0072002201dc1891eb900e6323853d207a00ec80280cb05de015c2b38ea31eb900ce01c80330136001c0728a3f05ee46ba04dc649000e026c02f80ff006e00cc042840d17422924061409b8066001c04d40c3881a01040378ecf0786447c6308431066e20f445080a18a5a0d9a04dc10701122c2a029c0a1077900ce0198039800e00046d140338072026401b840d0066157c495800b22dd00ce00380330136346432480528137001c01c8033018600dc042835301363602061c0071615018e3e485df013100e6019803900c5019e0b787c480c719240038d1900a7049c65b40398066125c0038071091200e401b840d207a025402985070f921d5401f885880a7002c2b2807100c60cdc51c8a4f06b6291a01bc007020d00ce0038bac801701c424483f2801336846c387651ae1001e0008007001600cc004803700a6356c092894f0002048c7124053806e002400580528013001c1de8067000e157c00e840d077625dc01985070a1a0e5c004806f129e023c10b84c30d2e0f240ed8fe90b1628042bf4009800e019c0198009001601141e28045003a141c2af840d077625dc29c809904d20f0c1468fd11fba1df2033c009000e00cc0058067017b0ef4056c01d081a157c03783f3077625dc324913b007a02f415991cf247202b205ec55f003a10341dd86490a3e0e5c03783f3011e347c2a88435092a48e433983c904be1b3c3a1870e81430074206855f00de0fcc01e84a30785019e00383bd001202640198045000e157c00e840d077625dc134828d0c920f141e1851f0a723f4491c867307920a047f44009800e0f64003801d006600dc0048647207a0e5c04a8539086a02f403380b1014102f629c855f003a10341dd89770dc61acc8ae82d30aa902861de83bb003a40142a884c5014201ec1e440b18abe007420683bb12ee0b441888f8681430eec2af84c31d7a28041e44083903220fc139882280cf00741dd9005054e130442e8f58801300dc003801d081a0eec2af80330012019c3238f21207a02541de843500621b8c37882451fd1002601b80070abe007420683bb12ee00cc00483cb0c8e40f41de843500621b8c91c923b22b900de3248033806e002c0038001006601048d2808314d100ce01b800b000200cc7994081906a160c3e44037800e00dc04080878082157c00e840d00de0fcc1dd848300da0f0a040c04107b203fc00e83d70abe103403783f3077602041ee88e70a620f34043806d0a3e1142043c01d0082157c206806f07e6))) (q (q (ReplayFast.packedGroup 6 0xc011809f002e0014007802d008a000c00380010812192468f90d5078a10d429c828908961ee46ad812f1cf500b600080030046027c00b80030002341c01681411cf500b60078409000e001428a826f01820cd400b401f8bc2146420f4017801e000c0038001011a3002002c003002e001c0468004802f00040018e8900060004011809f0046003c003801f002e00b4017850f0006000477585bf0bd200cc02283c50a6e2a6c7054033800e00bc2878eeb007e102c5d080290096000c0008e0b1a0e03e4075872b029a01840c2818b01a219d4293402f805e000c0008e0b1d0608a420281bd0b8100be0018001164a0d6c5a8402d80f6003a011c01f0006027200fc0070126003a00bc0030215003e0028003800e000c00e808d0006003c00383bd003a0eec2af851923dd003e00183bd001e000c00e840d0776157c00385150a1e146400b801f0032004c77a83c50786025c0498191031e14e42c480b503f2008c1e8828d01963c0c17782cd0cf63d2200bc01d0a32143c28a840d0776157c1f986570322005c017801d081a0eec2af802c802f0eec1ee855f003a10344bb854f002e00be1e083c5008a01b200bc53f0b123c648968f2b1f0e2c0c21388ce801f000c1de80030776007400385150a32003c0c8839d18060e74038802f1cf9003e001801d000e0eec2af858b0a863fa404b82450006157c00e83bb081a25dc00385150a1e14641f9858b005a06440078d1f086a025c00b915d034a19740558e7d180600be0978d5c801f162c2a1806d078600441e883f5084e112c7c382cd0cba198c77c8363001d00b6371922d062900ae046801c8013002447340238106008c40a82751039008e041827704e2209a007c0ab01a5002633f801d081a0eec2af86ed06da0f1c0ed89f28007001c001808d05ea000c003808d0046000c0078009000e00ac01980430f7200bc117847f005a009a021c033000e00ac0218049020a03ac0b9822508fe00b2024c007005600cc02189270612012c70d810507be03ac0168172808705f402b829480670fa4003402b8116017c209806f0ffa120c7f9850b212a1d5442c82c705a60c14190828d022625140fa825f01d6078443b4023800601bc007800900be104c0039043061a00cc02181f7004600ac098822e8057022c821806f042e104c0ac8a35091e249c3ab9089062e02bc6c4890103f60132011c00720860c34037821705960c4c01187b904d607b483881be80470c3402f8007052a03ac011812903d9008e186806f042e01040ac8703124e424c844802b058a0c5c03e802307260b2408188988087410c2098bcb01dd00ce00380030116410c186800f051a010c02780330f7204c40f44033800e410c0458049061900b60f0802d04aa02e4019825321ce11cc236856d1f961d8a027c08b05cd010e8218186801f00240218065046a01d4007819b03c2094a007c04300ca08d403a800f05860be41838003000e013c84982090012410c186825510ca1ecc74e8ec300f21fcc0af807f03e1019603b800f00ca002203bc04303c901960258064809f000c007815d009e075a03ac5bf0b9e06ca027c0030012010c821830d001e012c02780659d8e00ba027c2e70093050c145400f8c92000c0218009009e01dc186904300ca000c0048043009e01dc1869043080a012c02f800f00921b040d985bf00ea079203bc07703e204a415f407780ee14d4117407783d204a4145404f80060024021804100ee013c123912300be01bc05f404f800e000c021800920861e0c0278065833608d415f805781d602e2027c04300121014024c04b00be003c03281b303ca173c03a40438006022c003402b8cd619bc162400983b2000c06d8006800700ac0018007001200dc5ff8d59008604bc73c4043800e000c015803700122ffc3fe809a8013010c0038003005600dc04b850f0826107c2df80090092015c04880f90e5e191419a804f0cd21e7a027c04f19ed0246695812f1bf5015e00480490006001c015850f0826107c2df9173008600dc04b8e0d01f21cbc73e8d5d0c8a04ac684804f808a0f1429b8ea680930024001802b0086001c049803715f604bc5a440098006001c0158043012e2f140039173006e300c02480451a3e0f14217853717e22e64108847f0f420022024c3a317e1010e00380030056025c3fe80430092013c02b834701f21cbc32283db19ca394407585cf1d4e41d40824057800e01243fe809701262c8c02b80910eca2b7a048c483000e1c8c39786450b9e3ba4333913480af1d9459c404f800e00ac1d980438056000c00387c90b7e010c02b804f01f21cbc32287891d4e41d4013404f8ffa025c0278cce80af001c3fe809315ce001c027c0370669010e00180070ffa2e04001802b009e001c7f98483012e154412f87c9007e104c287875501d62f141088255020a011c42683c30a7a216421880430496207a027c399000d00de28784130f72056451a848f1ffe1d5c08b8037002a032a015c02b009e015c0158003000e1ee4017814105f5015e017812f045d00ae02780070006104c241850b0eaa015c3fe822f024e0bea001c09100060ddc015800317fe028454f8e79025e05046ac8d0503120422050c007081a2e8428a864900ae026e68281271ab10246001802b00f6001c1b78b5280f7025c003402b85ea) (ReplayFast.packedGroup 6 0x13c28a84b08017022c03a849701a6002c099804c801701d400580250092013c00d8299004d002e012804f0a2a067c0248409083e002c1e083c300220f4c2948cc30961002e0278515001600940248409083e16fc1b7806d033e007c0158935015d00ae24b816d01ea04fc02785150812107c2f4807d01760cd200fc04f0812002c1b7806d0036007c021808b009607e486a80651bca07f477380eb0d4621ea012c025003b024c027401b809e141c00e8483081600ac039801b0eaa00243e48063012a447c01f903d01922164218806b005a019c061402d807e0ef403986b3032e083c124823a803b013c00e802d0102191a016c40b207a10c400487c9018a078c04a85e90dde20d2015c04f012200ac044801c8057120c027840b0a0e0964048402981560e7418a402381aa01b200ec04f001a00f400e800900ea00cc04c401d801a01b400e803d0a0e005c2f282a701a900760068075001e00f40488009009a1924099808a80370024026400d809e01b403a801b0122008c006801d008500961ed806c8047008c025801b00120262011c04f0036024400ec0970276013200dc0750136000c00b401581c60c72004c04f003a013c049801500da006c00580090a1e102c02f809f1dea07e46f28027083e088406383c5008a05040454015809e00540048037025e028200ac023009e01c401287b90012125c84581ab002a0f0a011c0a1025e0022005c097009d0026004800a8037013c04b8042801300f4004804f0de601f400d812d01410026004803c803b023404840098012002e048808d009d002602780970016120c285840b0eaa01cc20f803f0012092c1249095226a19f4011802908420072014c0c91141008e285840b083e00fc24187550306135421081968013008c027821d01260024005850b090600a40c1889f031a414489a906d1e3a194c311854b06be1a52014c50b104a11cc3f4401d8cfa01cc0cb82488013013c205850b09060fcc0048565083e00fc2d2801d09a50026027850b0816120c1f9800b083e00fc00480290ad214bc295837c8053142c2058483005a00a41f940098a16013c00580088053181400e40098816120c016802f0052002200ec48308161d5400e40238016005a00ec8e308423e52005c00b1f82007401580ac803b013c7e0801d040e002c011802b8a160ef2011c12d0149007620588d902f20e0c828400b9f82013c20580970b2a098400585630046007446c806902b24142011c40b0906002c1f98fc1012e378c71685c9041e095c01188f923ae20d2011c57d0f910076103801d025a02fa00ec207009e025c2ca8261001604b410c840b09060fcc2ca80970146095c1c9801d004615f447a401d8816120c1f9850b003a475c1bf85810e021b4200ec4830efd002e7e0809700e2002c03e8219025a028c2e482571062207c4288834801701c405f812d1c5900263fd81e305b21ae2001c00904f201bc2af83f3003a124400583bb000602cc02e90ac803b00748e98003026a047c054401da3a60024001802b1a3204a403d4009806201d2001c00900aa01bc2af8031003a000c7f18f63011a02dc03c80b9129e048c04e40038012015400180b500a601da004c009000600c400e8055011a0f6406084970071002602a8031003a02340378497011e0f640208087129e0e5c05382a90776157c4a482790ac625dc51886110b1617dc004850d1fb50156001803100fe020c018801d00de102c2b1805700c2001a001c03100ea0154045816d000612cc1ec80bc80ab00c400e8055011a02c202ac031003a023402a864907b200e200ec01d063100c6027808f0061033e03780908063033c03680430062033c2ca8ef504c207e46f281bd004e082c4614031809e02340278089006100ce24b8073006500c602180d10486095c82a8ec300da0134018807c81a30904013409b809e003e70b800f01a2088c0ff8ea8801f033c00780d10b8a410c04d8ecf0a6e084412b8ea70f761dbc6f2827a81ab0f6c024400f801e03460478042801f0354068800f00f90356046804c81a301cc06840d381220346019803c819f022402740cb881a09bc04c40c9a0fa308c7ba40c79f5216142bc881507e5008681e9005118e108404980c500420ef2018c7690061000600086e88187000460340c1800227ea05fc001187102e60008c2e816f000460c40b58002306a058c001181902be0008c10815b000463440a9800230a2052c001186d028e0008c2681430004619409f800227fa04ec00118c9026e0008ac6812300045b5408b80023072041c001184101fe0008c8c80fb0004633407b800230f203cc001188501de0008c8080eb0004648406d80022b42032c001192501860008a0480bf00044fe40578002280a02ac00113e1013e000810c809b0004623404b8002322a024c00118e1010e0008c5e807b0004641402d805a0fca019c23f01e900b631e802d09a500c60f0821e805f181c246802d206e134a016c48d20d100a630585691291008e2e483931275001e022800722b9008628380308037102c28a84830eaa1f2401f807121423f647ff91bd2076188c218883b002a006c68a8e430789005e0008c8e801f17148e090db21f100361078029080611f47a1902d001a3a92003c4350785001604a80210521000e4a7803d1fa6090402a40018002)) (q (ReplayFast.packedGroup 4 0xa340008045009e01cc24b806d001a002c1ed80491a3e00141c5400b801200340368269051a04ec042804f00760002004c017001604ec006804d008600240278229109600040228d1f078a10bc03284e50095002e09d801d00990006000803d01160504048804f011a04dc026400181160004067807106690006000804f0016022c00980930021004e04f805f009e1034026811f014200d481e8022802301b406a8001809e002c2068ba10002000c2af83bb077a00447ac84a5090a121c785858b019601447c34011809e002c000840d07760ef477a80030036447c1d280190026030c1e883c31e06129c01082d900523fa414780ca8003004400080ce80230044027884d0a7a011c1e1800b081a2e8402f83368003013c00880470786213429e801b001610345d0801907a20fd4000804f0a2a01c402680a1023e022a000c071086200548298000802b0fbc2564011809e006c005840d002242b400a401180220f4c00f854f0026434a008c01100b20f147818e8f0a9e0f3a00fcba107a20f4c1fa854f066d0056027800b118e10341e083c300220f4c2a78f81003e0264027800b0036447c1d283c10c3210341e1801107a20f4c2a78f810026112c16c8315003e0b3477c8ee30bbe0094847801501ce0a3c1b14025849a0ed40bc805a803f) (q (ReplayFast.packedGroup 2 0x160008649000a00f2004c6490001001600b8009009e0014048800f00ea013c0028091011a013400581250141002e04f805f033e013c00280910002022403680d51d9e033468f86270c323db2004c04f000a0244046804d004e410c09e807c800b013c0028097001100160278005012a0022002c00904d2) (ReplayFast.packedGroup 0 0x9000a000c048803d00be027c0008007028a01f4097904f0141)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29611 : (runProg 6 (evenMask 217) (s29611,get4 s29611 0) p29611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3927 := (m.poolC true [28] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h21 h36 h38 h44 h52 h71 h72 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s29611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4194,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z6158 u71 71),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1971 37),(R (R Z7032 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2937 121),Z7677,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4959,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u72 Z1230 72),Z6590,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u37 Z2291 37),(R Z7158 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3196,(R (R Z7843 u52 52) u116 116),Z3196,Z3196⟩⟩,⟨⟨(R Z614 u108 108),Z5432,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1427 91),Z6782,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2453 44),Z7285,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3303⟩,⟨⟨(R Z802 u8 8),Z5820,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z6913 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2788,Z7453,Z2788,Z2788⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,Z6238,Z1107,Z1107⟩,⟨(R u121 Z2093 121),(R Z7051 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2977 121),(R (R Z7719 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u72 (R Z404 u71 71) 72),Z5029,(R u72 (R Z404 u71 71) 72),(R u72 (R Z404 u71 71) 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6692 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2350 u38 38),Z7182,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3214⟩,⟨⟨(R u14 Z673 14),Z5493,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1501,Z6823,Z1501,Z1501⟩,⟨Z2485,Z7318,Z2485,Z2485⟩,Z3351⟩,⟨⟨Z894,(R Z5958 u71 71),Z894,Z894⟩,⟨Z1635,Z6932,Z1635,Z1635⟩,⟨Z2830,(R (R Z7483 u52 52) u116 116),Z2830,Z2830⟩,Z3747⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4542,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1140,Z6320,Z1140,Z1140⟩,⟨Z2170,(R Z7074 u71 71),Z2170,Z2170⟩,⟨(R (R Z3099 u108 108) u116 116),Z7785,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z501,Z5308,Z501,Z501⟩,⟨Z1357,Z6729,Z1357,Z1357⟩,⟨Z2409,Z7207,Z2409,Z2409⟩,Z3264⟩,⟨⟨(R u14 Z689 14),Z5568,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u14 Z1517 14),Z6860,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2585,Z7371,Z2585,Z2585⟩,Z3433⟩,⟨⟨Z931,Z6034,Z931,Z931⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6973,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨Z2861,Z7536,Z2861,Z2861⟩,Z3824⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4718,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1197 u71 71) u85 85),Z6472,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z7117 u71 71),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z3149 121),(R (R Z7808 u52 52) u116 116),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z558 91),Z5383,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),Z6756,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2436 44),Z7259,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3280⟩,⟨⟨Z766,Z5732,Z766,Z766⟩,⟨Z1548,(R Z6889 u71 71),Z1548,Z1548⟩,⟨(R u101 Z2732 101),Z7397,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3521⟩,⟨⟨Z1001,(R (R Z6086 u52 52) u116 116),Z1001,Z1001⟩,⟨(R u37 Z1880 37),Z7007,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2899,Z7566,Z2899,Z2899⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4222,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1095,Z6170,Z1095,Z1095⟩,⟨(R u101 Z1985 101),Z7036,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2941 121),(R (R Z7682 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z392 72),Z4966,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u72 Z1237 72),Z6610,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u101 Z2311 101),(R Z7162 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3200,(R (R Z7849 u52 52) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z618,Z5450,Z618,Z618⟩,⟨Z1447,Z6788,Z1447,Z1447⟩,⟨Z2464,(R (R Z7289 u52 52) u116 116),Z2464,Z2464⟩,Z3308⟩,⟨⟨(R u72 Z811 72),Z5847,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u91 Z1597 91),Z6917,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2797,Z7458,Z2797,Z2797⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4358,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z6270,Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R Z7057 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2981 121),(R (R Z7727 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z437 65),Z5038,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6698 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2376 u102 102),Z7186,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3234⟩,⟨⟨(R u14 Z677 14),Z5507,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1505,Z6833,Z1505,Z1505⟩,⟨(R u121 Z2516 121),Z7338,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3373⟩,⟨⟨Z906,Z5982,Z906,Z906⟩,⟨Z1646,Z6940,Z1646,Z1646⟩,⟨Z2839,Z7504,Z2839,Z2839⟩,Z3754⟩⟩,⟨⟨⟨Z88,Z4614,Z88,Z88⟩,⟨(R Z1144 u85 85),(R (R Z6334 u52 52) u116 116),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2217 u108 108),(R Z7079 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7789,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z509,Z5329,Z509,Z509⟩,⟨(R u91 Z1379 91),(R Z6737 u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2416,Z7230,Z2416,Z2416⟩,Z3268⟩,⟨⟨Z724,Z5584,Z724,Z724⟩,⟨Z1522,(R (R Z6870 u52 52) u116 116),Z1522,Z1522⟩,⟨Z2594,Z7375,Z2594,Z2594⟩,Z3470⟩,⟨⟨Z935,Z6046,Z935,Z935⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6980,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2868,(R (R Z7542 u52 52) u116 116),Z2868,Z2868⟩,Z3859⟩⟩,⟨⟨⟨Z181,Z4922,Z181,Z181⟩,⟨Z1201,Z6498,Z1201,Z1201⟩,⟨(R u44 Z2236 44),(R Z7126 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3172,(R (R Z7812 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨(R u44 Z578 44),Z5399,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1397 27),Z6761,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2440 44),Z7263,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3284⟩,⟨⟨(R Z775 u71 71),Z5737,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1552 u78 78),(R Z6895 u71 71),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2748 u85 85),Z7409,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3545⟩,⟨⟨Z1018,Z6094,Z1018,Z1018⟩,⟨(R u101 Z1896 101),(R (R Z7012 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2907 u116 116),Z7652,(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4246,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1099 21),Z6190,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1996 101),(R Z7041 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2945 121),Z7686,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u72 Z396 72),Z4975,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1242,Z6618,Z1242,Z1242⟩,⟨(R u101 Z2320 101),(R (R (R Z7168 u52 52) u71 71) u116 116),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3204⟩,⟨⟨(R Z644 u5 5),Z5457,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1477,Z6798,Z1477,Z1477⟩,⟨Z2471,Z7296,Z2471,Z2471⟩,Z3313⟩,⟨⟨(R u72 Z823 72),Z5851,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1620,Z6923,Z1620,Z1620⟩,⟨(R Z2804 u102 102),Z7463,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4406,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1132,Z6282,Z1132,Z1132⟩,⟨(R u98 Z2148 98),(R Z7063 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7771,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z455,Z5052,Z455,Z455⟩,⟨Z1329,Z6716,Z1329,Z1329⟩,⟨(R (R Z2381 u78 78) u102 102),Z7194,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3247⟩,⟨⟨(R u14 Z681 14),Z5519,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1509,Z6851,Z1509,Z1509⟩,⟨(R u121 Z2529 121),Z7344,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3380⟩,⟨⟨Z914,Z6005,Z914,Z914⟩,⟨Z1653,Z6947,Z1653,Z1653⟩,⟨Z2850,Z7513,Z2850,Z2850⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4654,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z6366,Z1148,Z1148⟩,⟨(R u44 Z2224 44),(R Z7086 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z3118 57),(R (R Z7793 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z518 27),Z5338,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),(R (R (R Z6744 u52 52) u71 71) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,Z7235,Z2427,Z2427⟩,Z3272⟩,⟨⟨Z733,Z5601,Z733,Z733⟩,⟨Z1531,Z6876,Z1531,Z1531⟩,⟨Z2639,Z7387,Z2639,Z2639⟩,Z3495⟩,⟨⟨(R u27 Z954 27),Z6065,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z6988 u52 52) u116 116),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2875,(R (R Z7553 u52 52) u116 116),Z2875,Z2875⟩,Z3868⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4930,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1212,Z6572,Z1212,Z1212⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R (R Z7141 u52 52) u71 71) u116 116),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z3181,Z7817,Z3181,Z3181⟩⟩,⟨⟨Z592,Z5412,Z592,Z592⟩,⟨(R u27 Z1401 27),Z6767,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2444,(R (R Z7268 u52 52) u116 116),Z2444,Z2444⟩,Z3293⟩,⟨⟨(R u14 Z780 14),Z5750,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u27 Z1560 27),Z6901,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2776 u38 38),(R (R Z7430 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3563⟩,⟨⟨Z1029,(R Z6110 u71 71),Z1029,Z1029⟩,⟨(R u101 Z1903 101),(R (R Z7023 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2911 u116 116),Z7658,(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4270,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1103 21),Z6222,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z7047 u71 71),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),(R (R Z7701 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u72 (R Z400 u71 71) 72),Z5010,(R u72 (R Z400 u71 71) 72),(R u72 (R Z400 u71 71) 72)⟩,⟨(R u72 Z1246 72),Z6668,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u14 Z2339 14),Z7176,(R u14 Z2339 14),(R u14 Z2339 14)⟩,Z3208⟩,⟨⟨(R Z668 u78 78),Z5479,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1496,Z6803,Z1496,Z1496⟩,⟨Z2481,(R (R Z7303 u52 52) u116 116),Z2481,Z2481⟩,Z3319⟩,⟨⟨(R u65 Z866 65),Z5871,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1625,(R (R Z6928 u52 52) u116 116),Z1625,Z1625⟩,⟨Z2815,Z7476,Z2815,Z2815⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4486,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1136,Z6304,Z1136,Z1136⟩,⟨(R u98 Z2161 98),(R Z7067 u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7775,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z488,Z5228,Z488,Z488⟩,⟨Z1347,Z6723,Z1347,Z1347⟩,⟨Z2401,Z7199,Z2401,Z2401⟩,Z3259⟩,⟨⟨(R u14 Z685 14),Z5535,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨Z1513,Z6855,Z1513,Z1513⟩,⟨(R u98 Z2573 98),Z7362,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3386⟩,⟨⟨Z925,Z6022,Z925,Z925⟩,⟨Z1657,(R (R Z6955 u52 52) u116 116),Z1657,Z1657⟩,⟨Z2856,Z7520,Z2856,Z2856⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,(R (R Z6388 u52 52) u116 116),Z1158,Z1158⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z7110 u71 71),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z3138 121),(R (R Z7804 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z548 91),Z5356,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1388 91),Z6750,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,(R (R Z7244 u52 52) u116 116),Z2432,Z2432⟩,Z3276⟩,⟨⟨Z754,Z5659,Z754,Z754⟩,⟨Z1539,Z6881,Z1539,Z1539⟩,⟨(R u37 Z2703 37),(R (R Z7392 u52 52) u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3510⟩,⟨⟨(R u91 Z977 91),Z6078,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z7003,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2889,Z7558,Z2889,Z2889⟩,Z3880⟩⟩,⟨⟨⟨Z317,Z4945,Z317,Z317⟩,⟨(R Z1222 u8 8),(R (R Z6585 u52 52) u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2246 44),(R Z7146 u71 71),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3192,(R (R Z7837 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z603,Z5427,Z603,Z603⟩,⟨(R u91 Z1423 91),Z6774,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2448 44),Z7280,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3297⟩,⟨⟨Z787,Z5793,Z787,Z787⟩,⟨(R u91 Z1580 91),Z6908,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2780,Z7438,Z2780,Z2780⟩,Z3575⟩,⟨⟨(R Z1038 u116 116),(R Z6146 u71 71),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1960 37),(R (R Z7027 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),Z7673,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4198,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z6162 u71 71),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R (R Z7033 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),(R (R Z7678 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4963,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1231,Z6596,Z1231,Z1231⟩,⟨(R u101 Z2304 101),(R (R (R Z7159 u52 52) u71 71) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3197,(R (R Z7844 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R Z615 u108 108),Z5439,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1428 91),Z6784,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2454 44),Z7286,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3305⟩,⟨⟨(R u72 Z808 72),Z5832,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u91 Z1591 91),Z6914,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2790,Z7455,Z2790,Z2790⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z6250,Z1108,Z1108⟩,⟨(R u121 Z2096 121),(R Z7052 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2978 121),Z7720,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u72 Z405 72),Z5032,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6693 u52 52) u116 116),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2356,Z7183,Z2356,Z2356⟩,Z3219⟩,⟨⟨(R u14 Z674 14),Z5503,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1502,(R (R Z6825 u52 52) u116 116),Z1502,Z1502⟩,⟨(R Z2486 u108 108),Z7334,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3352⟩,⟨⟨Z896,Z5964,Z896,Z896⟩,⟨Z1642,Z6935,Z1642,Z1642⟩,⟨Z2833,(R (R Z7484 u52 52) u116 116),Z2833,Z2833⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1141,Z6326,Z1141,Z1141⟩,⟨(R u44 Z2175 44),(R Z7076 u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z3100 u116 116),Z7786,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z506 u78 78),Z5313,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1358,Z6730,Z1358,Z1358⟩,⟨Z2411,(R (R Z7211 u52 52) u116 116),Z2411,Z2411⟩,Z3265⟩,⟨⟨(R u14 Z690 14),Z5578,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1518,Z6861,Z1518,Z1518⟩,⟨(R u98 Z2586 98),Z7372,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3443⟩,⟨⟨Z932,Z6038,Z932,Z932⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6976,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2862,Z7537,Z2862,Z2862⟩,Z3825⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4722,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z6478 u52 52) u116 116),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2233 44),(R Z7119 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3150 121),Z7809,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z560,Z5387,Z560,Z560⟩,⟨(R u91 Z1393 91),Z6758,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2437,Z7260,Z2437,Z2437⟩,Z3281⟩,⟨⟨(R Z771 u71 71),Z5734,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1549 u78 78),(R Z6890 u71 71),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u101 Z2734 101),Z7405,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3522⟩,⟨⟨(R Z1013 u52 52),(R (R Z6088 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1885 37),Z7008,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2900,(R (R Z7639 u52 52) u116 116),Z2900,Z2900⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4226,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1096 21),Z6174,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1986 101),(R Z7037 u71 71),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2942 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u72 Z393 72),Z4968,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u72 Z1239 72),Z6612,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u101 Z2313 101),(R (R (R Z7163 u52 52) u71 71) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3201,(R (R Z7850 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u14 Z621 14),Z5452,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u21 Z1455 21),(R (R Z6789 u52 52) u116 116),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2465,Z7290,Z2465,Z2465⟩,Z3309⟩,⟨⟨(R u72 Z812 72),Z5848,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u91 Z1598 91),Z6918,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2800 u102 102),Z7459,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4374,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1112,Z6274,Z1112,Z1112⟩,⟨(R u121 Z2109 121),(R Z7059 u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2982 121),(R (R Z7728 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z441 65),Z5039,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R Z6713 u71 71),Z1307,Z1307⟩,⟨(R (R Z2377 u78 78) u102 102),Z7190,(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,Z3239⟩,⟨⟨(R u14 Z678 14),Z5509,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u14 Z1506 14),(R (R Z6835 u52 52) u116 116),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u121 Z2519 121),(R (R Z7339 u52 52) u116 116),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3375⟩,⟨⟨Z908,Z5986,Z908,Z908⟩,⟨Z1647,Z6941,Z1647,Z1647⟩,⟨Z2841,Z7506,Z2841,Z2841⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4622,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u85 85),(R (R Z6336 u52 52) u116 116),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2219 u108 108),(R Z7080 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3106 57),Z7790,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z510 u78 78),Z5333,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1380 91),(R Z6739 u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2417,Z7232,Z2417,Z2417⟩,Z3269⟩,⟨⟨Z726,Z5587,Z726,Z726⟩,⟨Z1527,Z6872,Z1527,Z1527⟩,⟨(R Z2618 u52 52),(R (R Z7384 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3472⟩,⟨⟨Z936,Z6056,Z936,Z936⟩,⟨Z1765,Z6981,Z1765,Z1765⟩,⟨Z2869,Z7543,Z2869,Z2869⟩,Z3860⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4923,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1202,Z6500,Z1202,Z1202⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z7137 u71 71),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨Z3173,(R (R Z7813 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u44 Z580 44),Z5400,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u27 Z1398 27),Z6762,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2441 44),Z7264,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3290⟩,⟨⟨(R Z776 u71 71),Z5747,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1553,(R (R (R Z6897 u52 52) u71 71) u116 116),Z1553,Z1553⟩,⟨Z2753,Z7426,Z2753,Z2753⟩,Z3546⟩,⟨⟨Z1021,Z6096,Z1021,Z1021⟩,⟨(R u101 Z1897 101),Z7014,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2908 u116 116),Z7654,(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4250,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1100 21),Z6200,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1998 101),(R Z7042 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2947 57),Z7697,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u72 Z397 72),Z4976,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u72 Z1243 72),(R (R Z6658 u52 52) u116 116),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u101 Z2322 101),(R (R (R Z7169 u52 52) u71 71) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3205⟩,⟨⟨Z656,Z5461,Z656,Z656⟩,⟨Z1483,Z6800,Z1483,Z1483⟩,⟨Z2475,Z7298,Z2475,Z2475⟩,Z3314⟩,⟨⟨(R Z826 u78 78),Z5852,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1621,Z6924,Z1621,Z1621⟩,⟨(R Z2805 u102 102),(R (R Z7464 u52 52) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4410,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,Z6286,Z1133,Z1133⟩,⟨Z2150,(R (R (R Z7064 u52 52) u71 71) u116 116),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7772 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z459,Z5053,Z459,Z459⟩,⟨Z1330,Z6717,Z1330,Z1330⟩,⟨Z2382,Z7196,Z2382,Z2382⟩,Z3251⟩,⟨⟨(R u14 Z682 14),Z5521,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u14 Z1510 14),(R (R Z6852 u52 52) u116 116),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u121 Z2532 121),Z7347,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3382⟩,⟨⟨Z916,Z6006,Z916,Z916⟩,⟨Z1654,Z6948,Z1654,Z1654⟩,⟨Z2853,Z7516,Z2853,Z2853⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1150 21),Z6368,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R Z7089 u71 71),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u121 Z3132 121),Z7794,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z541 91),Z5341,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1384 91),(R Z6745 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,Z7237,Z2429,Z2429⟩,Z3273⟩,⟨⟨Z739,Z5606,Z739,Z739⟩,⟨Z1533,(R (R Z6878 u52 52) u116 116),Z1533,Z1533⟩,⟨(R Z2642 u116 116),(R (R Z7388 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3496⟩,⟨⟨(R u91 Z964 91),Z6066,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6989,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2879,Z7554,Z2879,Z2879⟩,Z3874⟩⟩,⟨⟨⟨Z247,Z4933,Z247,Z247⟩,⟨Z1214,Z6578,Z1214,Z1214⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z7142 u71 71),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z3186,(R (R Z7833 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z593,Z5413,Z593,Z593⟩,⟨(R u27 Z1404 27),Z6768,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,Z7269,Z2445,Z2445⟩,Z3294⟩,⟨⟨(R u14 Z781 14),Z5751,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u27 Z1565 27),Z6902,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2777 u38 38),Z7432,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3564⟩,⟨⟨Z1032,(R Z6134 u71 71),Z1032,Z1032⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z7024,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u121 Z2930 121),Z7661,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4286,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1104 21),Z6224,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u72 Z2046 72),(R Z7048 u71 71),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u121 Z2974 121),Z7702,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 (R Z401 u71 71) 72),Z5021,(R u72 (R Z401 u71 71) 72),(R u72 (R Z401 u71 71) 72)⟩,⟨Z1249,(R (R Z6674 u52 52) u116 116),Z1249,Z1249⟩,⟨(R u14 Z2342 14),Z7177,(R u14 Z2342 14),(R u14 Z2342 14)⟩,Z3209⟩,⟨⟨(R Z669 u78 78),Z5490,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1498 u85 85),Z6804,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2482 u108 108),Z7312,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3321⟩,⟨⟨(R u65 Z872 65),Z5872,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1626,Z6929,Z1626,Z1626⟩,⟨Z2821,Z7477,Z2821,Z2821⟩,Z3742⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4522,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1137,Z6308,Z1137,Z1137⟩,⟨Z2162,(R Z7070 u71 71),Z2162,Z2162⟩,⟨Z3052,Z7782,Z3052,Z3052⟩⟩,⟨⟨Z489,Z5285,Z489,Z489⟩,⟨Z1350,Z6725,Z1350,Z1350⟩,⟨Z2404,Z7200,Z2404,Z2404⟩,Z3260⟩,⟨⟨(R u14 Z686 14),Z5538,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u14 Z1514 14),Z6857,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2574,Z7364,Z2574,Z2574⟩,Z3388⟩,⟨⟨Z926,Z6024,Z926,Z926⟩,⟨Z1658,Z6956,Z1658,Z1658⟩,⟨Z2857,Z7533,Z2857,Z2857⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1160 21),Z6390,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u44 Z2229 44),(R Z7112 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3142 121),Z7805,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z554 91),Z5366,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),Z6752,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,Z7245,Z2433,Z2433⟩,Z3277⟩,⟨⟨Z757,Z5661,Z757,Z757⟩,⟨Z1541,Z6883,Z1541,Z1541⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7393 u52 52) u116 116),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3512⟩,⟨⟨(R u91 Z980 91),Z6080,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z7004,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2893,(R (R Z7561 u52 52) u116 116),Z2893,Z2893⟩,Z3881⟩⟩,⟨⟨⟨Z320,Z4951,Z320,Z320⟩,⟨(R Z1224 u8 8),(R (R Z6586 u52 52) u116 116),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2276,(R Z7147 u71 71),Z2276,Z2276⟩,⟨Z3193,(R (R Z7838 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z605,Z5428,Z605,Z605⟩,⟨(R u91 Z1424 91),(R (R Z6775 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,Z7281,Z2449,Z2449⟩,Z3298⟩,⟨⟨(R u14 Z789 14),Z5799,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u91 Z1584 91),Z6909,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2781,(R (R Z7440 u52 52) u116 116),Z2781,Z2781⟩,Z3577⟩,⟨⟨(R Z1040 u116 116),(R Z6150 u71 71),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1961 37),Z7028,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),(R (R Z7674 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z6164 u71 71),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z7034,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z7680,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z390 72),Z4964,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1234,Z6606,Z1234,Z1234⟩,⟨(R u101 Z2307 101),(R Z7160 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3198,(R (R Z7845 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z616 u108 108),Z5441,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1429 91),Z6785,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,(R (R Z7287 u52 52) u116 116),Z2455,Z2455⟩,Z3306⟩,⟨⟨Z809,Z5833,Z809,Z809⟩,⟨(R u91 Z1592 91),Z6915,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2792,Z7456,Z2792,Z2792⟩,Z3614⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4342,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1109,Z6258,Z1109,Z1109⟩,⟨(R u121 Z2100 121),(R Z7054 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2979 121),Z7721,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z411 1),Z5033,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6694 u52 52) u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,(R (R Z7184 u52 52) u116 116),Z2358,Z2358⟩,Z3221⟩,⟨⟨(R u14 Z675 14),Z5504,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u14 Z1503 14),Z6827,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2487 u108 108),Z7335,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3353⟩,⟨⟨Z898,Z5966,Z898,Z898⟩,⟨Z1643,Z6937,Z1643,Z1643⟩,⟨Z2834,(R (R Z7485 u52 52) u116 116),Z2834,Z2834⟩,Z3750⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4550,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1142 u85 85),Z6328,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2207,(R Z7077 u71 71),Z2207,Z2207⟩,⟨(R Z3101 u108 108),(R (R Z7787 u52 52) u116 116),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z507 u78 78),Z5327,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1377 27),(R Z6733 u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,Z7212,Z2414,Z2414⟩,Z3266⟩,⟨⟨(R u14 Z691 14),Z5579,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u14 Z1519 14),Z6862,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u98 Z2587 98),(R (R Z7373 u52 52) u116 116),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3456⟩,⟨⟨Z933,Z6042,Z933,Z933⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z6978 u52 52) u116 116),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2863,Z7540,Z2863,Z2863⟩,Z3830⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4726,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1199 u71 71),(R (R Z6480 u52 52) u116 116),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z7122 u71 71),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z3155,Z7810,Z3155,Z3155⟩⟩,⟨⟨Z565,Z5390,Z565,Z565⟩,⟨(R u27 Z1395 27),Z6759,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2438,(R (R Z7261 u52 52) u116 116),Z2438,Z2438⟩,Z3282⟩,⟨⟨(R Z772 u71 71),Z5735,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R Z1550 u78 78),(R Z6892 u71 71),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u101 Z2738 101),(R (R Z7407 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3524⟩,⟨⟨(R Z1014 u52 52),Z6090,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7010,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2901,Z7640,Z2901,Z2901⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4238,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1097 21),Z6178,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1987 101),(R Z7038 u71 71),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2943 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u72 Z394 72),Z4971,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1240,(R (R Z6614 u52 52) u116 116),Z1240,Z1240⟩,⟨(R u101 Z2316 101),(R Z7165 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3202,(R (R Z7851 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨(R u14 Z622 14),Z5455,(R u14 Z622 14),(R u14 Z622 14)⟩,⟨Z1470,Z6790,Z1470,Z1470⟩,⟨Z2469,Z7292,Z2469,Z2469⟩,Z3311⟩,⟨⟨(R u72 Z820 72),Z5849,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1603,Z6920,Z1603,Z1603⟩,⟨(R Z2802 u102 102),Z7460,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4386,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,(R (R Z6278 u52 52) u116 116),Z1113,Z1113⟩,⟨(R Z2112 u97 97),(R Z7060 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7729 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5040,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1324,Z6714,Z1324,Z1324⟩,⟨(R (R Z2379 u78 78) u102 102),Z7191,(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,Z3240⟩,⟨⟨(R u14 Z679 14),Z5510,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1507,Z6837,Z1507,Z1507⟩,⟨(R u121 Z2523 121),Z7340,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3376⟩,⟨⟨Z911,Z5998,Z911,Z911⟩,⟨Z1648,(R (R Z6942 u52 52) u116 116),Z1648,Z1648⟩,⟨Z2843,(R (R Z7508 u52 52) u116 116),Z2843,Z2843⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4638,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1146 u85 85),Z6338,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2220 u108 108),(R Z7083 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3112 57),(R (R Z7791 u52 52) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z511 u78 78),Z5336,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1381 91),(R Z6740 u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2418,Z7233,Z2418,Z2418⟩,Z3270⟩,⟨⟨Z728,Z5594,Z728,Z728⟩,⟨Z1528,(R (R Z6874 u52 52) u116 116),Z1528,Z1528⟩,⟨(R Z2619 u52 52),Z7385,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3488⟩,⟨⟨(R u27 Z941 27),Z6058,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,Z6983,Z1811,Z1811⟩,⟨Z2873,Z7544,Z2873,Z2873⟩,Z3861⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4926,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1205,Z6512,Z1205,Z1205⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z7139 u71 71),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨Z3174,(R (R Z7814 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨(R u44 Z583 44),Z5401,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1399 27),Z6763,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2442 44),Z7266,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3291⟩,⟨⟨Z777,Z5748,Z777,Z777⟩,⟨(R u27 Z1554 27),(R Z6898 u71 71),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2764,Z7428,Z2764,Z2764⟩,Z3550⟩,⟨⟨Z1026,Z6098,Z1026,Z1026⟩,⟨(R u101 Z1901 101),Z7015,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2909,(R (R Z7656 u52 52) u116 116),Z2909,Z2909⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4254,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1101 21),Z6202,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2009 u71 71),(R Z7044 u71 71),(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨(R u57 Z2950 57),Z7699,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u72 Z398 72),Z4984,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u72 Z1244 72),Z6664,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2325,(R Z7170 u71 71),Z2325,Z2325⟩,Z3206⟩,⟨⟨(R Z665 u78 78),Z5462,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1494 u85 85),Z6801,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2476,Z7299,Z2476,Z2476⟩,Z3315⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5869,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1622,Z6926,Z1622,Z1622⟩,⟨Z2806,Z7474,Z2806,Z2806⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4442,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1134,Z6294,Z1134,Z1134⟩,⟨(R u98 Z2152 98),(R Z7065 u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7773,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z462,Z5214,Z462,Z462⟩,⟨Z1344,Z6720,Z1344,Z1344⟩,⟨Z2389,Z7197,Z2389,Z2389⟩,Z3257⟩,⟨⟨(R u14 Z683 14),Z5529,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨Z1511,Z6853,Z1511,Z1511⟩,⟨(R Z2537 u97 97),(R (R Z7349 u52 52) u116 116),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3384⟩,⟨⟨Z922,(R (R Z6014 u52 52) u116 116),Z922,Z922⟩,⟨Z1655,Z6950,Z1655,Z1655⟩,⟨Z2854,(R (R Z7518 u52 52) u116 116),Z2854,Z2854⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4659,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1151 21),Z6370,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2226 44),(R (R (R Z7091 u52 52) u71 71) u116 116),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z3136 121),Z7795,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z544 91),Z5345,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1385 91),(R Z6746 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,Z7239,Z2430,Z2430⟩,Z3274⟩,⟨⟨Z751,Z5634,Z751,Z751⟩,⟨Z1535,(R (R Z6879 u52 52) u116 116),Z1535,Z1535⟩,⟨(R Z2644 u116 116),Z7389,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3508⟩,⟨⟨(R u91 Z970 91),Z6068,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6990,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2887,Z7555,Z2887,Z2887⟩,Z3875⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4934,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1216,Z6580,Z1216,Z1216⟩,⟨(R u44 Z2242 44),(R Z7143 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3187,Z7835,Z3187,Z3187⟩⟩,⟨⟨Z596,Z5420,Z596,Z596⟩,⟨(R u91 Z1421 91),Z6771,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2446 44),Z7270,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3295⟩,⟨⟨Z783,Z5752,Z783,Z783⟩,⟨(R u27 Z1570 27),Z6905,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2778 u38 38),Z7433,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3568⟩,⟨⟨Z1036,(R Z6136 u71 71),Z1036,Z1036⟩,⟨Z1958,Z7025,Z1958,Z1958⟩,⟨(R u121 Z2931 121),Z7662,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1105 21),Z6230,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u72 Z2057 72),(R (R (R Z7049 u52 52) u71 71) u116 116),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u121 Z2975 121),Z7703,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u72 (R Z402 u71 71) 72),Z5022,(R u72 (R Z402 u71 71) 72),(R u72 (R Z402 u71 71) 72)⟩,⟨Z1254,Z6678,Z1254,Z1254⟩,⟨(R u14 Z2345 14),Z7179,(R u14 Z2345 14),(R u14 Z2345 14)⟩,Z3210⟩,⟨⟨Z670,Z5491,Z670,Z670⟩,⟨(R Z1499 u85 85),Z6805,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2483 u108 108),Z7314,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3326⟩,⟨⟨(R Z878 u85 85),Z5954,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1628,Z6930,Z1628,Z1628⟩,⟨Z2827,(R (R Z7479 u52 52) u116 116),Z2827,Z2827⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4526,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z6314,Z1138,Z1138⟩,⟨(R u98 Z2163 98),(R Z7071 u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u44 Z3064 44),(R (R Z7783 u52 52) u116 116),(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z495,Z5288,Z495,Z495⟩,⟨Z1355,Z6726,Z1355,Z1355⟩,⟨Z2406,Z7203,Z2406,Z2406⟩,Z3262⟩,⟨⟨(R u14 Z687 14),Z5540,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨Z1515,Z6858,Z1515,Z1515⟩,⟨(R u98 Z2577 98),(R (R Z7366 u52 52) u116 116),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3390⟩,⟨⟨Z927,Z6026,Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6957,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2858,Z7534,Z2858,Z2858⟩,Z3818⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4710,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 Z1164 21),Z6458,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2230 44),(R Z7113 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3143 121),Z7806,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z555 91),Z5369,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),Z6753,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,Z7246,Z2434,Z2434⟩,Z3278⟩,⟨⟨Z760,Z5689,Z760,Z760⟩,⟨Z1544,(R Z6885 u71 71),Z1544,Z1544⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7394 u52 52) u116 116),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3517⟩,⟨⟨(R u91 Z982 91),Z6082,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z7005 u52 52) u116 116),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2894,(R (R Z7562 u52 52) u116 116),Z2894,Z2894⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z4952,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1225 u8 8),(R (R Z6587 u52 52) u116 116),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2278 37),(R (R (R Z7148 u52 52) u71 71) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3194,(R (R Z7839 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z608,Z5430,Z608,Z608⟩,⟨(R u91 Z1425 91),Z6777,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2450,Z7282,Z2450,Z2450⟩,Z3299⟩,⟨⟨(R u14 Z793 14),Z5813,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u91 Z1585 91),Z6911,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2783,Z7441,Z2783,Z2783⟩,Z3589⟩,⟨⟨(R Z1041 u116 116),(R (R (R Z6154 u52 52) u71 71) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1962 37),Z7029,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),Z7675,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4210,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z6166 u71 71),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z7035,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z7681,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z391 72),Z4965,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1235 72),Z6608,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u101 Z2310 101),(R Z7161 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3199,Z7846,Z3199,Z3199⟩⟩,⟨⟨(R Z617 u108 108),Z5443,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1430 91),Z6787,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2463,(R (R Z7288 u52 52) u116 116),Z2463,Z2463⟩,Z3307⟩,⟨⟨Z810,Z5843,Z810,Z810⟩,⟨(R u91 Z1596 91),Z6916,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2794,(R (R Z7457 u52 52) u116 116),Z2794,Z2794⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z4354,Z35,Z35⟩,⟨Z1110,Z6262,Z1110,Z1110⟩,⟨(R u121 Z2102 121),(R Z7056 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2980 121),(R (R Z7723 u52 52) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z434 65),Z5036,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6696 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2367,Z7185,Z2367,Z2367⟩,Z3233⟩,⟨⟨(R u14 Z676 14),Z5505,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1504,Z6830,Z1504,Z1504⟩,⟨(R u57 Z2490 57),Z7337,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨Z904,Z5972,Z904,Z904⟩,⟨Z1644,Z6938,Z1644,Z1644⟩,⟨Z2837,Z7503,Z2837,Z2837⟩,Z3752⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4594,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1143 u85 85),Z6332,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2214,(R (R (R Z7078 u52 52) u71 71) u116 116),Z2214,Z2214⟩,⟨(R (R Z3102 u108 108) u116 116),Z7788,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z508 u78 78),Z5328,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1378 91),(R Z6734 u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,Z7229,Z2415,Z2415⟩,Z3267⟩,⟨⟨(R u14 Z694 14),Z5582,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u14 Z1520 14),Z6869,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2589 u116 116),Z7374,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3469⟩,⟨⟨Z934,Z6044,Z934,Z934⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6979,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2867,Z7541,Z2867,Z2867⟩,Z3854⟩⟩,⟨⟨⟨Z175,Z4730,Z175,Z175⟩,⟨(R (R Z1200 u71 71) u85 85),Z6492,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2235 44),(R (R (R Z7124 u52 52) u71 71) u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3158,Z7811,Z3158,Z3158⟩⟩,⟨⟨Z576,Z5394,Z576,Z576⟩,⟨(R u27 Z1396 27),(R (R Z6760 u52 52) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2439,Z7262,Z2439,Z2439⟩,Z3283⟩,⟨⟨(R Z774 u71 71),Z5736,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1551 u78 78),(R Z6893 u71 71),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u101 Z2740 101),Z7408,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3525⟩,⟨⟨Z1016,Z6092,Z1016,Z1016⟩,⟨(R u101 Z1895 101),Z7011,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2905,Z7642,Z2905,Z2905⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4242,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1098 21),Z6188,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1995 101),(R Z7039 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2944 121),Z7685,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u72 Z395 72),Z4972,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u72 Z1241 72),(R (R Z6616 u52 52) u116 116),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u101 Z2317 101),(R (R (R Z7167 u52 52) u71 71) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3203⟩,⟨⟨(R u14 Z628 14),Z5456,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨Z1476,Z6795,Z1476,Z1476⟩,⟨Z2470,Z7293,Z2470,Z2470⟩,Z3312⟩,⟨⟨(R u72 Z821 72),Z5850,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1606,Z6921,Z1606,Z1606⟩,⟨(R Z2803 u102 102),Z7462,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4394,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R (R Z6280 u52 52) u116 116),Z1114,Z1114⟩,⟨Z2117,(R Z7062 u71 71),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7770,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),Z5051,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1328,Z6715,Z1328,Z1328⟩,⟨(R (R Z2380 u78 78) u102 102),Z7193,(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,Z3245⟩,⟨⟨(R u14 Z680 14),Z5518,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u14 Z1508 14),Z6848,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u121 Z2525 121),Z7342,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3378⟩,⟨⟨Z913,Z6000,Z913,Z913⟩,⟨Z1651,Z6943,Z1651,Z1651⟩,⟨Z2845,Z7509,Z2845,Z2845⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4642,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1147,Z6340,Z1147,Z1147⟩,⟨(R Z2221 u108 108),(R Z7084 u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z3117 57),(R (R Z7792 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z512,Z5337,Z512,Z512⟩,⟨(R u91 Z1382 91),(R Z6742 u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2420,(R (R Z7234 u52 52) u116 116),Z2420,Z2420⟩,Z3271⟩,⟨⟨Z732,Z5596,Z732,Z732⟩,⟨Z1530,Z6875,Z1530,Z1530⟩,⟨Z2632,Z7386,Z2632,Z2632⟩,Z3491⟩,⟨⟨(R u27 Z945 27),Z6060,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6986,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2874,Z7552,Z2874,Z2874⟩,Z3866⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4928,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1208,(R (R Z6518 u52 52) u116 116),Z1208,Z1208⟩,⟨(R u44 Z2239 44),(R Z7140 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3178,Z7815,Z3178,Z3178⟩⟩,⟨⟨Z586,Z5402,Z586,Z586⟩,⟨(R u27 Z1400 27),Z6764,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2443,Z7267,Z2443,Z2443⟩,Z3292⟩,⟨⟨(R u14 Z778 14),Z5749,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u27 Z1558 27),(R Z6900 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2774 u38 38),Z7429,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3551⟩,⟨⟨Z1027,(R Z6102 u71 71),Z1027,Z1027⟩,⟨(R u101 Z1902 101),Z7022,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2910 u116 116),Z7657,(R Z2910 u116 116),(R Z2910 u116 116)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1102 21),(R (R Z6218 u52 52) u116 116),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2011,(R Z7045 u71 71),Z2011,Z2011⟩,⟨(R u57 Z2953 57),Z7700,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u72 Z399 72),Z5005,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1245,Z6666,Z1245,Z1245⟩,⟨Z2329,Z7173,Z2329,Z2329⟩,Z3207⟩,⟨⟨(R Z666 u78 78),Z5474,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1495 u85 85),(R (R Z6802 u52 52) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2477,Z7301,Z2477,Z2477⟩,Z3316⟩,⟨⟨(R u65 Z859 65),Z5870,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1624,Z6927,Z1624,Z1624⟩,⟨Z2810,(R (R Z7475 u52 52) u116 116),Z2810,Z2810⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4470,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1135,Z6302,Z1135,Z1135⟩,⟨(R u98 Z2160 98),(R Z7066 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7774,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u14 Z471 14),Z5215,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1345,Z6722,Z1345,Z1345⟩,⟨Z2398,(R (R Z7198 u52 52) u116 116),Z2398,Z2398⟩,Z3258⟩,⟨⟨(R u14 Z684 14),Z5530,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u14 Z1512 14),Z6854,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2541,Z7351,Z2541,Z2541⟩,Z3385⟩,⟨⟨Z924,(R (R Z6016 u52 52) u116 116),Z924,Z924⟩,⟨Z1656,Z6951,Z1656,Z1656⟩,⟨Z2855,Z7519,Z2855,Z2855⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4662,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1152 21),(R (R Z6386 u52 52) u116 116),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2227 44),(R Z7109 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z3137 121),Z7803,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z546 91),Z5352,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1387 91),Z6749,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,Z7242,Z2431,Z2431⟩,Z3275⟩,⟨⟨Z753,Z5648,Z753,Z753⟩,⟨Z1537,(R (R Z6880 u52 52) u116 116),Z1537,Z1537⟩,⟨Z2700,Z7390,Z2700,Z2700⟩,Z3509⟩,⟨⟨(R u91 Z971 91),Z6070,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1817 u97 97),Z7001,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2888,(R (R Z7557 u52 52) u116 116),Z2888,Z2888⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),Z4938,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1219,Z6582,Z1219,Z1219⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z7144 u71 71),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3188,Z7836,Z3188,Z3188⟩⟩,⟨⟨Z602,Z5424,Z602,Z602⟩,⟨(R u91 Z1422 91),Z6773,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2447 44),(R (R Z7279 u52 52) u116 116),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3296⟩,⟨⟨Z784,Z5789,Z784,Z784⟩,⟨(R u27 Z1572 27),Z6906,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2779 u38 38),Z7435,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3572⟩,⟨⟨(R Z1037 u116 116),(R Z6138 u71 71),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1959 37),Z7026,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),(R (R Z7663 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4314,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1106,Z6234,Z1106,Z1106⟩,⟨(R (R Z2058 u100 100) u102 102),(R Z7050 u71 71),(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨(R u121 Z2976 121),(R (R Z7708 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u72 (R Z403 u71 71) 72),Z5026,(R u72 (R Z403 u71 71) 72),(R u72 (R Z403 u71 71) 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6690 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u14 Z2348 14),Z7180,(R u14 Z2348 14),(R u14 Z2348 14)⟩,Z3211⟩,⟨⟨(R u14 Z672 14),Z5492,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1500,Z6821,Z1500,Z1500⟩,⟨(R Z2484 u108 108),(R (R Z7316 u52 52) u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3341⟩,⟨⟨Z883,Z5956,Z883,Z883⟩,⟨Z1629,Z6931,Z1629,Z1629⟩,⟨Z2829,Z7482,Z2829,Z2829⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4538,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z6318,Z1139,Z1139⟩,⟨(R Z2166 u108 108),(R Z7073 u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z3074 u52 52),Z7784,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z500,Z5294,Z500,Z500⟩,⟨Z1356,(R (R Z6727 u52 52) u116 116),Z1356,Z1356⟩,⟨Z2407,Z7206,Z2407,Z2407⟩,Z3263⟩,⟨⟨(R u14 Z688 14),Z5562,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u14 Z1516 14),(R (R Z6859 u52 52) u116 116),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u98 Z2584 98),Z7367,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3432⟩,⟨⟨Z930,(R Z6030 u71 71),Z930,Z930⟩,⟨(R u98 Z1758 98),Z6958,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2859,(R (R Z7535 u52 52) u116 116),Z2859,Z2859⟩,Z3823⟩⟩,⟨⟨⟨Z141,Z4714,Z141,Z141⟩,⟨(R (R Z1195 u71 71) u85 85),Z6460,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R (R Z7114 u52 52) u71 71) u116 116),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z3144 121),Z7807,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z557 91),Z5382,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),Z6755,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,Z7257,Z2435,Z2435⟩,Z3279⟩,⟨⟨Z763,Z5703,Z763,Z763⟩,⟨(R Z1547 u78 78),(R Z6886 u71 71),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u101 Z2729 101),Z7395,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3519⟩,⟨⟨Z989,(R (R Z6085 u52 52) u116 116),Z989,Z989⟩,⟨(R u37 Z1879 37),Z7006,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2895,(R (R Z7563 u52 52) u116 116),Z2895,Z2895⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4955,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1227 u8 8),(R (R Z6588 u52 52) u116 116),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2285 37),(R Z7149 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3195,Z7841,Z3195,Z3195⟩⟩,⟨⟨(R Z613 u108 108),Z5431,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1426 91),Z6778,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2452 44),(R (R Z7283 u52 52) u116 116),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3301⟩,⟨⟨Z796,Z5819,Z796,Z796⟩,⟨(R u91 Z1586 91),Z6912,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2786,Z7442,Z2786,Z2786⟩,Z3595⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z6156 u52 52) u71 71) u116 116),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1969 37),(R (R Z7031 u52 52) u116 116),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2936 121),Z7676,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29611 ok29611)
