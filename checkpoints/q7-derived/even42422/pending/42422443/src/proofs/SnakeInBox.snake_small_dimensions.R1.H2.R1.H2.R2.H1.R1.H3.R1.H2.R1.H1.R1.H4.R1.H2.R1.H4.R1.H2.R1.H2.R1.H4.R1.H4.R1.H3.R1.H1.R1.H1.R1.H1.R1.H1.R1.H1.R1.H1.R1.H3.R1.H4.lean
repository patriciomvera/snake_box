import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 8191075032088930599054) (lf 9150611973642008690728) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115288670369) (lf 103365099356196) (lf 106115288670369) (lf 106115288670369)) (lf 1957999)) (node (node (lf 9740061028098481635332) (lf 1035935127954047016) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15503532199) (lf 87970325725196) (lf 15503532199) (lf 15503532199)) (node (lf 7449731087) (lf 120959433146436) (lf 7449731087) (lf 7449731087)) (lf 16712106168)) (node (node (lf 117108525703317) (lf 139648580960286) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 122055320911886) (lf 11879702697) (lf 11879702697)) (lf 12839492374438441861204) (lf 70927023808577)) (node (node (lf 15944730714125) (lf 8412426949922274918424) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1261594) (lf 1548349) (lf 1548349)) (lf 1153045214564941984) (lf 3227941))) (node (node (node (lf 1597575) (lf 13087522846) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516225564) (lf 9150621013826612281444) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1613893) (lf 1605700) (lf 1613893) (lf 1613893)) (lf 7449976881)) (node (node (lf 122891) (lf 1144019867797536832) (lf 122891) (lf 122891)) (node (lf 101716705222821) (lf 8117360102938608271372) (lf 101716705222821) (lf 101716705222821)) (node (lf 1744981) (lf 122059750096976) (lf 1744981) (lf 1744981)) (lf 16846119099)) (node (node (lf 10268893319) (lf 116559910174766) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460757) (lf 90169885884436) (lf 134702859460757) (lf 134702859460757)) (lf 1135030266232520860) (lf 141304359002305)) (node (node (lf 88521223397525) (lf 900812294920142876) (lf 88521223397525) (lf 88521223397525)) (node (lf 139100906021021) (lf 129752707727386) (lf 139100906021021) (lf 139100906021021)) (lf 125909316706469) (lf 3375425))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453062808) (lf 8781541966586139164680) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 127008023044231) (lf 129757136912476) (lf 127008023044231) (lf 127008023044231)) (lf 2056437)) (node (node (lf 9961593105864873598986) (lf 1144040762276560998) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12684927117) (lf 8191345237617185357836) (lf 12684927117) (lf 12684927117)) (lf 1098995421161226388) (lf 141304224653501)) (node (node (lf 88520954912905) (lf 13423345728) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543157) (lf 8707655917696434176020) (lf 4362543157) (lf 4362543157)) (lf 122610245099679) (lf 3383707)) (node (node (lf 103914386137229) (lf 8412724189696705167388) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 129753110380576) (lf 4228243487) (lf 4228243487)) (lf 130857387704518) (lf 3195211))) (node (node (node (lf 1543626759) (lf 711654512359882780) (lf 1543626759) (lf 1543626759)) (node (lf 15369281699) (lf 7674512144379207122956) (lf 15369281699) (lf 15369281699)) (node (lf 647179) (lf 130853695766576) (lf 647179) (lf 647179)) (lf 16980582645)) (node (node (lf 945840594210685075) (lf 125354795368476) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 131403519221927) (lf 7231862345302922264590) (lf 131403519221927) (lf 131403519221927)) (lf 6376087579) (lf 141304358887615)) (node (node (lf 102815008792731) (lf 123159664394326) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 9445723839029763080212) (lf 12416524441) (lf 12416524441)) (lf 53332555735073) (lf 3326223)) (node (node (lf 88521357615255) (lf 7084387486198430908456) (lf 88521357615255) (lf 88521357615255)) (node (lf 35737953509409) (lf 122056528871456) (lf 35737953509409) (lf 35737953509409)) (lf 7449976939) (lf 3162463)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 8191210140077751713934) (lf 7822284277342989189172) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7121298999747529801888) (lf 122056797306916) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523735087)) (node (node (lf 110511187370119) (lf 1035935128759353396) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503581351) (lf 8117288045344570212364) (lf 15503581351) (lf 15503581351)) (node (lf 15034097864) (lf 140750642741316) (lf 15034097864) (lf 15034097864)) (lf 8389615723)) (node (node (lf 117110136348821) (lf 105564391079976) (lf 117110136348821) (lf 117110136348821)) (node (lf 105564995961000) (lf 7231817312605183361044) (lf 105564995961000) (lf 105564995961000)) (lf 12839492374438441811996) (lf 8658067577)) (node (node (lf 51129237069837) (lf 9150341748868272947224) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 96767358402586) (lf 33539064504349) (lf 33539064504349)) (lf 15369789603) (lf 3309873))) (node (node (node (lf 1335443) (lf 13087653934) (lf 1335443) (lf 1335443)) (node (lf 106113677910169) (lf 84671522357256) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377215173) (lf 1622086) (lf 125908377215173) (lf 125908377215173)) (lf 8657952849)) (node (node (lf 1269899) (lf 1008922874092453972) (lf 1269899) (lf 1269899)) (node (lf 6789194545579406164104) (lf 107761535320076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12544308438262509879316) (lf 122060555403356) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70926889361469)) (node (node (lf 10671546503) (lf 13423247412) (lf 10671546503) (lf 10671546503)) (node (lf 1098981675520925844) (lf 8781388850795878055956) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 69825498701911) (lf 141304224751841)) (node (node (lf 86322065875085) (lf 9150341751067296202780) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123837) (lf 6936714450018637217824) (lf 16980123837) (lf 16980123837)) (lf 134705543946405) (lf 3547567))) (node (node (node (lf 11074084997) (lf 15302418532) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 129751499767816) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 130856782774366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056403)) (node (node (lf 95667109314694) (lf 92369177608216) (lf 95667109314694) (lf 95667109314694)) (node (lf 103365905514636) (lf 9445804899425009385484) (lf 103365905514636) (lf 103365905514636)) (lf 122609976631495) (lf 9445872513900345131228)) (node (node (lf 6789122479188201341064) (lf 136352327729216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 107762072190996) (lf 4362543145) (lf 4362543145)) (lf 1008928926708973726) (lf 3326217)) (node (node (lf 6936696433977169445004) (lf 8486529180390187106332) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114341567) (lf 96767761055776) (lf 17114341567) (lf 17114341567)) (lf 1071983720075411622) (lf 3211601))) (node (node (node (lf 11208302727) (lf 109961632899100) (lf 11208302727) (lf 11208302727)) (node (lf 15369314469) (lf 8707529812508821061644) (lf 15369314469) (lf 15369314469)) (node (lf 1925315) (lf 8781641067768174051376) (lf 1925315) (lf 1925315)) (lf 16980549861)) (node (node (lf 46732801155093) (lf 139648446742556) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384938639) (lf 107761669537806) (lf 131403384938639) (lf 131403384938639)) (lf 14832853147) (lf 1153061709118554334)) (node (node (lf 102815008776339) (lf 139653010145376) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 6936696432321592819738) (lf 1531963) (lf 1531963)) (lf 123710025212113) (lf 3277077)) (node (node (lf 88521357582479) (lf 900825489865179176) (lf 88521357582479) (lf 88521357582479)) (node (lf 96718788228421268288176160) (lf 8707854082677108604960) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16846266603) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 53330676293663) (lf 9150611983537613340730) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933327044768) (lf 8707863092075386617892) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 140203773452463)) (node (node (lf 110512261243017) (lf 954870335869190202) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 90169349013516) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 120959567364166) (lf 5839167571) (lf 5839167571)) (lf 17114833147)) (node (node (lf 7822230218758660702340) (lf 125355600674856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716799950966136868) (lf 9445426601454356086804) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 139103053766869) (lf 8658067521)) (node (node (lf 51129505521685) (lf 9150611964845915668504) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311925) (lf 103364428267546) (lf 68723839311925) (lf 68723839311925)) (lf 8634112179769926238370) (lf 3522869))) (node (node (node (lf 872488965) (lf 13087752250) (lf 872488965) (lf 872488965)) (node (lf 123705863938201) (lf 96766150443016) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026930679425286276) (lf 130855843250256) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 892977)) (node (node (lf 147336437276682) (lf 1117015862219309152) (lf 147336437276682) (lf 147336437276682)) (node (lf 828759099802173576) (lf 9445624755439914237964) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 117112149942421) (lf 129757271130206) (lf 117112149942421) (lf 117112149942421)) (lf 141304224768237)) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (node (lf 1396149973103722518) (lf 114359142055956) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 105784551419033653416149022) (lf 1157564759124410592)) (node (node (lf 121506572230797) (lf 7084387479601361141788) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091037) (lf 8781388857392947822624) (lf 16980091037) (lf 16980091037)) (lf 1099004218327990436) (lf 3260741))) (node (node (node (lf 13221601413) (lf 16644595832) (lf 13221601413) (lf 13221601413)) (node (lf 10773132748219717271556) (lf 5903597691702104670220) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912455614601) (lf 8117450194722365145136) (lf 114912455614601) (lf 114912455614601)) (lf 8389599349)) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (node (lf 129754989887628) (lf 6936669404126758780942) (lf 129754989887628) (lf 129754989887628)) (lf 122060220809366) (lf 9335178535360133824700)) (node (node (lf 828750302635278472) (lf 15302459492) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639513) (lf 114359142055956) (lf 8120639513) (lf 8120639513)) (lf 1843297) (lf 3260685)) (node (node (lf 8117414155484147122316) (lf 9372062967922403770396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 8707709967489032486944) (lf 12819226783) (lf 12819226783)) (lf 991335) (lf 3359063))) (node (node (node (lf 13355835527) (lf 963877533110681628) (lf 13355835527) (lf 13355835527)) (node (lf 15369412773) (lf 84671790792716) (lf 15369412773) (lf 15369412773)) (node (lf 128657491771530) (lf 114361826410556) (lf 128657491771530) (lf 128657491771530)) (lf 16443547829)) (node (node (lf 83418980840616371454885892) (lf 102265185058846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1071953480082833550) (lf 7231916388498450808846) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14698569883) (lf 1148555359906676926)) (node (node (lf 8043618172539944263818) (lf 136354877866086) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559963) (lf 90170288537626) (lf 105016045559963) (lf 105016045559963)) (lf 123710025113761) (lf 3195163)) (node (node (lf 122608365609119) (lf 9150449844055423057960) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691323553) (lf 114360215797796) (lf 106115691323553) (lf 106115691323553)) (lf 1941613) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 10201686040) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 9298276011418640646208) (lf 53330676293657) (lf 53330676293657)) (node (lf 1614019) (lf 1441840) (lf 1614019) (lf 1614019)) (lf 139654017630382)) (node (node (lf 7379454317793297612932) (lf 1035935129564659776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288670217) (lf 1146892) (lf 3288670217) (lf 3288670217)) (node (lf 14698602707) (lf 140750776959046) (lf 14698602707) (lf 14698602707)) (lf 17114816747)) (node (node (lf 5838675991) (lf 139649252048936) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447573) (lf 87970862596116) (lf 103916265447573) (lf 103916265447573)) (lf 139103322218653) (lf 70926620958785)) (node (node (lf 33537050976269) (lf 8264852999531353325596) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107381) (lf 108861986488346) (lf 12685107381) (lf 12685107381)) (lf 6778560549) (lf 3359035))) (node (node (node (lf 1409392645) (lf 1638595) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821505688) (lf 96766150443016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12027736546106338197510) (lf 1933420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1056817)) (node (node (lf 1171471) (lf 1035953271707844708) (lf 1171471) (lf 1171471)) (node (lf 15906250917) (lf 122055186694156) (lf 15906250917) (lf 15906250917)) (node (lf 134704470204565) (lf 140753327095916) (lf 134704470204565) (lf 134704470204565)) (lf 141304224719085)) (node (node (lf 10330428896601853558792) (lf 125356808634426) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564839) (lf 140747421515796) (lf 1564839) (lf 1564839)) (lf 123710025195679) (lf 1157563659344150720)) (node (node (lf 121506840682645) (lf 1035937875927810076) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592287) (lf 114359947362336) (lf 4362592287) (lf 4362592287)) (lf 7449927751) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 17047249022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927599102173188) (lf 6051198665889813790732) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 110514207752328) (lf 8781587024572645507120) (lf 110514207752328) (lf 110514207752328)) (lf 8389566549)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 61026049777679) (lf 87970459942926) (lf 61026049777679) (lf 61026049777679)) (lf 6376104027) (lf 14093889002893577404478)) (node (node (lf 85232590831888008332066826) (lf 123159530176596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 130851816718356) (lf 16711622837) (lf 16711622837)) (lf 70925010329681) (lf 3211535)) (node (node (lf 52229017165851) (lf 8412580075608140677150) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738356162593) (lf 114359947362336) (lf 35738356162593) (lf 35738356162593)) (lf 827433) (lf 3195229))) (node (node (node (lf 1122313) (lf 1135014318951071772) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 7674539165976971395084) (lf 6912598055) (lf 6912598055)) (node (lf 6375989319) (lf 130854501072956) (lf 6375989319) (lf 6375989319)) (lf 141303956283577)) (node (node (lf 99516339626131) (lf 117658348077086) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719401) (lf 107761669537806) (lf 3288719401) (lf 3288719401)) (lf 68725987057749) (lf 70927023841377)) (node (node (lf 18143888236565) (lf 139654889193596) (lf 18143888236565) (lf 18143888236565)) (node (lf 137451705696443) (lf 90170288537626) (lf 137451705696443) (lf 137451705696443)) (lf 141302345474209) (lf 3178785)) (node (node (lf 122608365592731) (lf 1117002670025932840) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557171361) (lf 96768029491236) (lf 106115557171361) (lf 106115557171361)) (lf 15906726117) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 9150620980841263448104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 107763145932836) (lf 141300197695665) (lf 141300197695665)) (lf 7449960495)) (node (node (lf 1188972293469052934) (lf 1116999921246863400) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745419427) (lf 6936696424625011425292) (lf 11745419427) (lf 11745419427)) (node (lf 1712209) (lf 122058944790596) (lf 1712209) (lf 1712209)) (lf 17181909176)) (node (node (lf 99516071190661) (lf 95668786282536) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460911) (lf 140747018862606) (lf 12953460911) (lf 12953460911)) (lf 12839366271999406669852) (lf 8658083937)) (node (node (lf 33537051025429) (lf 7084306412609045069848) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 129752707727386) (lf 35738222026805) (lf 35738222026805)) (lf 1153045214564843680) (lf 3309861))) (node (node (node (lf 1204363) (lf 11275427880) (lf 1204363) (lf 1204363)) (node (lf 88521357631641) (lf 9298276031209849946212) (lf 88521357631641) (lf 88521357631641)) (node (lf 1459212463387459588) (lf 120959433146436) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1056879)) (node (node (lf 221195) (lf 125357748936804) (lf 221195) (lf 221195)) (node (lf 97318121808009) (lf 8191147079233580695564) (lf 97318121808009) (lf 97318121808009)) (node (lf 51132995624981) (lf 129756331606096) (lf 51132995624981) (lf 51132995624981)) (lf 9372081034554964132026)) (node (node (lf 14429659287) (lf 138550143057966) (lf 14429659287) (lf 14429659287)) (node (lf 134702322458773) (lf 7231862348601457147924) (lf 134702322458773) (lf 134702322458773)) (lf 1135028616763703452) (lf 141304358969569)) (node (node (lf 88521223397517) (lf 8264898035527627112476) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 130852219371546) (lf 12953559221) (lf 12953559221)) (lf 134706081079493) (lf 3408193))) (node (node (node (lf 4630814725) (lf 15033524320) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 114358336749576) (lf 1335331) (lf 1335331)) (node (lf 1035945575462789314) (lf 130856648556636) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 2007267)) (node (node (lf 96217938911367) (lf 1144050654123114616) (lf 96217938911367) (lf 96217938911367)) (node (lf 15906349221) (lf 8707854071681992327180) (lf 15906349221) (lf 15906349221)) (lf 1098999269653250196) (lf 141304224522429)) (node (node (lf 101715631349909) (lf 116561118134336) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 7231970434992514236436) (lf 3825639465) (lf 3825639465)) (lf 140202699612319) (lf 3178761)) (node (node (lf 121506572181645) (lf 9150593952646429409308) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 130852622024736) (lf 12953575611) (lf 12953575611)) (lf 130857387704486) (lf 3244363))) (node (node (node (lf 4764852231) (lf 878288799225069596) (lf 4764852231) (lf 4764852231)) (node (lf 125906229436579) (lf 81373255860236) (lf 125906229436579) (lf 125906229436579)) (node (lf 876635) (lf 140749300564016) (lf 876635) (lf 876635)) (lf 16712114405)) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (node (lf 105015240155279) (lf 90169483231246) (lf 105015240155279) (lf 105015240155279)) (lf 14967087323) (lf 140204578824415)) (node (node (lf 120407194837147) (lf 139652339056726) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622825) (lf 9445732846229017837588) (lf 16711622825) (lf 16711622825)) (lf 70925010313249) (lf 3178773)) (node (node (lf 88521357615247) (lf 900822191330246696) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862469153) (lf 129753110380576) (lf 70922862469153) (lf 70922862469153)) (lf 7449960547) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 1318945) (lf 8412670162993851039802) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 129753378816036) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61030076833839)) (node (node (lf 92919001325701) (lf 1116999922052169780) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503515783) (lf 8191075021639542636556) (lf 15503515783) (lf 15503515783)) (node (lf 1712328) (lf 8707863109667572662340) (lf 1712328) (lf 1712328)) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 13423149096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 84672327663636) (lf 1482805) (lf 1482805)) (lf 123709890978005) (lf 70926889590881)) (node (node (lf 51131384569883) (lf 7084360455804573614104) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 8117360110635189665818) (lf 68723570860085) (lf 68723570860085)) (lf 15772475619) (lf 3375413))) (node (node (node (lf 1597587) (lf 12080734260) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 87970057289736) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 1704016) (lf 117111478853765) (lf 117111478853765)) (lf 7449747505)) (node (node (lf 1155085) (lf 1035944475614822484) (lf 1155085) (lf 1155085)) (node (lf 828759099802173604) (lf 8117450174931155845132) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12544308434414017740820) (lf 129757136912476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 68726792364093)) (node (node (lf 14429708439) (lf 116560312827956) (lf 14429708439) (lf 14429708439)) (node (lf 1098979476296204436) (lf 103364025614356) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 53332690001951) (lf 141304224751809)) (node (node (lf 103914386186389) (lf 6862999529118679597084) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685058205) (lf 90170691190816) (lf 12685058205) (lf 12685058205)) (lf 1099008066820260036) (lf 3178821))) (node (node (node (lf 13221568645) (lf 15436177510) (lf 13221568645) (lf 13221568645)) (node (lf 124255955353763) (lf 130851011411976) (lf 124255955353763) (lf 124255955353763)) (node (lf 1035945575395639430) (lf 140753327095916) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1859795)) (node (node (lf 95668115988618) (lf 98966247473176) (lf 95668115988618) (lf 95668115988618)) (node (lf 129754989985956) (lf 5682263785514463297550) (lf 129754989985956) (lf 129754989985956)) (lf 118211661586583) (lf 9445872513900345131196)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120705081) (lf 8117450179329202356244) (lf 8120705081) (lf 8120705081)) (lf 1144037465621479582) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 9150611967044938924060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325103) (lf 103364830920736) (lf 12819325103) (lf 12819325103)) (lf 843877) (lf 3342673))) (node (node (node (lf 13355786375) (lf 109964250284060) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063557) (lf 8781316788803793485836) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925339) (lf 8781650074967428808752) (lf 1925339) (lf 1925339)) (lf 16980549845)) (node (node (lf 46732801187861) (lf 92369580261406) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458745999) (lf 114358739402766) (lf 131404458745999) (lf 131404458745999)) (lf 14967070931) (lf 1153061709118554302)) (node (node (lf 120407194820755) (lf 126459138850916) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399003) (lf 7674566195271317061658) (lf 34638710399003) (lf 34638710399003)) (lf 141302345490653) (lf 3375385)) (node (node (lf 122606352326807) (lf 8265006128515753967656) (lf 122606352326807) (lf 122606352326807)) (node (lf 96718788228421268019740704) (lf 8781713116566119088160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040943843) (lf 3195245)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 35736342732825) (lf 9150593972437638709312) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602263833815416992) (lf 9445732855025110859812) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139654017663206)) (node (node (lf 756688309476966532) (lf 954870336271843392) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26940786647049) (lf 8117306059743079727116) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 122059079008326) (lf 14430150867) (lf 14430150867)) (lf 16980599019)) (node (node (lf 7822230220957683957892) (lf 126455112319016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363716799950966136852) (lf 87970862596116) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 121510733455517) (lf 70926889394241)) (node (node (lf 33537319477261) (lf 9150620972045170425880) (lf 33537319477261) (lf 33537319477261)) (node (lf 11658900736126696767516) (lf 8117414153830718210074) (lf 11658900736126696767516) (lf 11658900736126696767516)) (lf 1876069) (lf 3359031))) (node (node (node (lf 1409359877) (lf 12886040640) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454621) (lf 114358336749576) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276495052932) (lf 140751448047696) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8657936433)) (node (node (lf 1206980094170578948) (lf 1117015865977405536) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 828759099802157192) (lf 114358605185036) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 134705007206597) (lf 130856782774366) (lf 134705007206597) (lf 134705007206597)) (lf 141304224768221)) (node (node (lf 18143619751945) (lf 105565599039546) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564857) (lf 1212436) (lf 1564857) (lf 1564857)) (lf 105785658228184424664121374) (lf 1157564759124410560)) (node (node (lf 121508719730843) (lf 9297996768450533867548) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697948) (lf 9445471644047699640352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9003074083391570215076) (lf 3293509))) (node (node (node (lf 11074183301) (lf 16912572540) (lf 11074183301) (lf 11074183301)) (node (lf 10773348927599102173218) (lf 78074720927756) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 114912455598217) (lf 8191237171017337569328) (lf 114912455598217) (lf 114912455598217)) (lf 8121131093)) (node (node (lf 1812111379) (lf 92369446043676) (lf 1812111379) (lf 1812111379)) (node (lf 1062952877964951692) (lf 84671925010446) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 118211594469526) (lf 9445872510601273245884)) (node (node (lf 828750302635262088) (lf 15436677222) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526453) (lf 120956211920916) (lf 12953526453) (lf 12953526453)) (lf 53332690051153) (lf 3293453)) (node (node (lf 8117414157133615890572) (lf 7822176178857304195102) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325167) (lf 107762877497376) (lf 17114325167) (lf 17114325167)) (lf 843817) (lf 3408215))) (node (node (node (lf 13355901063) (lf 1008913529384468508) (lf 13355901063) (lf 13355901063)) (node (lf 15369281669) (lf 6493947545257412608012) (lf 15369281669) (lf 15369281669)) (node (lf 5436465223) (lf 120958896275516) (lf 5436465223) (lf 5436465223)) (lf 16443416757)) (node (node (lf 83418980840616371656237060) (lf 105563719991326) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1071961176731410574) (lf 96766553096206) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16846119067) (lf 2105473)) (node (node (lf 8043618171440365453450) (lf 138553901154406) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 6493992588950267789338) (lf 138001394393243) (lf 138001394393243)) (lf 141302345490593) (lf 3244315)) (node (node (lf 87421577519247) (lf 9371810772940340330536) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744817) (lf 1343524) (lf 141300197744817) (lf 141300197744817)) (lf 8389501029) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 10470121500) (lf 1138823) (lf 1138823)) (node (lf 10625612834976808796184) (lf 9372062987713613070400) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1630403) (lf 120958090969136) (lf 1630403) (lf 1630403)) (lf 1144045712696983726)) (node (node (lf 900812294652502150) (lf 1116998270033264704) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 97318121824421) (lf 120955675049996) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430134419) (lf 8781641079862801956934) (lf 14430134419) (lf 14430134419)) (lf 17114816731)) (node (node (lf 5838725143) (lf 98967723868206) (lf 5838725143) (lf 5838725143)) (node (lf 101716973625493) (lf 8117288049742616723476) (lf 101716973625493) (lf 101716973625493)) (lf 139103053717661) (lf 8657838145)) (node (node (lf 51129237020685) (lf 9371657643955939688476) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 8117504225823265783834) (lf 139100906021045) (lf 139100906021045)) (lf 59930162274341) (lf 3522875))) (node (node (node (lf 2483134469) (lf 14228217940) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773784) (lf 103363220307976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12027736550504384708614) (lf 1949806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 663601)) (node (node (lf 9961448981879698046982) (lf 1117018065000661092) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685025421) (lf 129751768203276) (lf 12685025421) (lf 12685025421)) (node (lf 1098999269653364932) (lf 140753461313646) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304224719069)) (node (node (lf 88520954929301) (lf 136351925076026) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564823) (lf 7231916391796985692180) (lf 1564823) (lf 1564823)) (lf 140202833862871) (lf 3252619)) (node (node (lf 103914654638221) (lf 9298113862040845713436) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523358271) (lf 1310752) (lf 8523358271) (lf 8523358271)) (lf 61029808365639) (lf 3227975))) (node (node (node (lf 1105927) (lf 702645114081869848) (lf 1105927) (lf 1105927)) (node (lf 11342749859) (lf 6493920523659648335884) (lf 11342749859) (lf 11342749859)) (node (lf 114362699792520) (lf 120958090969136) (lf 114362699792520) (lf 114362699792520)) (lf 8389566517)) (node (node (lf 14161191059) (lf 13423050780) (lf 14161191059) (lf 14161191059)) (node (lf 61027123585039) (lf 6936696425724523053070) (lf 61027123585039) (lf 61027123585039)) (lf 6241869907) (lf 141304358985967)) (node (node (lf 85232590957989897477251082) (lf 136353669906516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526441) (lf 140747421515796) (lf 12953526441) (lf 12953526441)) (lf 53332689952801) (lf 3244303)) (node (node (lf 18144022421519) (lf 9150539910550412492830) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221944865) (lf 8117504229121800667168) (lf 35738221944865) (lf 35738221944865)) (lf 8120999977) (lf 3277149))) (node (node (node (lf 9740061028098481635332) (lf 864777999202385950) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 84671790792716) (lf 11342766243) (lf 11342766243)) (node (lf 7449731143) (lf 140750105870396) (lf 7449731143) (lf 7449731143)) (lf 17181909236)) (node (node (lf 117108525670547) (lf 123155906297886) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477615) (lf 8117450176030667472910) (lf 4362477615) (lf 4362477615)) (lf 53332555767837) (lf 70927023841345)) (node (node (lf 18143888236557) (lf 6198808653873847435288) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004373065261210) (lf 8191093043734633545754) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 141302345375905) (lf 3211553)) (node (node (lf 122606218043535) (lf 1135017068535447592) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728441) (lf 8117360116132747804708) (lf 141300197728441) (lf 141300197728441)) (lf 16980484331) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 8191210140627843104910) (lf 9298275998224501112872) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197695649) (lf 108862657576996) (lf 141300197695649) (lf 141300197695649)) (lf 8523735143)) (node (node (lf 1188972293469052932) (lf 878304193998700596) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15503515811) (lf 7231844329804901122060) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 129755526299716) (lf 184724396580942) (lf 184724396580942)) (lf 2056315)) (node (node (lf 117110136316053) (lf 98967321215016) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 5903651739295679725588) (lf 106114751783081) (lf 106114751783081)) (lf 12839492374438441861148) (lf 8658083905)) (node (node (lf 51129237069845) (lf 8412471985918548705304) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 130852219371546) (lf 35738222026781) (lf 35738222026781)) (lf 15504023779) (lf 3440943))) (node (node (node (lf 1335435) (lf 13087604776) (lf 1335435) (lf 1335435)) (node (lf 106113677910173) (lf 76974940848136) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459221259480481796) (lf 130855037943876) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 909393)) (node (node (lf 1155211) (lf 126457260564582) (lf 1155211) (lf 1155211)) (node (lf 101716168319113) (lf 7231970430594467725324) (lf 101716168319113) (lf 101716168319113)) (node (lf 51132995510293) (lf 140751448047696) (lf 51132995510293) (lf 51132995510293)) (lf 2072701)) (node (node (lf 10671546515) (lf 102266661453876) (lf 10671546515) (lf 10671546515)) (node (lf 846777897163456660) (lf 90169885884436) (lf 846777897163456660) (lf 846777897163456660)) (lf 1135030266232471708) (lf 141304358969537)) (node (node (lf 103914654638235) (lf 8412471988117571960860) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472885) (lf 140747824168986) (lf 139101174472885) (lf 139101174472885)) (lf 134706081079461) (lf 3440961))) (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 120955406614536) (lf 11208532131) (lf 11208532131)) (node (lf 963880284776317062) (lf 140752253354076) (lf 963880284776317062) (lf 963880284776317062)) (lf 2007251)) (node (node (lf 783713206178758790) (lf 85772107743256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 15906152589) (lf 9445723834631716569100) (lf 15906152589) (lf 15906152589)) (lf 1761367) (lf 139104664527069)) (node (node (lf 101715094446217) (lf 123158187999296) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825639449) (lf 103364025614356) (lf 3825639449) (lf 3825639449)) (lf 140202699579551) (lf 3211529)) (node (node (lf 121508719730837) (lf 9298167905236374257692) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575599) (lf 7231916398394055458848) (lf 12953575599) (lf 12953575599)) (lf 127008761233574) (lf 3342667))) (node (node (node (lf 9597689991) (lf 756690508633669660) (lf 9597689991) (lf 9597689991)) (node (lf 12148088997) (lf 8117234002149041668108) (lf 12148088997) (lf 12148088997)) (node (lf 12175328519692063621130) (lf 8191345257408394657840) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16712114389)) (node (node (lf 29139004497941) (lf 136349911810076) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458762415) (lf 8117306060842591354894) (lf 131404458762415) (lf 131404458762415)) (lf 14832853203) (lf 140204578824383)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622809) (lf 8781713109969049321492) (lf 16711622809) (lf 16711622809)) (lf 70925010214945) (lf 3195157)) (node (node (lf 105014166282395) (lf 7822257249148155150376) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241712) (lf 130852622024736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16040960235) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 35736342749213) (lf 8486457139288823463994) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545760) (lf 130852890460196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 69826438324271)) (node (node (lf 110511187370117) (lf 878307492936286266) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486285992611741450374) (lf 9445453618654073847820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1835217) (lf 9445732872617296904260) (lf 1835217) (lf 1835217)) (lf 8523833451)) (node (node (lf 7822122132367603810436) (lf 116559507521576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864341) (lf 8117261028144852451348) (lf 64325255864341) (lf 64325255864341)) (lf 139103322218715) (lf 70926889590849)) (node (node (lf 18143888187405) (lf 7822284261949826400280) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 8191147086930162090010) (lf 68723570860061) (lf 68723570860061)) (lf 15504007331) (lf 3391797))) (node (node (node (lf 1597603) (lf 13087703092) (lf 1597603) (lf 1597603)) (node (lf 123708011454623) (lf 90169080578056) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276696404162) (lf 120960238452816) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1056877)) (node (node (lf 1206980094170578948) (lf 1135023663659057236) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 792726454291169416) (lf 9445615748240659480588) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 121510330785989) (lf 130856648556636) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792889672658419772)) (node (node (lf 14429642887) (lf 125356405981236) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675319459988) (lf 107762072190996) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 69825498701855) (lf 141304224555201)) (node (node (lf 121506572230805) (lf 7084360458003596869660) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091061) (lf 8117306070738196004896) (lf 16980091061) (lf 16980091061)) (lf 1099008066820260004) (lf 3195205))) (node (node (node (lf 10000375941) (lf 15436636262) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 140746616209416) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 103365904662576) (lf 114912455614661) (lf 114912455614661)) (lf 137455329886418)) (node (node (lf 783713206178758790) (lf 105563317338136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 129754184581260) (lf 5903624714399380570126) (lf 129754184581260) (lf 129754184581260)) (lf 122609976533143) (lf 9445872513900345000124)) (node (node (lf 828750302635278484) (lf 139650862661696) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825541145) (lf 9445615752638705991700) (lf 3825541145) (lf 3825541145)) (lf 1144037465621446814) (lf 3195149)) (node (node (lf 8117414157133615939732) (lf 9150620974244193681436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325087) (lf 8117414157129253093408) (lf 12819325087) (lf 12819325087)) (lf 8121016421) (lf 3391829))) (node (node (node (lf 10134610055) (lf 954848892238331932) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 9445399575458545303564) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794187) (lf 8117450201319434911804) (lf 1794187) (lf 1794187)) (lf 16980549813)) (node (node (lf 83417800140907063963435012) (lf 95668115193886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855780697969049742) (lf 1163278) (lf 855780697969049742) (lf 855780697969049742)) (lf 16846151899) (lf 1153061709118423230)) (node (node (lf 6862900449933387776138) (lf 136354743648356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414197357364871227) (lf 87971265249306) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 123710025212065) (lf 3490073)) (node (node (lf 105014166282383) (lf 8412580081105698816040) (lf 105014166282383) (lf 105014166282383)) (node (lf 96718788228420168508112928) (lf 9445804910420125663264) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 16846282987) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 9371954901322555981888) (lf 53328528777241) (lf 53328528777241)) (node (lf 565315) (lf 9445804912619148918820) (lf 565315) (lf 565315)) (lf 131407344877742)) (node (node (lf 900803497552822404) (lf 963877535526600768) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288670245) (lf 9445471633052583362572) (lf 3288670245) (lf 3288670245)) (node (lf 14698586323) (lf 129755660517446) (lf 14698586323) (lf 14698586323)) (lf 16980599003)) (node (node (lf 7822230220957885309060) (lf 136350717116456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11363716797751741415444) (lf 6936696429023057936404) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 139103322218709) (lf 8658034785)) (node (node (lf 51129505521677) (lf 6198817663272125448220) (lf 51129505521677) (lf 51129505521677)) (node (lf 11658900736126696718364) (lf 107762474844186) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 7315693637) (lf 3424567))) (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 1114120) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 1802332) (lf 1630279) (lf 1630279)) (lf 7315529777)) (node (node (lf 10537246853) (lf 1135030260728823904) (lf 10537246853) (lf 10537246853)) (node (lf 12685025445) (lf 8117504218126684389388) (lf 12685025445) (lf 12685025445)) (node (lf 121510330671253) (lf 140752387571806) (lf 121510330671253) (lf 121510330671253)) (lf 141304224768189)) (node (node (lf 31338296188949) (lf 13423296570) (lf 31338296188949) (lf 31338296188949)) (node (lf 1515687) (lf 129752305074196) (lf 1515687) (lf 1515687)) (lf 123710025195735) (lf 1157564759124213952)) (node (node (lf 88521223348365) (lf 7822284264148849655836) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592315) (lf 103364830920736) (lf 4362592315) (lf 4362592315)) (lf 1099008066820014244) (lf 3342661))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 5682263784414951669772) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114362699792580) (lf 108863462883376) (lf 114362699792580) (lf 114362699792580)) (lf 8121131061)) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 8117261024846317568014) (lf 1433647) (lf 1433647)) (lf 122060220711062) (lf 2089087)) (node (node (lf 1269787) (lf 16644636792) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 122055723565076) (lf 12416622761) (lf 12416622761)) (lf 70925010329693) (lf 3326221)) (node (node (lf 1302559) (lf 8412526032412612132894) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 8117450185926272122912) (lf 17114325151) (lf 17114325151)) (lf 8121016361) (lf 3539287))) (node (node (node (lf 13356032135) (lf 1116978478823964700) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 6936669403027247153164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6376005711) (lf 122058407919676) (lf 6376005711) (lf 6376005711)) (lf 9298276040562678857908)) (node (node (lf 86321931657363) (lf 13423067166) (lf 86321931657363) (lf 86321931657363)) (node (lf 1450033) (lf 8117360104038119899150) (lf 1450033) (lf 1450033)) (lf 9224371956933029675162) (lf 70927023841401)) (node (node (lf 8043618172539877081226) (lf 138555109113976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001528610971) (lf 6936714446720102334490) (lf 138001528610971) (lf 138001528610971)) (lf 141302345474257) (lf 3277083)) (node (node (lf 105014032031887) (lf 954873083440300072) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744801) (lf 122056797306916) (lf 141300197744801) (lf 141300197744801)) (lf 1639378441399517284) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652056) (lf 1117018065336205412) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1728707) (lf 1540156) (lf 1728707) (lf 1728707)) (lf 909421)) (node (node (lf 900812294652502148) (lf 1116999922857476160) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 92919941079177) (lf 140746884644876) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 8781650087062056714310) (lf 14698569875) (lf 14698569875)) (lf 17114816699)) (node (node (lf 10268893331) (lf 102266258800686) (lf 10268893331) (lf 10268893331)) (node (lf 134702591025317) (lf 8191075026037589147668) (lf 134702591025317) (lf 134702591025317)) (lf 1135030266232520916) (lf 141304359002361)) (node (node (lf 51131384569877) (lf 6641584557038233780252) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107357) (lf 120956614574106) (lf 12685107357) (lf 12685107357)) (lf 130307497681093) (lf 3309885))) (node (node (node (lf 4630618117) (lf 14228676692) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079196) (lf 107761266884616) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023060679) (lf 2097280) (lf 127008023060679) (lf 127008023060679)) (lf 8657707057)) (node (node (lf 9961593097067773902854) (lf 1144039662764933220) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906349233) (lf 130851279847436) (lf 15906349233) (lf 15906349233)) (node (lf 990909030104334484) (lf 9445732885811436437596) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304224719037)) (node (node (lf 84122774184073) (lf 138550948364346) (lf 84122774184073) (lf 84122774184073)) (node (lf 1368215) (lf 96766955749396) (lf 1368215) (lf 1368215)) (lf 123710025162911) (lf 3514795)) (node (node (lf 121506840682637) (lf 8265105201110486532124) (lf 121506840682637) (lf 121506840682637)) (node (lf 4228341791) (lf 120957017227296) (lf 4228341791) (lf 4228341791)) (lf 131407143526599) (lf 3342663))) (node (node (node (lf 1006706695) (lf 878307490654584856) (lf 1006706695) (lf 1006706695)) (node (lf 99517145063587) (lf 6936642381429482881036) (lf 99517145063587) (lf 99517145063587)) (node (lf 114362699776136) (lf 122057602613296) (lf 114362699776136) (lf 114362699776136)) (lf 7852564533)) (node (node (lf 10403111059) (lf 116558702215196) (lf 10403111059) (lf 10403111059)) (node (lf 11142328850567662002214) (lf 7231844330904412749838) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 8255152219) (lf 141304358985951)) (node (node (lf 85232590957988797898440714) (lf 138552693194836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526425) (lf 8191345242015231868948) (lf 12953526425) (lf 12953526425)) (lf 70925010329633) (lf 3260687)) (node (node (lf 52229017165839) (lf 9298185920734395400222) (lf 52229017165839) (lf 52229017165839)) (node (lf 70922862567473) (lf 9445669802431304302624) (lf 70922862567473) (lf 70922862567473)) (lf 991273) (lf 3293533))) (node (node (node (lf 1188963496369373188) (lf 1008893187278503966) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745435815) (lf 8117261023746805940236) (lf 11745435815) (lf 11745435815)) (node (lf 5302181903) (lf 8707854098070271393852) (lf 5302181903) (lf 5302181903)) (lf 140754200461496)) (node (node (lf 117110136283283) (lf 136350046027806) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362477609) (lf 8191237152325639897102) (lf 4362477609) (lf 4362477609)) (lf 68725987057693) (lf 8658083961)) (node (node (lf 33537319477275) (lf 7084252369413516525592) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451571470490) (lf 108861986488346) (lf 137451571470490) (lf 137451571470490)) (lf 1153045214564942032) (lf 3277089)) (node (node (lf 122608365592719) (lf 9298167911833444024360) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557105825) (lf 8191147092427720228900) (lf 106115557105825) (lf 106115557105825)) (lf 16980484325) (lf 3424633))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 8191210140627843072142) (lf 9372080988917983051816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197630113) (lf 120957285662756) (lf 141300197630113) (lf 141300197630113)) (lf 7449927727)) (node (node (lf 92919001325703) (lf 878307492533633076) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745419399) (lf 87970325725196) (lf 11745419399) (lf 11745419399)) (node (lf 15034097864) (lf 130855037943876) (lf 15034097864) (lf 15034097864)) (lf 8523849851)) (node (node (lf 99516339626117) (lf 102265856147496) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460905) (lf 6936669407425293664276) (lf 12953460905) (lf 12953460905)) (lf 12839492372788973043740) (lf 70927023611969)) (node (node (lf 33537051025421) (lf 8486258962213521129496) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 7231916395095520575514) (lf 68723839311931) (lf 68723839311931)) (lf 15772459235) (lf 3178801))) (node (node (node (lf 1597579) (lf 11678081070) (lf 1597579) (lf 1597579)) (node (lf 123705863954589) (lf 81372987424776) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940565910645915652) (lf 114362497499206) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 909361)) (node (node (lf 1171595) (lf 136352864755832) (lf 1171595) (lf 1171595)) (node (lf 101716705222793) (lf 8117414146134136815628) (lf 101716705222793) (lf 101716705222793)) (node (lf 64327672045589) (lf 8781650092559614853200) (lf 64327672045589) (lf 64327672045589)) (lf 70926889492573)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520925860) (lf 8117306064141126238228) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1826911) (lf 141304358772929)) (node (node (lf 121506840682651) (lf 8486258964412544385052) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953559197) (lf 8191345245313766752282) (lf 12953559197) (lf 12953559197)) (lf 130307497435301) (lf 3522881))) (node (node (node (lf 10000343173) (lf 15301959780) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 122054918258696) (lf 15235063971) (lf 15235063971)) (node (lf 1035937878814244998) (lf 129757271130206) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2056419)) (node (node (lf 86871016292486) (lf 86871619387416) (lf 86871016292486) (lf 86871016292486)) (node (lf 15906349197) (lf 9445795892225754628108) (lf 15906349197) (lf 15906349197)) (lf 1540282755446358038) (lf 139104127525053)) (node (node (lf 101715631349897) (lf 125357211287616) (lf 101715631349897) (lf 101715631349897)) (node (lf 8120639541) (lf 8117414150532183326740) (lf 8120639541) (lf 8120639541)) (lf 1144037465621479638) (lf 3227913)) (node (node (lf 121508719730829) (lf 9371954881531346681884) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575583) (lf 7674638256163890004000) (lf 12953575583) (lf 12953575583)) (lf 130857387475110) (lf 3178833))) (node (node (node (lf 10134560903) (lf 864776899690758172) (lf 10134560903) (lf 10134560903)) (node (lf 11342749829) (lf 8191020978444014092300) (lf 11342749829) (lf 11342749829)) (node (lf 1794243) (lf 8707854091473201627184) (lf 1794243) (lf 1794243)) (lf 16712114357)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403519221903) (lf 9445471634152094990350) (lf 131403519221903) (lf 131403519221903)) (lf 16846135515) (lf 140203773386943)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (node (lf 9150449853405299277976) (lf 87971265249306) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 12987084341976450695200) (lf 3227925)) (node (node (lf 122606352326811) (lf 8264979106917989695528) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268288241696) (lf 140748226822176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15906726115) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 53328528793625) (lf 9150539925943575281722) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933595480224) (lf 140748495257636) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 140203773485231)) (node (node (lf 110512261111941) (lf 954865384912748602) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384489) (lf 7231862344203410636812) (lf 1384489) (lf 1384489)) (node (lf 15034097864) (lf 114362497499206) (lf 15034097864) (lf 15034097864)) (lf 8523833403)) (node (node (lf 7822230220957885309074) (lf 117659019165736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538661720085) (lf 8191048004439824875540) (lf 33538661720085) (lf 33538661720085)) (lf 123709890977949) (lf 8658067553)) (node (node (lf 33537319477269) (lf 8486529178191163850776) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221977629) (lf 8707655920994969059354) (lf 35738221977629) (lf 35738221977629)) (lf 15772442787) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 12483387450) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893785) (lf 90169080578056) (lf 106113677893785) (lf 106113677893785)) (node (lf 954873085387358340) (lf 122059750096976) (lf 954873085387358340) (lf 954873085387358340)) (lf 893009)) (node (node (lf 147335430619140) (lf 1035945575126450262) (lf 147335430619140) (lf 147335430619140)) (node (lf 828755251310133384) (lf 108861046964236) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510330785941) (lf 140752253354076) (lf 121510330785941) (lf 121510330785941)) (lf 114852675792889672658288700)) (node (node (lf 7895918115861830975622) (lf 136351522422836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 108861583835156) (lf 516153) (lf 516153)) (lf 69825364418591) (lf 141303956119745)) (node (node (lf 103914386186381) (lf 9297969746852769595420) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971869) (lf 8191093047033168429088) (lf 139100905971869) (lf 139100905971869)) (lf 1062975421309026468) (lf 3227973))) (node (node (node (lf 11074117765) (lf 16644137080) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 5682236762817187397644) (lf 55528894308389) (lf 55528894308389)) (node (lf 110514274869385) (lf 107763951239216) (lf 110514274869385) (lf 110514274869385)) (lf 2007157)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (node (lf 129754989985932) (lf 6051225688587089690638) (lf 129754989985932) (lf 129754989985932)) (lf 122060220809414) (lf 9445872513899808129212)) (node (node (lf 828746454143238280) (lf 15034024032) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8120639529) (lf 108861583835156) (lf 8120639529) (lf 8120639529)) (lf 1144036915530088606) (lf 3244301)) (node (node (lf 8117414157133615939724) (lf 9298275991627431346204) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325179) (lf 8191201133424225517600) (lf 17114325179) (lf 17114325179)) (lf 6913040425) (lf 3490133))) (node (node (node (lf 11208351879) (lf 954870333855924252) (lf 11208351879) (lf 11208351879)) (node (lf 12148056197) (lf 5903651734897633214476) (lf 12148056197) (lf 12148056197)) (node (lf 1925259) (lf 108864268189756) (lf 1925259) (lf 1925259)) (lf 16443547861)) (node (node (lf 83418980732527781374738436) (lf 98966650126366) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176731410598) (lf 120955809267726) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 8043492070650799079562) (lf 138553766936676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751533025091610) (lf 8117288053041151606810) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 141302345490641) (lf 3162395)) (node (node (lf 122606352326799) (lf 8486367057400671240232) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691421857) (lf 103365099356196) (lf 106115691421857) (lf 106115691421857)) (lf 1126030764565946594) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 53330676293661) (lf 9150620994035402981440) (lf 53330676293661) (lf 53330676293661)) (node (lf 581699) (lf 107763951239216) (lf 581699) (lf 581699)) (lf 139654017663150)) (node (node (lf 900812293645844612) (lf 1008911878976176192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2751766537) (lf 103363488743436) (lf 2751766537) (lf 2751766537)) (node (lf 14295916691) (lf 130855172161606) (lf 14295916691) (lf 14295916691)) (lf 16980598971)) (node (node (lf 2080579607) (lf 138549740404776) (lf 2080579607) (lf 2080579607)) (node (lf 103916265447589) (lf 7231844334202947633172) (lf 103916265447589) (lf 103916265447589)) (lf 123709890928797) (lf 8658034753)) (node (node (lf 51131384602653) (lf 7895918118056491204636) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187765) (lf 8117450182627737239578) (lf 106115557187765) (lf 106115557187765)) (lf 7315693605) (lf 3522871))) (node (node (node (lf 4630585349) (lf 1638539) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745649816) (lf 120955406614536) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12027664488512300269574) (lf 1818718) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1056849)) (node (node (lf 85771370446980) (lf 1144037459983581280) (lf 85771370446980) (lf 85771370446980)) (node (lf 11879620749) (lf 120955675049996) (lf 11879620749) (lf 11879620749)) (node (lf 134705007206549) (lf 130857722298476) (lf 134705007206549) (lf 134705007206549)) (lf 139105067180253)) (node (node (lf 10330428900450345598996) (lf 123157785346106) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 130851816718356) (lf 1515671) (lf 1515671)) (lf 140202833862875) (lf 1157564758855778496)) (node (node (lf 103914654638229) (lf 9298023790048298139676) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362592303) (lf 107762877497376) (lf 4362592303) (lf 4362592303)) (lf 1892455) (lf 3162439))) (node (node (node (lf 13221798021) (lf 17046790270) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 5903624713299868942348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 936859236700815496) (lf 114361021104176) (lf 936859236700815496) (lf 936859236700815496)) (lf 8389566565)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 61026184060943) (lf 6051252710184853962766) (lf 61026184060943) (lf 61026184060943)) (lf 1794139) (lf 70927023726687)) (node (node (lf 32437673631771) (lf 16913072252) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 129752305074196) (lf 12416622745) (lf 12416622745)) (lf 53332690051105) (lf 3162383)) (node (node (lf 18144022454287) (lf 8412553054010376405022) (lf 18144022454287) (lf 18144022454287)) (node (lf 1581121) (lf 108862389141536) (lf 1581121) (lf 1581121)) (lf 991333) (lf 3178845))) (node (node (node (lf 7305658333200028598407) (lf 1134992877333479452) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154452519) (lf 7231817308207136849932) (lf 3154452519) (lf 3154452519)) (node (lf 5436465167) (lf 129754989428796) (lf 5436465167) (lf 5436465167)) (lf 1693423836756607032)) (node (node (lf 99516071190675) (lf 116558836432926) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 8117414147233648443406) (lf 35737416622121) (lf 35737416622121)) (lf 1810525) (lf 8658083965)) (node (node (lf 1286173) (lf 139654620758136) (lf 1286173) (lf 1286173)) (node (lf 104466222637210) (lf 7231862351899992031258) (lf 104466222637210) (lf 104466222637210)) (lf 123709890896033) (lf 3326235)) (node (node (lf 122606218076303) (lf 1026930677478359080) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557171377) (lf 7674638258362913259556) (lf 106115557171377) (lf 106115557171377)) (lf 139104127639781) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 10604339230) (lf 1335431) (lf 1335431)) (node (lf 87046201075363972919820312) (lf 9372063005305799114848) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1859779) (lf 114362363281476) (lf 1859779) (lf 1859779)) (lf 7449976913)) (node (node (lf 106507) (lf 1135014321366990912) (lf 106507) (lf 106507)) (node (lf 97318121824393) (lf 96766418878476) (lf 97318121824393) (lf 97318121824393)) (node (lf 8043744303020015894674) (lf 120960238452816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846250171)) (node (node (lf 10671562903) (lf 105564793733166) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 9445453623052120358932) (lf 103915996881045) (lf 103915996881045)) (lf 1008927827197329564) (lf 141304359002337)) (node (node (lf 51131384569869) (lf 7084306414808068325404) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091067) (lf 122056126218266) (lf 16980091067) (lf 16980091067)) (lf 130307497681061) (lf 3350935))) (node (node (node (lf 2483200005) (lf 14362435670) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079192) (lf 108860778528776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127007083520135) (lf 122060555403356) (lf 127007083520135) (lf 127007083520135)) (lf 1666398940121808978)) (node (node (lf 9961593105863866925062) (lf 1117019164512288870) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906250893) (lf 140746884644876) (lf 15906250893) (lf 15906250893)) (node (lf 1098999269653364884) (lf 9445795937305731367006) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224653533)) (node (node (lf 88520954929289) (lf 139650460008506) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465954029718) (lf 8117360107336654782484) (lf 104465954029718) (lf 104465954029718)) (lf 140202833862815) (lf 3547567)) (node (node (lf 121508719763613) (lf 9371909845535072895004) (lf 121508719763613) (lf 121508719763613)) (node (lf 8523341883) (lf 122056528871456) (lf 8523341883) (lf 8523341883)) (lf 131407143297191) (lf 3162443))) (node (node (node (lf 4764803079) (lf 1035935126880305176) (lf 4764803079) (lf 4764803079)) (node (lf 12148056227) (lf 7231790286609372577804) (lf 12148056227) (lf 12148056227)) (node (lf 745551) (lf 129754184122416) (lf 745551) (lf 745551)) (lf 7852433461)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 87970459942926) (lf 97318524477583) (lf 97318524477583)) (lf 6241869851) (lf 141304358887647)) (node (node (lf 87421711769747) (lf 139652204838996) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 8707854076080038838292) (lf 16711688377) (lf 16711688377)) (lf 70925010313297) (lf 3293455)) (node (node (lf 52228882915343) (lf 7084360464600666636328) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862567457) (lf 120957017227296) (lf 70922862567457) (lf 70922862567457)) (lf 1925227) (lf 3342685))) (node (node (node (lf 1188972292462395396) (lf 1026927928699289640) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11342766215) (lf 8191048000041778364428) (lf 11342766215) (lf 11342766215)) (node (lf 6375989263) (lf 108864805060676) (lf 6375989263) (lf 6375989263)) (lf 140754200461496)) (node (node (lf 99516339658901) (lf 138549069316126) (lf 99516339658901) (lf 99516339658901)) (node (lf 1369129474381430824) (lf 120955809267726) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 68725718556701) (lf 70927023808609)) (node (node (lf 51129505521691) (lf 7084261376612771282968) (lf 51129505521691) (lf 51129505521691)) (node (lf 137451705688218) (lf 114359544709146) (lf 137451705688218) (lf 137451705688218)) (lf 1013431976714698912) (lf 3195173)) (node (node (lf 7010483411371519295630) (lf 8486529186987256873000) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197728417) (lf 8707655926492527198244) (lf 141300197728417) (lf 141300197728417)) (lf 138554371817700) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p26010 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38762b4848c9c371cd436886610e6d38662b98e178dbe1cd270ac4930c99384e152814501251fd614c8cec8c7f1fd431f4e11809a06a406c81129c1f0074063473b807a165439d4e0d823e36ea3b2cdd70f91021640387648107021400080829c170cec2044e098832382428e4d29823e34a2704c4b3095a3802703c7350e620d7c2044e058256134a3b3c7f70ecd1dbe3b788050f55380e13e82ee9b4b138c6d24e0188e237fe2f685eb0c99032e05380ca9bfb0f6c1104dfb84ea0c6c19f4d6789c6374c6b3854a9bf306e428f4df78aee12226fac131021937ce373854a9be31b7c30b4def879a37b634b83789bd7107c3264de9808a02da6f3c35d0811360e0a2833e88c3118422f8d829bcb15ec2464de3828202526f0c143067d377e0328d0e9bbb0f2c6edc69f06f137662b7848c8eab1e7c3aa477d8fe21df26ebc8070fb11e563ca83309bab33fc2824dd389c61b7c2b5854a9b9b02946e64dd1815203643694dcf814e373603280c69b9700c405740ad815a1d2c3a68805100e1dbc3a28159000e01fa6e4c03100fd371e0bd8dbd01a635fa3bac7f10ee91ad635a86bd0c9937161fa8405067d370e654856117c11e263f187889af700f46bd4dc1999a111a6dfc055096a10ba6dec09f007206340564dbb812e02541b0814c9b7307a40f6833e8fdf1f8c3f74db786c205426dac46b0a9136ce09384d08f270f3c3c94db187320ca4193837700a6097c06c802e9b5f0d8c1584dad81fe36ae1ab83288eaf1d5c40287429b5302a40538da7866e0ccc1044d6d9ada213a6d2c56d0a411f163e284649b471eb43e44da1807a367e0578d9d890a366e3aa879f0f9536661e683769b2f0f2420547478fee1d1a6cac2ed0512184a6c6c46d0a9636342a347eb900e1faa6c9cd51062536461b28cea9b1f072c4304d8d8152029c1e38d8b825607fa6c4c15706dd205619b833303fd204e40a88129b0f13840ef81589b0b0cec2084d8381a605626c0cd79015d1eb640387ac9aff056466d874a9af735ec0564d7d8926134a6bdc4231af31d543cf87b49aef004c0118241074a042a6bac7bb0fee1d6a3d3c7a70f5220426b9c0e906251e6640a879895970f441764a8b90362b2c40f4a518152029c0528a8b14de077c5284d719066213c38088569ad70a042e248c3878a230a6b4c66906b60e9413683269a370d8c67548c384fa0c1417648b191861c0c4584b0f8c921b3244dc3d30c29225e44d87170e2a225a450c8a11a352c1638a8d6a914335a44504791833a29f239fc73f0f212b2e106883294cf02a40528b051596299c0bd8b0e959702a405381dd03b22b2a3e6c80d0f9904e639e81389adf0e941a98b1d8cda0ca2582c0a9014e2b3458e81df160935b6429870d106522de05480a70a7e0802450c8a10e3222da3d2c7a50ffb1ffc3fe4d6b8dfa22da39ec73d100135a637f8701112d1fce05487f29acf1a443654d6586a60ca2583c17b160d358e5828187162908163c687fa8403080419d82049ac306145374d5f8e9a3576403877a9ab72c1c0c48b469ab319b43664d578e7e1e9a6aac5850b551fce1e183768cfb199c1ac867c8e831d043f9863e9aa716142e24d518f461e36406878c8f271a74376476b826e0cc43c9876a9a9f06545824d4d8d22193244dc89b0e3622c23b6c18902f62c6a39ec73d0ed9352e34e864c8fa320543e842f38d221baa178c2f106720bca6a4c1b90481351e07787b10ed31fc43b449e189261302369c4e902dd1b3e36986410d9d277e4cf89df071227826a2c69706f9350e0918d418926134269fc6631a2934f633486d10c8e16b22dac66b0da116be142858d0b85104e3208649097d054e2d786430b69052e0a983370295103e2098333081d27ce4f989eb0dfe27c269dc3631a7319943404d37942a1c5c50f4d3586660ce41574d33837a014405b4d3187921bb2697c361056134b60da8d2b814a013405b4d2986ba08a40a84d2788060fcc19f47ed8fda1ebe3fb87ae9a4b0d6c15883390815348e02681c3016d34861af86829a3f014421844478836111a68ec3630d05346e46188b10e0e226a68cc35b06c208fa261c4d106761bb225ec4bd0c8a130a68bc6410c9212ea159c2810b8d0ab61568335056534561b186809a270d943414d1186ca1a02687c0a7019134361448d0b8b0a170a684c6630cf5341e05380c70192025c04a812b07a20d846664d05882a165401b84248e7702bc3a7873b0f5e1092681c13316b534063a88cff8fe21f6a67ec4150b36010c2124cfb8cd2193267cc035052e01fa67bc5e508e11e0e3f1878299eb13ac3264cf385ae02fa678c4ef08e1335601d8cd5015f027c0574cef80860a4c676c05f00fd33ae330867e817f028405f4ce986c20aaa3dbc8050f6d339e3bf88070e891e2e198878b0f2720543c94ce58546025a671c063017d333e1ea8691199d33863a58cdf900a1d5a66ec13f067d336e402876e99b31dc4403875899af1fbc3f1875299ab0954669c74f0f031fdc3c047e78fd21f9a668c491098d333e29f871f0dd93336140833e99970f3c34e837a99930d8409184d3029e01ac048844687730d74117814c84230ee410883ea85bb184414485c884f3181c13c82dc9407172c2ec8a02998f0a042e14cc582461342661c073089533061a0838307c9099e12d8267005d) (q (ReplayFast.packedGroup 6 0x3d3e00f82749e9b106c67b4f4b9e7e08747a4c77d0eb9371e0d68dc69e8f01d419f4f3f88fe3cfa7a2c14b11893d0e0eb846188c202f27a0c0d301dd3cfe0ee80bc9e7b018c23e81d702f63cee05e8ce101653ce62f28cf1815233c279bc5a71ccd3cd614b8cec9e670d5c0a84f3180ba01f2797c03d0b2a3c3678680b29e5b04cc03e4f2b887235d405e4f29808a02da793cd791ce93c960598f238ed21d42790c6bf19d53c7e1ad82aa9e3b11fc0ef80c09c4b042c339810c9b831a5c71244499b82112278dc1ef1b9d3c660648db91b9d3c5e2bc85209e2b0d541934f13807a3c462cc8f0f815e3c366bc84249e171d340574f098bd2179c3264f078216043433983269e0b19c41964f0381a606043d44f0188720b542db86149dff2f6c32685e908e13bf620c84709df7192c26847f788f61fda76cc47f1db13be606d849e9def169c71a4ef59dba0ba208ac4391aea338a087c115002a043a779c2931de3372c71d8dc89ddf00c414b8eb51ca63722776c59d0b4610a45ed85231dd717dc2384ee989e21932773ce3b015d3b962ff8e378d8a1adc5ed8e370c993b8e0f18e869dc30f2c6f64e339dba38ca76fce3b01653b7671d8dca9db7066c25288069db3077c05e4eab80963aaa76bccc901253b5635c864c9da71afc2ff4ed1889e169c72c4dc18bca01ac025844f1d5610bc04b8445028e04fc6a18dc10dce0b9430b444980d6106c025844f1d56396421780970282167414f85c308913b3e25284229d9b1bc439a4ecb8d4a17fa764c0570b4e10ca763c3cf0d3a1bc2762c71d0d993b0e063806d067d3a362408e8c9d830a6403f8e5308453afe26c850299bb051c66e4ebd899a04ba75dc7b51d731d540594eb78e9602ca3fbc5990fed3ad62cc84248fef10942dc87ab0f6e10e2224c7f708913ace3dc8eb18e9a02ca757c66b0d993ab63db87429d333a647524eab889e3aa603580949d4f1b7c2a34ea581a606140ac4ea3867e3a860928129005d3a7e66f80bc8eeb1dd43ae80bc9d3b07940b98e9b86f237b432486410982148a74cc76f1ce93a5e34d864c9d2b00fc12c80f10b2612842194e939ca61092748c7d70a053a3e02880b69d1b01746794e8b88d6184a744c407047d3a1e0d08e6a9d0b0b8c1bc4e83848a00ba0adc4df02b53a06258864c902f1e6c40b4e7f833600e40594e7d80aa10ca73dc4630a0939e60d08dc69cef16842d4864c9ceb12942134e738b0a16b272ac0531ca939c6025806b089e025a0aec4df01a60572737c5b9087139b602482a3012539ae06c816e9c970fc47254e69806202ca714c1411c51399e02a84b5086539961738d0e8fd313843f44e6380ba02f26f0c13b1bc1398617380ca9cbf017405f4e2380e203326e3c0d90219361e2a58d7f8d3a0f3c1bc4d7b85ae338a6bbc1df0f52341e00380bc99930a7c153833e998301c4063480d80ba1d2c66f80be901701946834807813e35ea402c0a31b8d1ffe0db8d768fef124c66447e9807235fa39dc4150e751f8e0cb8e228f53028c6c3476d83021db2211c4150845109e20a8426884b1054212415d814605720adc0a302b510ee20b843a8873105c21c415981460562060c0a1018102ee05080ba817b028405e4437882e10da3cfc3b5198102c604f80b08167027c059479b8f521e6a3cac7ff0f291dde3cf87768ec31e7c3b047c1900e1f023bfc8070efd1f3e3f487ce8c7f203431f47e1901a202a3cec7e30f391eee3fb87ba8f7f20143df47c3900a1f82232c7c308c91f063e084648f7f1efc2324e5d8152029c1004e5b834602da671c47d0142338a72cc04b086136ce24d8db28da702a43694171815205c20b6c0a902d905ce054817282eb02a40ba444b8836112a221c41b0885033605380cc9987106c661416f815205ba24fc41d093d112620d8448888b106c2224591883e1642216c419085910ce20c84328863106421840c7814e031a05bc0a5016d394620c8e509b7f10646df4d23814a348a68fc4191a3d395e250851e9aff027c0c080d31afe02ca72ac33f02860c6c0854e538f5a1d12728c057096616a42194bdb89ce2f6a062c1411c560a9c14f8db9018a08da727c2df067d39361738614818b36e405383f1060a0cfc03680c49a6705046994e4b880201a603380689bd30fc4172830880d301a419f4d33821a007404941bd814a06f46f447498f3e1d2204ec0a51a65026e04d80110139392633486ca9c8f15d42464e458d561412174c05f1b910326053806f05d20322721c6690da1390624a84f49abb07cc19f4bdb89ca19323cbc30f01e10cc619887a90f2d1dc6403877096d72f6c0c5819716d52f6e5ed817d17351f666ae87d8885f10642174e0f814e13bc0fb8e0e9c7f38fc5418a7502fe2a9a71fce3f02f606545c94e3f979a06245b44e3d8532020a71dc7450e9b201c3a64e3984d20ab271bc41d08e138d620c8057086138ce01887f48fe30f8c63d47db8fb61fc43d84e3189c6147a707ce0f02dd2e9e5d38ac1031629fa5d3c187033e2e9a717c69b0dd9281e2bb848c815b00c40564a05940a27f437f8a069c5b15c42464e2b80ca38a602380929c4f1b8417586169c4b0f341bd4a6f94de064c0be819714f929be712819f031629ba712ca89030e2dba711c45f0d5238862b185049b170f446c54e1f896e19346ff841f08e1) (ReplayFast.packedGroup 6 0x76e1738ff080c301840ed80bc9fa33f4403e4e8781b23a1c27886d3216b389425d810ca167007c2d784469e6b00d479a50b188a242be0358446a15b16142e04ead9d5a0202676c05f19da3ab473750ab83623ca2854c0dd03c205ba853c3550649429606b813d0221428e2d2859f0c9942861138cc0a13f077482b509d80e216f4223501b88fa406a84dc5a50b3e2f6a780c06319be1edc78080bea13301947068dcea12f137c0bf81589c8b065c2ab84d91c8942560c980b2a06b00f4211442d889a10b2298c4d90f86337c2ab8f3f03ba016c298501b8f6e337c031901b017a131481a4eef80ba3bba21cc05f0871424e2b48488a1232f6c28e4e5782ee395a847c4230fb61402846c12b09a1422e226842e9b77025422281231b7542262828eb99d721f7a843c0df093d421633584bea10707bc660508189c615ac7de502fa05e02c283fc11b19a141f61a386769e8f01cc7a3414986c2052283dcd770e9541e602e8edea0ef061c6bb4d9d80a210ca21bc47b086d28260148017022126d61e4907092fb0de40b940eb936a03ac073897c931b3674059497d81ca2822075c0eb12f9262e20d847081d7262c075898ca0eb05ec7a1507380e21112838c35d081941be09184d2a0db0cec19981509e9f00447a74205840a0c52835c053022241a60148274a0cf156c2425065809610ca831c47d2035418646288d501d223724dac97d135a03a44da505f88ee1212731c1df1cc541763298676a0b7145433586c89cef39dc82cc0570865415e02e8fd100fd12a629584a8a0ab047c104411d824204740175053837212d402a8112a0a3368c242504f806e01f2826c03d015d412e2ee89109aef336c66f847f1aed41262ca84249d633c7466c875900063ac2786c03d1e19411e093802ea08b16f42255043824a00ba820c6bb0cde149205dc05d017540fe39f8810a07b1e644044d81807a3604211479781a61e5a81dc05d00fd3ea6029810a9d8300dc7604cd99e3a287666c87a893f3014c7d4810c93ef27dc2ec85dd143927de4fc85d713ed40e63a580ae9d3f017474f874aa06f07dc6e7503583aa1522819cd0702b140c60cd8e7f205f3404281502d8e9e1d343d787c90846121425085510a4940ae0318438a0530f441774f7f82f23dfa801c74d19be400c05950278252047c04a5025807a3f52811c095012e09f4674502199fe142280fc015016d40761b082aea037018c21b501989de079c2a4450799ba3b5a0aec15d01e20e2c28350178d56141a752c4df1d4940563ed8506a027114424450118eee1f7a807c14308020902806c7db0a05402e0a0804707e20ff42008f0700d2035c76b500983c6031a803c1e31b9d401616f8cdc9d3b3a740b75003800202f2800c1891e8700f40594763826605e406980ef0ec6337c66d8f429fff0a242e14ffd89de05c27fdc02f05060cfa7fcc6930d2a11c27fbc2eb1feb07b40654ff38e6e1cd43308d149fe301c4687473d8d0e1b6209bc653026e1cf433b44c38c82191429d84c2875f0ebc6d64fef8cda36b27f6c6910dd93fae27184709fd300ec0574465882e11927dcc1951f723f0a7f3c3d50de13f962f285fe9beb1d1c6fa4f8b9f1639aa7f1c1a709d2147a7f0c46b0a3d3f7e0368d269fbb15ac7534f2d80663cb27edc4b91d013f660d48e6a9faf00c47eac19501653f4e27481729fa33a7c3a14fcf8342079c7354fcd83de031a7e5c46b0bfd3f2632585ee9f8f17a42f384b3095a19323e5c7610f953f160eb80bc9f87158424244659cde17842324fc18e921f2a7dfc05f1dbf00c476f4fbd8d7e14723dcc47300623c2c3dc4fb99b3602ca3dcc05f0e8a1ee47dc4fbb8eca14227dcc4390ba60ba23e0c4df0f813ede01c80ae9f6b16142234fb388fe07740604fb186ae05327d7ccdf0f753eb62f286169f3719c47cd4fab854a0a741338fa981ae0cfa7d3c4250f661ed43c1874904aa002403f4cef806e33ba7d2c3790d3e11c21bdc69706f5339e67382549f471d2403f4e9383f6031a677ccef0b363a4a7d0c00700f53e7e27684eb1f093e76021859b084d1eee031847d017911963dd84649beb00dc211807d094237d27cdc271064d14c629884c508893e660b98def02dd202e035844710161112679c48119e53e5e0d880b69f2b129476787db1d7d3e4e19e82ee9ec33d843694f8f8f621ed43b487491f1e03ba7c8c5210a3e19ac349864c9f1f001c03e4f5581a63d521e7c69d079e1baa7c6c05d00823cb47298ece9f170f340b94ecf80823b3a7c4c4130bdd3d2e0ee85571e953e1e27984f11f0b16742d1864c9f07017c0198e6f1d5a3cb27c0cebf1e7e1d843ef4f4380ba3d0a7bfc03300ba3cb43a287430ee2337c7a14e0d9c1a02527bec1d71cc53dee3dd87729ef30a142c6824a9eef113c6df4f7580ca393c66481451c553dce09584d49ee319a42d64e4f818e393c6874f6f87960de27b6c4af1e113dae0328e6c9ed307f419f4e4f87a2393a672c04900ca33927b3c49b09a53afe2ab8ebe9ecb06b47b1c0d902e53d860fa8ddb88e2376c0b94f5f89c614727aec7450e9a39a27adc4c9093d3d6619982029eaf091419f4f5583b213840ac4edf831a3b7c7964f5380ae13cc2788e77086539be23d8e6e9abb07d46ae47cd9e1211c2254c491098e12a43e687d29ea3137c0eb877502b1))) (q (ReplayFast.packedGroup 6 0x37c2890d12120cd451e02f8e6e987f15842ad8c3ea28b049408f8fa8a28707dc06346d3834e078c3699141803a031a89fc2a5012544f606c81ab00a60c7c0894ee989e63ba289dc0d902e944e633883269d87190432385b09b7301c46609137089534de6dc8ec28daf1b5c69b513782560cfa89ac6c7037e3692821c065014e33240479042a26704f471551318afa08f285ac12721693a1e0d08e869ea305fc7a84e9980823a621f3c70d07cd427e23f909ea25f11cc7e1413786a204da3fbc0430fed21b60bb886c904f34244135095806242523b1c0330ec544b60218eb4a25700d475a4ebd80e63af276dc4151db539d60208e748c1b163c30650a5808e4292815c47d20553ac61d28eb0a2531ca46c8512780a210ba1d7c66d075d44964bb894d0e1a25e2891c4e9131544866d18424a23f047c103511d89d2069c290511b8d8e443288cc4510915183634f85ee8c07183429940bf8c0602fa85ac123099642d288bc6ed0c2d445602380949cf3011c0a08e789137226c309511383ca0fc411e4df788a237da663c585198d44462b6851e9e4f00f47938e7e9caf40d472b8f42900f10544034dd1835a374272cc44f1cb1443e2298e58a09f017c827510d89d206cc2914f9583223e52885c55709b240c2884c5e50c29378e0238de2a053373c8148dde9a67011c6994cd981a60b5c66c4dbb808a01ac2288dbaa20f03dc01751058a1a11c2881c4750aa61212833c47520cd440602e8f3ea1ff136428250fd88e237ae20e8deaa1f70a647d18d049ec306c427480a5016e005400c8f609eab05e47aa4f4182f23d0287cc44d091543de332867aa1eb03b43a150f380f6095600482549c031064256850b1c0143c620b84d908f21efa742c4f301963a1486f50ef8c2a18641ea85ed21db14fc3764fcf89de3f3a298c47f0a6143ae025844f085d43a60b8817501b2074a873c4771f85439623f80bc9f473e8c3da50e38926133a870c0651b9e012c22984891dc308ac04a481788a6122a347c0651cc90efe1cf8ee086db0efc347836d102e1b6286fc0d902d93a0e20d80751d054376091814ca1b7183c2384bcf96d2077c5e746af8d161aba32bc6570d1617cc35643138cba0c4a71fc0a9014a29be5378e3e9b5719cc0828daa915b03fc45650d988da3634114854aa1af11bc0538d9505e1434e095820899af17d466b80b0a0fb203c3fe86769e4b0bf438b8c629e03196c18943e7869619441c3868b07ce1e9c3564eb186a63a7e33683269acb1cac1af8cea99a703fc0a64cd181fe072256cc0a715b12c1632a907c9163198433d484b87660f2c1bf483f8796185a413c025002619f468e82748f4b3a7c734479590261b6206ac0a501aa2a6212bccd304ad1e1643285dd10e91b0e36185208c1307745cf443b960a22c21f5c7a507d51036018805d072f3d7403f43958bb23c3217bc66705ed0dae1e3840c86170d6419442f786b21a0213cc3590cce0c9a076c47d1e0103560538aed0c12206c1d58609103603b440c8f25061611bc05280130036307417b83d7072e3594417883b06d6434c0498823146a0d34018805d01661d4c3a5879d19be336c3db8d77072a0354352827905920b3c13885fe84f320dc17a8303104e09dc3ca83310f0a1f5413c8cd1109610ec41f843d18510bde4198eb105aa434c41182f70612306206ac11701aa117c05e50d388de02941aa826505a20c9c338866d0bfd3ac6792860901da0294009801b104e3ac451a809304ca0c041644eb19d6230dc01880b30e96337c05d8e5f03aa075c23b8bbb185615c411f4d658ce604246b2460981522e04304818918693fbe7f78b6d03122f7a7f7c17b032a2e72304d0d70c122eea65dcb9102f62f2a45ac1870fff064c5b64609a1a619cc0bb80ed0152029c3048241046e14542b685791b4e19fc7f74609a1a622d40bb90d9002603b4011835308da14843ff8f0704720f1c33980a50c12102c35f82ce8c1311bc01280130036008c20382b9060619fc365869110ae185c42790cd104e182437f8cbaa1b30e5c11690d91e490e5e1cb87f2a1a705dc076846d0152004c011810d0a4619b46b790d321ab43540bd818116314356585818d16d9434e0bb846d0a46147c0118013021a02a405382370ada15e46678da70cfe434c0c08d711749434e6b88b5a916b02a459988a983022e02076c46d01520294076810501fe43545c08bbb1532206c0c48c350a3e08ac2b690d3103d21b643688b509fe22a286cc82f02ae207a86ad0d521af02a40528b8102f62a6286ac0ed01fe206a869c0a715da077c61b50d18e8e01ea456c0a9014a22b2867c79906d92c068678adf03b22c02867c1df03ae2f827f7cd6d187922b60e48231115a0742076c0a5153202a40768b809e4b02a45c040ed861604c4599803901a6060479280ec8f4b1e9433b48ad81fe11b41ab81bf06523fbc339851c90ef061453d486d90da13ec27e88ac90db21b427c8876a0df106c20e906ea19b2114421802e9b2f0d7c3928d96a04f0f4404a8097204e38340a2827d067d432e3328d109aeb35d473747e58ec21f92864cd1d1a26024a863c3a7081d43160ca80b081ab035408b8158a18706a46954e6388fe398a860c64d1bfe107c7f550bf86ae0c9285ec06b012d42ee0318e6ea1730e1c11047658eca141285bc469005d) (q (ReplayFast.packedGroup 6 0x377c17181ed1eea2da20f6c50d00ca031c0fb8ddf05c6029c0f686d79d263dd20f6c4e3007a02ac0e481ed0846128429185fb0d6e1b1487e450d857a10848a88b690842026c22a8065018e1a3c6ef8bb905c60b7c05383031b3611ac27484e704061bc419b8db91a1a17fc28686bf0dad366e20d803d08e2179c2fd85c3089604ac6a0852302ee02cc3a787af225a18945d84d63a33e2c62672cbbd1db62c4a36bcf2117ce2f9436b8be096d300f458a80b30e9e1ebc82149539b3644ba159c11f040507b63da87550166358c0c0819916d107a6153806503da34da04dc2b301360a9c03280c703d248ba04dc2b3013640146ef439582ea05bc0d2837885671a3c1ca808f0566254c2e585d112a234fc4aa439599ca1084347915123fa30ac8ff890b072a18945944395831a0e528ffc5990c4a47fc78651fd9bbe47f45dc523182ea0e740b7522f80ca393a916c6430bdd48ae27481c8a4530d740a6522782ea07425dac8d90e0a23a25b3cb67030e2ed2912c66f0976192c2d84f2d80ba3cb2911c45d11b5425e5ab8edb1955395e2528caa8fef018c3fb4d0784ee15a43a587ab1cad0a86150829b067d31f646985cf11c52fa60eb8d07212d2f465e88193033e2fa25e8cbd1032a31f2910c06b08a2111290fc33d066a05328f0cedb1869444603584511bc5402e20386df1fe50d364c5845884ef15a48f04117869a017472f80bd04ee045a725c4e3037244423b5c2bd06f237b42f485fe87830504725900a822f045c1e0876aa43b1aa42844fd188fe3f42718c5691c61486e06c81a1021548660eb9096a42f0e6c08952158e7630e20fdc2a303f5484e19f82e10612482e1e486169e1700f47854b2b83262caa170c2e1241548460d58e6aa41f15bc247515190164542906c1d50f7542f622890bca4170b9419f5209a1ce366e6cd9024a40f338c303902aa40b05cc06f864ca407005400c8dda9bf7014c00f806d1bf537be6e88f651bde45b2900cedf16652c9e0ca818d164d47fe0c68b58a3fb0b9c3128bc29c2f15ac70b4ba3996607dc5d151fb834a08da8fccff723ef032469b51f5871a31ea5cdc19f030e2e6a8f9c4f508e147c622c848a8803100469b4e55834239528f7c61f18551fb62cd87eca00b01940f69004a3db11fc3df4e6d803a1112725ce4b1cd947ae2bb85209fa301747e8450189b2140260ac62d0c3a30528f4c029002e044a5b0c199033e2d8259bcb3723cf3b6c62151e59db6301a72ac0d91ca9478e76d8a44a3c3138c80d51df9b9638ec7984f0f8b263c3a8eec4250f6a1d546e551db9dd205d28ecc57b091d35260a08d48a3af0b943708618a3ab15d42434e218d4e38828e9cedb192135e601e851d0a4212840bb8d78836713a40d98520a2d70c7c8b5502780ca377c8138dcea2db06b48b64f5f8ad23d7a8cbc593232d4746235849f1bfd43fe2ab90fe9e3301940a38f18a39f166460551cd807a412280bc4a509b2405a8cec0d72339472e14c8ceca393107c123802ea38f072429251c58512171a8e1c4e902e947060df8524a37f0d4c19f4e9989be3a628dbd1b71cb546f606d84baa37715b42718df2a02346cc8088ea4a3733b3c3ed91b2826f045c09b51b7802240228dac0c7003a042c1a98236a367137c25281850a0546c618d810ea35f099408742f38e420bca8d6cdab065219b429241478092051c89f51ab878a102a8d4c3c505dd1fb621287ed0be92f761ee8bdc9f1f00dc0998ecf094a06447c750c18d661aec86051a78ac2316a8d2cecf094a0644810d0210f61468e34f837ca34316fc225519f894a2f7a8cec0d90405466e1878c76a333091c2c85197894241aa8cac6e30d45464e13a802902253d8e0d48f62a32345ec6155183828a460a8c7c24504e946361d582749f270cec7c9518b878e0e9c20446d78ab21b5a06ec0dd005d46267678c06a30f071c1654da39b4644b2899c2a5053a0cfa709c1ab02e507ee0fd8e132265461608f833ea3070c6c7d451818f6e39ba8bfc13d01ae04ba8b3c12522cd45de0ec9176a2fb071428f517b983218d461c5133a266080a8bcc3cb05dd07ee024806503f645e2709c04900ca384c6ae51799c260cfa8bbc17d1bf945d61758e22a2e707dc8a08174a2e336cc017516f89be45ba879c7830e8e43ca078c00d01e145be0bf85029d2313642ab8191094a3a428b6c4e90a451fbe3f785f4a2d703640d58fa8a27713bc89d4f919f2211c28b4c3c70811459e1e68169040545960d490dea2c7065c2ab8e450fb237f28b0c19304413d962748f649a9f158c1ef822096df019403884588edb1db46a7818d03362dba6a7c76d1a9e2c32583c193031a2c1a4b5c96b0ba225b28afc1d32276073a75cc03d03123ae48af4e9380da3a4a8afc4df031214128aec01d02e9456e20d84571071456619e806f1c9d455e0388cc103d2393a8aac07108952f360f18170962b2f340cf819b16292f365e6819916354036252900d1d9d124e24984ba9af302cc6bc842283db0b8c0f680cc8edf3b3c3b78ea4a2a70504715504396323b3c5ef480b811e3fc417191331ee9023e7f882e319820194153880b011e111c222812b1999202e1538ff105c60b7c660841b0d1e01944059137089616bc821515180ca011c8a7c455012d45360cc8bca9d7f065475f514b8bfe11ac28e51498bca) (ReplayFast.packedGroup 6 0x9e21f4c3ed065e0fa292fc335067a054292ed0670f963cfa92dc04b089e01ac04c4b47832a06345a3518b844a462a891c0a922450f9e1da83e6a497167c9254f8b81b23e2a0fdc03d03f546ee0f891baa2ff019c8bf523b8cca124a7b3c12b2475049e0938f669bb702a46ed4eed88323bb2056c0a30159434634c847080130a4c0188fe919aa1d3c00490d0965700d4595525983c6330292bc0630dbe045630b861305aa16dc08a525588fe028466f87bf00163cfa929c56f18e949463a5874f0f6e1ebc81585cb08492fa63e48be90f8d493e3708734a49b00d4149807ea497091c2de919e99cf00d4673903a9fbf39940648fde8b5b192c2d6524991360bb2923c613113638ba922c64b0c8612fa921cd0921ee39f2920d1810f5548fe25a923d80aa422a91dc53d1a813b8619d82ec9b9f373c0328ee0a473067c213523787a61baa91ad19b05dd473e2ca91cea24b0f141e8823e9433449437e87050dee2862919cc4f18b6129459e4da79b4e34627a5c1911e9540c62a890309e63045c798522f89d206b428f40019d7e06547c087df000248ae3aa8fd49c2713cc709497d92fa44320d8c1b11d1d3c5e35f8f16a02f067480b521789de02a44c54be98ee2337c5f4517d8ad245f2901c4b51c9547fe00880751a1610c28fec453212547ee0d78e0ea3df070469551c180de45e40654e7b83ee152a50dc56909c61b1c0e28520942b14e4246458d850a16342e245f59cf617d24bec1c501b2485c7b2408d824610f40a88f670b8a02240468285005d041625e80d9230602a468b804900d225f4082813d067e44cc1228275005e19bc6f5497d897a036468b8e2522d612ec24a897c9427285450d8a130e0a287a50dc7030e36286a50ac7170e2a1bf450a4a75954e29740c28a74a35b46b46578553194946b62aa8559193d328665a8ca10abe32a28cfc5e70b21466e68783d1018d462629b8470a2e706240595171830e02ca24dc49b024e0382872c05d21c919fe332867e9207242417d8902a2bb01c422341598ee205628a9c6c7238145462f28feaa29b068c794514b905e20ac1c18832a25f1b0416451098116021c017502d807a3c340578177205943f60b181ce926704cc4644927924e24cc1c5894aa1c333847a150038f92400c3e3509785760732463c133118d3ebe7d7874aa0870a5c46450378e9a1f24833502785ce44224c6c0391319364e2779172936f0e0c6c9879e936326dc1c589b0a00f235c46a838311b140160a8810a9f6f01c420d80a720e642cc8b84f978e964092709c0d906e6384a7bac07122853dae26886491f913c862c585c29e3719c43264efb83222aaa75dcda11b0213ec7864ead8e961edc8a34e9b83623e5c274801502de05cc1e68e9a946f023c51b4e2b86ae46b2710c1f7019936e6018807d1c763eda6cdc4ef03ee15226aec6a50a11356e2c9914a99cb2f6c2b5851d0e6a12b436e864c988f023c51a4bc1a45614921b4c36902e92e0e8ae80cc96cf13bc0fb816e966b00d459a447b89be05fc710446580be11ec2324b35852e33b2595c05f052e3ab47374b23833a1aac2844b218d564692547c5870bdd1a3e336832c83d306a4747408f811e07a2213c03b0165023e213868f011e438461047e98b5e092c77d844a8daf161c2f786410b59109e347808f084e3082347c6251855109e0258453204d0a9e32486ca84af048c26a421f83f6297c01f8a8e83f700ec01c8b22836b06641878257016503160da8f28811f087c04782b717e6023c062804500ca3ca46ef8dcf0602088c04940c5818a07a63478c3a818b023c02280c500ca07ec7948ddf1b9e0c0415d817705c6024c2468131023e0a9c7b0861d00862d5c72b81e90b32109a153c1cd0ad2080a0fdd1ef018a30e20f4c7b10ed2466c079408f811e2a62062c08f01370afc54c408f8136377c16f808f03d2454a047c0c50e76425c0478a07013503160478dcf0136123411380c5011e373c04d848d04563dac503900703aa00f415e81fb01661d3c3d787e9164107ee8f081ec830306045c9409b8e7630e41538dcf1bbe0b8c16f81fb054e377c17186d7054e011c04d8ddf05c6373c05582bd165607cc7ba4b2ba33a080c0e783371017047c78342a7854e026c39d8dcf03aa2cd45e08c411f2a1dbc5c19037188d0a9e15c82a68fd32e043b78c34854f026c67287e9057a0a9c59947e9807a2c9c059874f0f5e4624592409ba42a026c10fcdcf1bbe087c08f8145245d087e1808e2a81370ae415e808f091a15447238dcf03aa026c098803d043e2c8475d8b2b1625087e01e82a70fd202cc3a8877d18022eac60783df043d1fa60c6819917510a9e01e912d0f6a1d54059818d2299026e0478dcf1c3a00f404d84e9054e05dc059874f0f5e44b45f942a79bbe0b8c03280a70fd20a9c90180928fd3373c6ef82df1ab9026e0ea803d013602cc3a787af225a1fa4592409b960e2d9a047c09b0842023c4058454964344b45904b0f83c647ea586c645161d023e04784210136115478d8cc103c6075459987e9986e1fa45c0450d86ce0cfa0f6cd5b030e067c586408fa42a143403280c703ee07b404d842108aa023c40582bd01562c1c0e48f0d16d31764469450d83da00f43478c2b015e1d343e490670c4a32ca0f6c09b084207b4047845483db0ae415e850d1d26)))) (q (q (ReplayFast.packedGroup 6 0x101c0a6443b853636b4338896c87e30f0c1518f33078609b414d835707e233344b5429b878610ec14d845707e2498222bc43b07860a8c799443b90da10ec2c983c304be0c0c496888308ae441c4528089087e46fc03b83c70195220e2c985d71105115e22b8fb0877303fc1dc49bd83a6470c0e449bb97b6147a3c8c9bb0f2229540c58a648f23060c3c849bb833207b2436c9550bb6242a314c3290c8a038222bc3c30b2624b41f891bf05120ae4137828b045209144fb8dab20b208bc15b8407046a10ec1ab848d137a115c1948d6f1c56191432086430dd61704741843d01c240644368629132e26fc6468cbf197a26ec5b149bf8c4618dc653486d98f618b463b462990da18a490a819f03322d2a314c629158616545554629833a29ac3148a6090db2d845368ac5158e26ec556443b8b260f0c6d583570036004c01280a508da22b4432905905720c0c4fb892d137e0ca46b786410a4638fc11a83f1080e123443691bf08ae1bac21d8c7b16c22b1222bc5bf0fce115a4dfc8ad08de11b41e18dab06ae0c8c4de8e3f0a3e148c39690710d960ce432392130b8526f611a892f8282123422e48759c7e206a1e1c0d50785219643a85db10c90f0e1e1892e93371bd463d492f860e42fc1ab83270c8609e489c892d0b8a106c4fb843f1ef2441a1e1c357217e03fc07b81031d6209e489c83c31f76229449645cf939a173c4d448a5850a266a451c4190836116445185cb11490f0e23485ff0785220e44185d911750f0e69582d080d30d5c1e1806920fe0c9a496c92d140624bc510499b8516441a3f6c1970d561fb20b4c03123bd01a61e18357137e266c0b480691a510a3627f84fd12b105a673587f306ae0f0c1bc833f137a10244df899b06ee05a4320832902063a0c150869f0c8e35fc7ab828d0c2e1702735c357078626f41818408937f41fc6d649bd845208bc4cdd2870786266c73583769337119c7ec4999a20e119c7358b9c932f265c4cc89bd0a5e271a4ccc52d0a5626fa4cbc999132e14a44cd528f80de031a946c06f05be0332945c0f7020636ac88390cd107a2074944c4fb18e54a1e1ab83c3065241fe320837890031fe446f84f911b91fe6473895d09f6259a3f3c28d0b7e453a3e8c43d09a5159e3fc88010fa21f9c83f88fb11a213ec2b349bb8d56067425289baa20f040c8834fbb84fe3eea942cfff08953cc601b847f081a3b6c79880b2809f013c05b4f318e9e1d1c3a58cdf00623cc2941d01b0e8536d62fd86ce8c1f11ac2a78db50c1e0f4c2b786eaa45717b42384ddd9b26377406547dfa4561f7a7c0c1911f013f460ee8fd0a503338479f527f88fa418c92b84c508d63a9a683c4e31a0d477601b91dca04f179406482e7204e354c0658617199e17fa08ac06308fa04528f9c67b1a1219842ff50cf84ca49926eac8e51baa3f0e2eb88e09f7709ec0174dd591ca37542ee88d29bab23946ea8b0511a937561aa867104da174446d88e30502354c2c282af089e16c26a8c6990dd133f627186bf210214842508177100d33de2268a3e95a7029c67b46098ac23eec7e142599982031c03684d484a72c045b6860915a5001612c800504a50c4e5e7831319fa1aac6918c3499fb0afc61c4bcf85763072500c41b083211624ffc4b91b3916262c4824a8fd7192c32384f48beb375c3f585f48abb158c2ae8ca88fdb33f43f687b108c637523f6c0430fd927b639785808b1f00b4125864b0c8e163c8f949738c96190c25d49478ba6172c4f649399fe60c22497c5d3140124b62ee85d10bae27fa349cbcf15b50c4e8618d2305760afc07180a512e635144a386930d9e0bd4189892d0da249fc4288ff8925b1984336892e86271b3c3798341125a1b443348661127625b43cf83831aa20c4a496c6cf0de61a1449683b50f3e0e0c86787a0925b20c47fc4693928e348c15d82bf0d9e1bcc8618d4505ea038c052892d0d2624e487dc5dd120d1a4e34985dd12091a4e33686d10d2a1a4c23889b78bba209249cc34b136d24b615b82bb24ca251c1a58d23057e1b3c37990c31a8a0bd407185d71a7a24e449689b78caa26da4a3cd2305760afc15b90fb060e4a044a485d71a7a251a87dcd2305760afc15b90fb0d9e242439589150bae34f448850fb9a460aec15f90fb250217744a444419b6600bc220812d09a94a06367927f8e52123287dcd2305760afc367872d091939ce03c815092e739cc4ba82bf056e255c87d89170bae17444b7897302a61614140844d0b8943ee87d8e7392ae0adc15f8e73122e49fc4b98d3f0b9625ba93fc36305020abc2288d6b0c863452739ce730bb225ba739c6631ce6174c4b950fb8bba25d27ecc37706f203642798dda9f4b00dc87d47cd88323e7c3e641f989de3f647b181f905823e925f4c47717d2439a93ec03d24a245ca6c3c4ef227648446c3527b83d607c4899407d822e01f293cc29708193ace0188eb3205549de2f28efca4eb185c30982890b8917de2718e67096a10648be8f5f1dfa19a47fc85f70d9537d63d68df4a4e305ec9385273a0da0aca938cd770e9641d2937d01b08d603b2885c4a5221549b617580cca4d7125c24a8172a4d345cc0c4907aa25740ec3d3c7450f5a44aa32bc711070e0f943d38656a4cf1a2c356903da07a0dba932c3551d3d498e3088d0ca4c30d5419f43ed84ca) (q (ReplayFast.packedGroup 6 0x7b662690df1a56392c27d852f03d905c619c8409045208bc86f824508161cac39086f3046a082c0b8825d04da3d1c194832f0a9a134c24c854a865f437c6958a2318e90ca629382570a5109b6866802f014a436442b851f103e14b44dd425d90520be4412417186720a1c86b8ffb20de20f44288825108214a42b38962811702241ab829b010e0ce4204822f045208d40348dab0a4a022c33382791b2e0ca486f817104ba0cbc146826c865f091419c828721ae0fc2136c26d071a2e4c0ab88ed05f223aa136c90705f2247212ec29b183105c61ab829b010e0ce42048069045208bc11a8dab0a4a022449e81710ff209720b8c357010e022c333832904f209140b8891684bb07b40ab88fe82e303dc081885510a600bc17c89cd1245022e0458069127601a487d408b81160d5c14d808706721024044840b0de608a412e84ff0cb20e343458171101e20243fe8799065e09b414d8357010e0ce4204822911f90cbe1de8d8884db258c82e832f06de055c475425d86ae0a6c0438339081208a447f8089122e01a414d8357010e0ce42048229045e08d46d5852504ba437c47b425d86ae0ca4338896f0bb625d20f6cb8b21be05b480f8648811736ac4ae83570536021c19c8409045e08d46d5852512b202241ab829b010e0ce420586f3081208bc11480691b5613f404589db141e0ef40ab838d0d160dbc5c9879b21be2044194864f02e1022e04484fd06ae0a6c043833908161bcc204822900d236ac328808b069e176c2ea81ed20fa05c20f6cdab06ae22444478a0b141a19c4452832882e30e34357408b93a627941de8157071a1a2c81e86ae81130bdc04483570536021c19c8409045e24da044c3570536021c19c8409045e19c4194814101aa0bdc4dc843b14022292043c2f702e20ee4385862903da0a6c0448357055634bc045808701220974434886b005d023604685cf1395023604689a50b9a269a046c5d50bb62722044c17107721c2c0f68a211b560d5c0448671227209b4194408983da05c41dc870b087624fc1e1829b1b560d5c4fb85af011a42fc1938e7d125e190c04485c50836280a046c1ed02e20ee438585af13ee10ec8df83c714420f0c6d5835720b2023419487910c86170c2e2843d0c2e11ac2a7814d029e08d41fa8049217a271c3ff408d927e05c43148a2107860a6c0348dab06ae24bc11a8089011916be4328846811b0c8c081835707e2472401685af011a26fa497c731125e103a436c43f239109b6081826304da10ec6a985850b8626a46aa841b01aa25c4436842e9337239c47486f511c9194e3298659139d1c2e1178cd087730ee4385899b046a348c715499b8e16348c7d84963869e4172385c70b06ae3a7c16286cf0e5624fe0f68357075e3e6c47ccfc311c91c2e0f683c3053623e4207822f1b562374207822f046a239c33e88df09f232bc38586f913a123e60b88dc50dfe34ac47c493791c223942ed88d291f30d5c6e2814c8dff03fc0e64171a37e0f1c03483570dfe11ac47c81708dff0d5c37f88f9845e334a3ffc9c31382176c4d146ff80d246fc1e3816d06ae437c1948671002a35bc14d85ff016e0b3a0f6d1bf078e01a41ab817703da08d437f90df02991bfe0f682350ffe46fc0bb8f2920d907b60bb91bf078e01a40f686ff21be23e43ffc9370ffe05f40c38a808fff1ffc538493799762a5a28fc46d0a3d240661f8bde87e30c8c07b8103220e4724233846920de0fc247cc6ff02ee34aa37fcfb103db05dc8df83c7078601a46d5835703da0ca46b78e2b0c8a0a3437f816d1ffa005405b8cc50a5231d4560819916b91bfe0bb8e2b217e013c0c0428d82ee0a343fc4649989a2cfc0cc8aa08a5f061c55044fb989a067c0c58a7283db01a414d83c3144246fc1e383f503da19f40bb90df1b5614bc86c854d20de192427d86ff11ee3fe46ac48f782ee24f43fc815717391bfe27e86ff071a24ec3858cae8dff13f463d8b930e16055c49d46498cfa24dc4b289690a9613b46ac8967071a266a297c17721be14bc69689ba8a5f14a466286450c921b34297893712b223ec4b3815709fe0e345c9452f89f614b449f897902ae0e345c844fb91ee23f448084fb0dfe32ba294c52f12c6240429488f893772e9c63a41ed82ee36ac1ab85250cda3a7c0f68247137507b66d580cb028207b46fc4a239572061c5cf49638a5614b44b141ed86ae05dc6d585251d3e19b40f68fe10cfa11b434a84e517b6441c36590a30b2201dc21f82b113ed28861e291be9423031c1764a0386ae42fc19391070c86092a4e6c3c5050e46fa314c35701ee18a24e3d1ad1941271603a91a092c30354017479186ae38ac11a814c83db119c28f41818f2225840f6819b030125863c88a748a5f25a44b0852f11f51c3e4e2870f0dee271a4e2c9cf0e2a27124dfd1d10c2d0a6e17b829a9373268443585d3114a26e24d4c5bf0bca0f0c30b443b887617742e889a6887726a42e989cc82a3050422e4089811205421f8c49f0d4619321e1c3c9237d0a6e1e183f1053609c4825843a92e303dc8e4910712d7106c2e244578ba625c221dc43b08ad21b62c288a5087e17120a8c23502a1115e1f8829b07860d5c12f82710572211c45d89cb13ee24b422b88a5220e10fc2e285c70bd6484a22bc29b00d228441ab8d6f14460e3463b862d18f6) (ReplayFast.packedGroup 6 0x17744284c3f88320064010841b187e209420c80190042106c2458459012634443318cd18bb22122442c391070e22125c9c41f08322e4a0dac03f0369329e65390988d8706fc36143a587920e921a2c3451ae532fe2298cf6994f373c2444b8589c645f24aec03d084923f622988fc8e4f1c9c4ae454189321502179c3c905e522f635288bc968f11f492b4b43828646d2584c06f1bf529de0cb8d4e9183107c20d8d6a917b30f45a38a771071227e46085cb11791f3e0ef8b6c8f1f1f3c3c746f58dea21620ecc1d917091bd644f88550dea30f244fcd21161230f437b889e9613329c42a4aa5873a35fa540c3d521d929de5408a0094bf297c4548aa5030629da52fcb431612061c52f4cbd8cc22e9a365c66b0832107425d439b8cda1a5c1cd86ca91671c6c4594cbb8c5a30f2653c711187916ce33885b2994311a4560c3c52415044e33581129107220c5604c8d88320064010841b187f453c8ad422f845e024a45fc8bf0bae22e25d3c6911bd51bd637a88509727198c2d84b918cc617fa5aec70510b122ce38b88b2968f21443848854962f077479d4b15a3663d041078ea48b93337c3db920685370a6c84a428185021722563c7591bea1d6a446c88707162232560c87f0bba22ea556c38318f509460068250955700f49288f42954f10648ad4a97853219fa544ce8d150b33846e54a83837602da0aec18300820572540c0190042432233bcb5b033632ba1a8c0a709da48aa137c297225504e612f826f005d046608c8351027219da4d9c3371b0926c64d88383072226ca53ec199084d29d605484e91e990a9e32282a694e7157c90e4a6b88f2018c0ee80bd1e9237f2532c10f237a042a530c05d1e75295e268921709a5295602e8ec0944713642aa908e938318ec31b8c6281bb270406e8193032e063c5324a219276354c3094a1f894a408473a4a0f89b2066c8444a0d8b723aca505c299213d28166448639189d280e19c85c5113527ce434843093cb17142e3858b13c31b9c30b49db876227224e9c5b1057216aa453c8470bae229a4e8c1230fa1273e9408dbc86d720541b548a386c2228a4e5c6910cc21c7436549c98a363aba4e1c3d705fa240a4e0cb1501ba295c0ce8a88937f1a5c368493194b60644550450786660cd419b850681bb03745a38931154d037658a8a8280cf02a403380dc937313bc73d49a9885219bc28589a7892a12ea4d2c3c7078a032a1f2c71105fa0f924d1c5fd1c850f3628d85b486f70d8408e9109029d05860b083cd06f526661d690ce92fb0994853430786b60c1c205497186b60c1c204496f86a60e8c204496389c614824b0c29920ad21c601180130215022604488a910e1257629b852e927f0d4c1d1840a927b20548b4493b8c260a2430b49318322065c52e492f8b1a171420f802e8fcb1f9429949238bca184a48ec4af1c3d23f6025842e91ef064c5c848a583263072451c27d0955148e2738ff90a451b0e2bc86c2912343ac25684b31cb201ac22784e71f6a1932447cd0921ee10ca43cc4ad17b63e4243bce531c7921ce5ed84ad1bfe3bf2438cb5303122c2a437c3370666081a435c055096a25f2434cf9f24ed21961a9835b04e9218e35886b91bd5215e01b8fa682bb034c26f84a51d9e1eac3d88cdb0ed233fc0ae484186720ccc158480f807a1b1c78785fe8a831504846480d8bca47ca3e5c477017a1f2c873480189b217523ffc2a106111ff629982d50daa185a3fcc63b0c5e313415f8c768f9b04cc5a2479b88ba42723cccee303c6068474247918a8233023b6ce6303be1384069815982b21d623abc56b19f91d062268ef68db300f436c470da336080a385c05d1f49111e03a85bf088d1b6607690388d5f19ac346c495097d19fe02e903b0eae33ca289c5170a26146c7044667a12e3a3a32cc4b31c01194e10183d50c32192630b858b0b8918a624682e71fe2409a2f1c05f00ff43d403f45db88ba41ca2eac0a123d9173e46982fd11b116be409868d0e82178c36c456786be1cbc33f452f879238ba294c31f00a6464a28fc3d11d4512ae1e891848923124407484aa874b1c841d2840a8617199c18544fd82c23662096c12d208d0e8633289e086f70e841bd427f84fe099a27dd1871d1d12a609988ce87e3178424087c4878703b43a543b999c243921b7c6df1c350d5e0bd81d711a10d3e4068dca865f0bbc065432993e6281437d870d0e26287a174c03123950a6e71d82e8851b113468f427b83763a3a136c931070624f2135c5a30f9909764b289670dea25a20f6c45302a505c637a89188207040c5428efb14bd046e3b6811b14fa29940bc8a888237046c6b08a56823706440bf8a548207040c5a5818d17a9040e0ca819b162d021e01c808681e711bc85b408b851a2002044ca6310ee2ada043c19b1cfe3c8c079406987460a6c1ab80870672102411a8229045e01a4044808b217e0a740a7408b9b56149413d827f01c6040c07b82f701160a344b08d2b004e2adc4cc81872515022e06a8fbb20de21bc431887910e621c432984f9023612a2044c08700d20a041ab8e9f1ade35a414e826b01ee03544518fba80d30d5c14d8087067210241178229046a102c0348dab0112022c74f8d6f0e42091408180f721be05c462681ed04ba14a4194906f00ea09b212ecb8d0316061c6328d231545))) (q (q (ReplayFast.packedGroup 6 0x2a9a0b0c281106a1c6c61e8095003202dc1d8827902c2198410b4279812a006405b83b105f60e0c1da4217850220d404a841f083a313432683830d2e20c2108c281106a025400c8205016e0ec417a82b7057e084413c86cf1396198441686f310b226fc368848d077620c43428348840b0a0404a841f083a0b7417a8835042219841798c3d0e3a123442c83bb0c9a218c35a86850d2e20c41a4882d06b20c9c10282a3154d0846016802b003200848668281106a0bd404a88510e3230f40b0882d0cda2e9c39b4161850220d4428834b0e32025458288031aae08443cf88211062058440e8217071e0fa21a4c3830f3e31c463b87a10c3e1e5216ec281106a0d2461e848d05ba02541d88385189a0ed6638863510c631da1c2c09505ba0d2461e838510c602541d888310d2e26fc4d186611092175c42842fb812a20c41df82fb10510e161a48c3d012a218c04a8383105a2664102c20519a220921a4c281069222cc41a4349812a1984179c30510890b7616e802d0056006401090cd05e60c1461e8095083e107435a4305850220d404a8707174e2162179c281106a025435e871b18790b7604a846700563e6416e8281012a00b400c8021005608f46e08831106a207486683850d964a2441e42dd94de2072169c7211369009e20f841b004e1702154c66110a10a0604a82a90d220a04147841f083a1934334866111050aa61548c3d012a216437e8d6510a10aa614080950e56334a140c095104a0aa4179828110b22134169872b07d50b4e04a8c3d0dfa346c42842a9904a009c65082a906b60254234841f0042106c3908fed08223f3446186c2855311a420f841b060a1b0a074cc0d0b72301204ac09505ee03a2102c2710551025604a8cd3104906ee32a820481d306ec0748850837702544db40e9812a06ec16986630032008407442d3954e280424541bb83760254016801904ea11a42ff8c3f05a60d245ff42d3812a0ed20ddc095005a006413a84690bfe06ec1c08c3f05ba0d7c6cb86f50e5e0b3c05b918b05a60ed6412882d049e2122169c4690bfe0b4c1a4cce110a90b4e233854b004200b400c802b18222164866852d104106ee42a846903760b4c5c985ff091a025461f841f083a106c45e87230e5e0b7462683b50c9a193c01385c1113e0d2443f85cb11010d261a4894711310d2634388bd0de60d241dd83e50f421e8c40987e10e7a1ab430285f31171009e2348019004e0084015841b127624bc30943b5987e11a42338019111a1a8a16ec82505fa20d2169c095191906ee04a802d003209d43318021191a122c50080e99a22024a04ac85501d202541348ce0812b025407485f11109025604a83b704fa30fc78f409581d2215404a8cf319c102561698337012a0edc42a88bd0e660f4c39c80e90be209f461f802103750b4e1db827d187e0aaa04ac0e9012a0eac2f88265187e006444442a9883e10642d9409586aa03a42f883b704fa30fc00c802104ca25f41f682a905a6031469190c3016e1bfc04a82dd078a25ba16ec4f910aa22f439c84550afd03a623486510bfe03a416e83551f350b76234865110aa22f441c85ff19e61ccc0748d7f10be13e40748c71187e1c943fc82c881d30edc42a88bd107211a432885ff19e61ccc1e9841b083e0b7439c87250de609f461f841d004228447018cf70db603a41da888b0766352c303866f1c7201e432b43b5883e107478d40e98a7e2a9415583ab1116089c1c088bd0de6107c20e833706c2080c32681551c7219bc03c80e910620ed493340e990ba221c44e889501d2224a0ddca110a7e30fc45182cd076606bc0dd820291470064446c39d111302dc1664885987e0b2a42fc885111920e61db827d187e3c7c392c26908d217fc328c4f9187e4642303c27d0042181a27cc4190836122c27c84588c0f228c50844f9883610742468855117a15bc26783b704fa122c27c8e470de630fc20c807901221944155836306aa222c30392250caf21442e888af111222ac074885e8c0f0edc13e8c3f0ca20aac1b184f90c0d19461db827d09f2215445e848d187e11a432b86130e46194232bd02905e119461db827d09f209a4303c8bf0b96174445d44f9883e25aa1dbc469076e185c140884d0b96212467983eb8ba221421dbc855117a0edc392885107d611a420f841b0d850fae3288281883e106c14043b790aa22f461f8469005a0064010802b106a20a417d83eb09f20edc46087230c2a213424690cd0c0e31642ad8c6a876f20a417d83b708d2107c20d88510cae1b0e6b586148caf0d2c76388310cae212466386518ba2213227cc8bd08aa20e21f5cc3f105220d417d8855117a107c20e83eb0dbe1b7432684f90ae62f2227cc83505f622f461f8467005a0064010802b0e7243344608665109a147441e860709f231a21f5c829106a0bec1db88bd004230fc2348467005a00640158d1f1bca0fac86688c10c2a213476386071062316463583870aa631343618c6887d722f4379872310a219441a583ea9a3f30fc5e444559bb2106420d8454868f0b040e64119866e0cf415840e981d20462102c347040a2c12445c65b0ca2222a67ec6710b6133de20e841b1c0933ce1348b92987f106420d8c3f23e22a9a61fc41b083e30fc6b5884d054617442e5885117262122670c5f3109130fe4128c3f19a7) (ReplayFast.packedGroup 6 0xa6414b8bf690a300dc7d18424906b0ce46a9889a8f7315f411d460985862d121c7c8350f720e3a2b2cfdb1df10e3e1c78a3488e7066460e438f8c5e0e3a22ac195031a2d4a1c7c625071d0ebe0ca818d16bd0e3e1d78c3905720e3a1d7c3af1872115461d838f0b4e11cc3ca89c08a5b18f463d44738a5a20d431d8c4d08e6067c62d44738bca20d41e180b088ab0e3c22a85a71d9221441c782c308e63c6442c44738f2a17942418bbb081e1d9443186a3106619542c189450aca2c0a22ac63b18c20e3c41a84730a5a115462685e51d9212842d391a7032626342ff86a50c122bd444a8b3e913348d468748959d9212e403280a70bca169c02486070d9a3f6c7138247239216cc07e8274912712fc3e5c66b0bfd14b6161838e88ab2eec78c8af2875f30841d7917b106a14b435f89c0875f20841d78bbb112a115431d883515560e3c633927d1db6067c5c78b41189a05048b544558c76306c1c788351556067c1618c4c875f20d41d7889318490ebe44a8455184620d4031925d08e62fa42b090e70f9606543e381d5131a337c3db8ce320c640ac16a84c50b6e2cb431d8b87075e314a22ac83512a6310441a806324ba254c31d863708aa319244ac8951776214442c8f19071d2256610883512a6202a449c953188512de25b8f6c90d712d44358dee911b1a8c84d8794911702a427484708f473d5453843af875e13bc3d14889a0361d0c3fa48878dc60452280c5530a01221600a90688fe317a43f848398bce4662365c285125d186e24c84ce8b931afc3ca85790b4616742149090875f153c235861a871f20d45f987b9071e0ebc312803b08e6367c2a98c3b0d9630da1d7c5c910490e3e1c78c34872f28dc57f438f875e20e4412839708e600ec6cf8637187a10841c787948a5712b47c286db0e621cd42028680875f00ec2958f1100760eba295c63b1e26313a1d7c52b075d18260ca86089107164c4ae415982b21eea440c4e708e117266238aec815f00ec81b80ae8a5711cc6cf80af0e96337c3dd87b720c614ac2e48c830d96321a43fc6b10e6521e66ae85fe90df19cc25f48638a2217fa41ac8351531217e2748e9c90bb037c0ba48598c762bca42ac13300663f42428c63b18c121367478c02909318ec51848458b324482137c03704dd20f66ff847086df1e841b74835906a20e63178c38906b0afc4124251807e06741878251061e3a52418c27b059520b602282c7039a02da414c63b167911a6031846888ab115463148258c763062410c63b182d207631d8af090271794076480b8c76316a402c141235e34ca401d1b113f11fe68548e548fe313b423847e181b2476c6bf8d4b227a125490847c187aa3eb23d1d13b242235fa3d0c4ed0bda11c23cfc13314c50fa605283e88f2b1794769477582662cb23b2c6f518c60f7c626473d814a18122adc5650ab6304a2fac6ab032e17d21a9c35306491cae0d4872581b23e2c2f1471d82663f4238dcd9d13fe3a0238cc13316a51bfe2f284708c5730643158c3a8deb0f6c3f846dd99ea11c2051c0a30f811b2e23980af1b3e1d2c2a8926e8273181c27a4019803204e2033c01900cd0d4600c83508d87006477545238032148a1bdc01906f509fe00c827e8d7b006488246bb80323a8228fc0190a3d04b600c812c83f300640fc46b580323eea08ec01902391ace00c91068d470064569444180321102342c0191e71195e00c91888cab00648a8465180323bfa30fc01921b5181e00c8ff88c0b00647f545f380323fea2f1c0191bb516ce00c8faa8abf00646784471803211c2133c01904cd00be00c802e8a87150c17d452d88e636046d0902d094215446ad45038b323c3227cc2850b8911a650e8ed888cf129428144558bca2d1a221c6a90abe1d9482f415b8eea056a20fc8691b391076350837c8837006472880a7086210bc2d085130cb221e220cc5931d95060e0c1876c88070f243908fec87db1394256908687d7138c7ee43e99b7e070c7768e6687cb3f0488143bb8c8a13d21dbc1a121bd0cae339835506550ed61d68e9e875f28f40478af8871f15441c786bf0b3a168c5ed851d095a3e145dd83af080e1a0439c43af88061cd436d83978c4a30ea1c7c5510d7e156c1c790810cde30842ce84ad19ca193420186dd0d021cc21c7c5930d7e320c2d3859d0b4630245ed803b0a3a148425084b502ee2d5415e80b318ea1d3c18781b501e31d9c078438583be11fc0c48f3a86b3316c1898ab6869719bc70a420789be2012094c01901b201347b1816f1f16081c437811f025238946d8810a8693018c23e8f5100063cf2182c86f1016081a145cdef0d8e45b2142c019050a0a2c01742fb803238bc86886ec85e7113422291ff08850b7614c829717f90aa60188396854700c42f14281832a2c5a0ddc24f037509e613e8614842f395c5ab4211866e382a0b0ca49012b2f8c0998b56805b2c946038edb152100ae81f86ac80432dac6384019803230f41408095106a008438b8cbd10a1008600c8c3d05022d7441a4019803217440104019803202543948850804f19b432640218032025438f8027109900661408835005a0064010802b219a058404a83050e320aa20b0cc3d012a058435986bb1bd5081634886611d8905861028211005a00ac00c8021219a02dc04a848d02c220b41d789990126)) (q (ReplayFast.packedGroup 6 0x29402280f1089e27ca078c5e5014a262c15f806b21d6113c24a8ad1088902be295802d07fe29d421780af08ce03c42038f13159d101e0bd8f0d1126166431b8ae681e300f47888ad6815f10bc2b0852b07fe02bc233842f14ea00b407885c915f102be21780af057a110c40e40af88ce10bc29583ff14ea00b4078840715c202bc57e40f195ba2b5c5b68adb21d639647bb803b030e12842c980f11599119e529842f87fe10bc54c84670eae3c4c31b8c0e88cf2a64217852b07fe29d423385e5101e11dc789876903ae05ec80188930ab6417a3b4c47716ea2dec0c981dd2006419a233ca99085e14ac1ff8a75005a2db42f2880f1e262ebc5d4818720f63d0a217c3ff085e2a642338c210b9314ac53a802d0caa3ddc2218b071461119e29583ff085e2a6453a840708ce3fa45bb817b0161119e3a5846702f635dc641446794ea2e52203c02d0a560ffc53a82011eee110c4488b0703923d34129886087ff101c1ff84670b922bbc01e8fd50e9e2b8c3d78eb48087010c42243ff880e0ffc2b0c44315f10ffe29583ff080e00b42b08af88b93101c5294467880e00b456f43ff880e2ba41ff852a880f10bc2038c352412119a2bcc0471185119e87387c90f5a44b45484407885e101c2218c8108ee2aa42338c02880f14ac203802d184215862f2804b089e485c53781cf103627ca283c0250b1d101e203852b07fe3202203c52b080e0ffc6014407885e101c23b846780763ee2203c42f0ac214ac016857f15522ae420381dd1cba21f2221c52b089e111c15e8eab19d239c2217c02d1775101e03585e5009643ac72c844f1dfa168c22284951f0e12fc6d98cc509a2073c19b8f0687ff01ac875844f088a350c75543f38ac6075c80843c18eca236210fc335081107ee02190511d6903161c78c54805b00b40228f2902ee0b1c06281bd229a0afc05285e50a56262c55384d703f6087c14fcc570c72329210fc21f180e30045718443181d087e502863b008631349198c6308461ec43b48cff14e62e2c3cb8b3e83f717944c5806b03d613ac2b991490dbe0a248118923044627442a641eb8bca262c4ae85ff0d6207964b784f5093227120dcce750fb6119a016cc2b005a10bc0f28a53005b14ac016806b085e06e40f582bd138107ae36381bf226a29d43ca857907fe410439a87390b623444370904521a608ea0dcc2c9085e14ac01681eb037229d414f821f078207ec7888bf2878318dc54e421f843e297c55480b30e96320c6bb8b9483d701ac2f286552376008c0098025078204fc0f58ebc8783141c664921305c21f9a14fc7950af21afc203829f0e720cdc3318680853f1e542bc86bf080e0fcc39c82090cc6344474441b980d6011c0a081b91c52141c14f8f07004600a406b83c083cb2be47898ae2805b00b454c852b085e24e415e81e48a3f062483d900083cb079440589b70b3218ec7868189171107960f2863b246636020f2c1a5008e0504743921b1cf2036471281e503c20c6424989c5067d00b654c852b085e172401688290a3e2b9456a87c115ed147e28f850315c520a6217852b15322be4016cc21005a20a4826874f0f5e00f431d8eb517f520a623b89b70b323aea016c06b005a3c4c603402d807a30740cf80b30e9e1d343d787c9005a18dc75a905f220638a46078551201630222e4c52b153224e42e4880b1db620a473c84a11b0126de31d8bf88b9301ac2e4904d0e9e1ebc016d12d005924e62178c208b93011c0a08507136d14ae1c78c28889306245be442f927210bc227806b21d6111422384ad08922aac89a82c8885f24e41c78c27009610bc31b8c98885f1e542e485790d7e168c295842e92732a9c49c4ad1888e2aae6a1925b05560cdc2684aa79cb243ac227806b088a16741a58de3082524e649c8aa5871e323a49cc38f127229e631d8c5494e307440c0881a90bf179477e886910bd24e61c7844918510fce17286e107e624e2144c5730511224e3ca85931e190a262f28df10dbe248c144912505d914063e48dd70a011f060c385028a3f067c0c48ad08783050402383c1046e147c3e08ed68ddb3b0c41a86ed1441217e2758893086506d619686730b464192078c30f14fa06d4078874e8f53069c42f46b58d6a0aaa0c5c18b0f5105760ae8c4c947b13bc7d68d7f21d128de02a898c9463072440d4a1d88d235dc0018eb69403062c53c49ff881e23ca3e7c1dd0f9d27e62978616829304640a449cb881e242226ac12d09a926d64da8e7c937f078c1db49b781b2068478341f183e237ca4dac6071fb51b763d086dc93470f8c2b18220933345cc7ea8b6c931b3f6c219438f871e30aa4aecec312b925f66178c2d183e2ee47ca8b3092df13d42c7849d005d25ae1618eaf1d9125763f584f50c8a16c24a9c6e30db616024a3c0db01b213d2497c6910e3e1b32488c82305fa20ca461c0a901b200ba128c71f1fd90216042877f04a123060e988d312fa235245fd2490c2922f62ff83bb8c0e0eec36648bb81523e1c2384217842e321222bc5dd08ad1ace638876517ba2f1a123c24700a6029c58491c904ea1acc07c80fd10051abe6ce86af0bfd22e648885d7122922ae4558916916736742ff88af8cd6181c36648ab920a0e2c48348a38b1e00bc44fc49d01c1225644a8a32913b2adc55484a514c521462cc8850912b) (ReplayFast.packedGroup 6 0x2141c9800d0bca448c03a802d057e2254156845d00e20294223909d20e62684125849b016a00ba062c00d0726070c0528f4d0bca448c20e807518e200b415f8895055a0084042c45d014a179484e89e31c6e0e344fd402188ba2682006c02d00ea290c2a9807517e200340f2802100ea00b42e488950726014401a807518e22bac81d8745185a0214598400d83ca00842e4800d072602942f280f110d222ca006c0c5005a00842e481e500ea22541c980a51e9a1fac2f2803500ea31c4575903b0e8a1dc40068ce70b260f92006c00d185a2dfc0c58c2e83cb00b401085c900ea225460f8aeb00ba2142010c0c50b9207ac1248075005a225415681e521060ef40e68021049d07961c9805107120792124c39300a201d40168895055a34b40f283bd0d66272a0f2c39300e202947a6807503ca15fc34d860706520f7a0f5c2490726031401685c9055a13ac84181ea89d701d42e480c5005a225415681cd12fa00841de824f8d66103c4cf4249872601d42e4802d112a0ab46968249077a1acc207845d13d10926062824f0725031606282490725031603a80c5183e09bc57540c5872602947a68075049203121efc6b3081e271c4f540c5a36e13bc861897c80eb0e4c15f863b018a13ac31d8393005a01d415f8a3880eb0e4c0528f4d0bca01d427284e707be01447c2886308650f7e1c9802d057e0ab414b83de8b1f1a841bc44eb87260afc4db43bd872602947a684eb0f42179436f83bd0c2601447c285bd0e36217a03ac393057e01d44db4389a36e0e2203ac393058e01d22a9c2c707251406099805d1e9513fe280910280eb0e4c03a838f057e29e203ac02d0b9201d442444079afe20fc1bc438980e202947a68d2d23f2032419b88a2865317947138e06825b1c4c1c38c7a80eb1724096807507262704078c5e5014a3d3427587a122921b7c309893b0b7a0bb432683c50d722e44399407587261724078812d065201441c485e5014a3d3435785a3080e01d445f843f0d1a449a1c4c5e50b920e4c0528f4d01e21fac09683e50b4601443f580a5080e01d445f843f224e3f6c34d86070711101e0f2869b0c0e24ec1c4c61705da0ccc1e286810e662702194c5e5025a03c42e48393014a3d34016895d0bfe181c27a8499065200441b6c45d08890ca60528f4d0bca0ab44ae85ff0c0e079403a88bf087e0a5c485424f814a34b4026836c825b0e4c052824f00a204b442f824f07260294096886906a23d34038871b0f224112096c24f07120e4c0528f4d01e201c402881e50d42181c34d8641005a172415685e51276185c2c788a305d60cdc35d812d23f210240e6857f0d02101c39a83291426265c65a4329852e279c19491f513f9101e6e1855312010e261c98d2d009a0294078836d80e20324660817d0b1e1aea127c02d0b920e4c07882ad09fe101c0f5c0a51e9a01c42f2860112ba07ac2ff80b50c0e351427a8ff10c8a1264366832d08961bcc308824f052e241c482891907120db2127c8d511c2093c46944ff8726013407885c903d6101e4e083bd872602947a6802d0bca1b7c49185bd0dba1ae42ff86630e6214d42ed41eb80e202947a685e512ba07ac45e40f187261724124802d01e20ef42c982ad080e19a43378637052e308c22e89fb09fe27d2203c407072602947a683bd0b923ba42c280a51e9a13bc2f284f1117e193e19e84d11389101e2e48393077a164c12480f1236e193c338866f1c2218dc203863b189a065c5e2464f872600b40528f4d04921e6c774440797aa31b40c78b4a877b0e4c12480f10bca0e4c2ff8177014a3d342e48768849317940528f4d09e2014445d84330bfe19ac25f81a90e1903c62f28393014a3d3427881550b9217c401680f10492164c71c85fd080e16f4774864f0cc619c43378e110c6e0a5c48b875702c6059c48a88eb120e22ac38483bd24cd1d5e14b899d0c7631341878b3a880f22fc19e8a571389092607883930bca02947a685c90bfe09243ab8ee8849316f42c88249117d03c61c980a51e9a17242f2840701e217f43b4c70d0eaf1ae44e0470d9dd216f42c88017016d03c61c980a51e9a17942e485ff0b2618dc078863b18a1101e0b18cc081e313bc2c98637006a101c88187c90efe0a5c12a80f08c6f0a5c42b45c9857e0e4a2ccc3d51fd915867748f4c87cb26d42ff43df88ba242a1c9c3e518550da63548a7707be07541b483928ab7117441b452b89c619342648445093e12b422e43e587ca2fca23bc63b1899119e2cc885687cb0f940168a3487cb0a5c54c846707ca2bb2233c05d1de1113e38489648887181c2ff442f831202b626f80ac87cb14ac0ed882483f7017414040f187ca33e2016cc2b005a18ec078417d8e1a031a078c08f183100b60168c2a815f05fc0eb847f0aae010c8bb402d815e00b415f885880871dec3bc877119be40ca016c02d0a56010c53a80af014a195416380f10bca262c26b82bf0c7611dc62681fb171a2ff40eb817d225a1eac66f8cdb206507ee83387c90f8e1eb48968b7302fa35da021c02d01e202bc15f80430c7611dc21791a703f62fea217cbe921ce368c5b9404381e200b405782bf0d0a18ec2178c6500862fea217d0e70f921eb48968bf8805b02bc15f802d0c762f22078c52b015e03c415f8820880f18ec62943ff8a660b5436a8fac81e3))))) (q (q (q (ReplayFast.packedGroup 6 0x4042d980928033070c00c884101320bdc21f40c592921bf44a640b58682476c1ba84068133070c00c85e506822104199833906760034042805324963d3c13a8029004a0f9405a83bd018a026408882310d021a0c330924e818b03e4080823f08ba0ca42228d17018a101c09e40f981c604441188151129e24a44aa895112161c540dd40b5801a014c0e18019108209d401480852496008483681108043073c2f283410042185c1e587cb23b500862f286e10dca082200cc00d038602142f28021016a0c8c18d80f901fe3d1c00c81cf0bfe04bc0c5c93b1422185a097c3a5125e08fa00cc0a9003102d600681c3025e179402980b502ae11dc0c58daf013241aa0c5c5e5001a070c0298477010a02d40d0812f02ae00840c58cc105da3eb41278289047504f611980f7027a31c2127c377049e0db423a4477866a0914124827488eb0cfc68c843f91720e4e2ee85d912d90db608c845d13ed093e119825103df03dc0f2c47718e1062e0068053010a02d40d08377038604bc2f281570042492c088906b003a008c06d824906b60cd468c8a111f5a062c32b8250831719d407b864d18e2313436d852c804300340e1812f010a17940c5831b1e8e00840e791f706da44dc869854512750086006831b01f204bc02980a91d0600820c5c00d038604bc05a815703860034097818b03ca48ec4e2809883cb062c05a8085038617940f281ef0512093c13cc93b04db0bb430b424f8bca08ee3718209939217fa0f2c085031603ec00681c3016a08940d085e503ca046412482091b5201c413341eb98ea31ec2ac894e83cb0034097805304ea0d9c1228020831700340e1812f010a02d40d080530bca0444835801d01ae036c124833503160bb41048fad0a8a0db20c5d08309a2176a07bc92704da0e1c1c88924816b003402980850386492c0e780a901b23a0c05a812f19820bb407b8fad147a04443f08d2f0c8a3d3c22e8cc5088903de0e780d900a602a4741924b05da3eb46bf87e122be19ac7e540b5810a073c05481631e9902666d78f4f0315008622e8020810b1794006924b010a0c8c12783410132036406d80f70c9a1b9430b83c5046e09941c94099801a02142f2827900d63b44127834122ea0c6c19180530386492c0f2826505ee0e4c0a08099021a128425d8495016a24dc4dd83bd03d611d41a0823b0aa215f424286e10e661f243e386170d4a1eb466f82d509fe10fc57d8f1d172d10fe81a8a9a872729bc17b893684f3093c2f28341001a021418d8323038609e421f839301ee0e342ff443f8bca3b242ff8dab07190e4e00680850bca093c1a08323038609e4420889b092610fc1c982371a2227da1c9c33b139a0e4a249c5e5001a0c6c19180190bfe0e340a88836871b08e411b872d125e0e3213cc1c3049e21042f28341113600340428323249609e406c8a6f07bf2da4470427983ca29bc40d801904bf10fc46d424f810a003418d81c3025e097c132824f1e8e38a20f5c1eb18e104be2f2924b1d920f942ff84b1025e435c30b425f801a021418d825f01ae0cfc22e844684bf0214006831b04f2055c7a38053021a062c1ef825f00190f7e029802f0713211c2eb884e84f317940e18085001a0c6c127824982320924158424f801a021418d824f01ae036419f8a6f0b7e31f4470424f86363d1c029825f118600bc537881a810b179400681c3049e0214199834104f20e240a08237077b0fd48d5839387923eb21c6d1ab0c2d0e26199833900a60ac47a7827523d211740c589f684f300340e1824f010a0cec19c833304f201ac1c4805304b615e4537838d012211141c9881b005d0e4e2f280231b661b9c30b83c507960e4c7f98bb5200e31ea1c9c5351e990e362f2800d00a6043c3e58a64816b0d0437380b4871317941a0800d00a609d404991e92196345c20390df14de24da1a0c3d507a2185a13cc053056209d40149004810b00340e18085049f1794029924b1d9239641f285ff09620094438812f04ea24ec6974085810a00342f2805302ae3ea4087801d0052035c13a9133049e09e411b432981e235041b6427984823d9c1b6424f860e10146e28249999a09e209ec52d189904be3358d4c810b1794006924b010a21d41f24085801a014c0428971049201ac89980d7216a04f48a2812e8493003402980e3038609340828a6f1c7e03640858e831a5d041646a88e111b219741a083150f1a1fec2e588e30b7e36bc47287171ba902162f2800d00a63d3c13a8029048a47a468b8407010a437c082817308ba1504222408580a629bc12782490109093e8a2833f0493460c91141eb9736280455a415782a2055a0f2cee902dd070e15c800c831748ec1b64157888e3782078c6df0ae61cda062c66b092502d6309843d0a9d021619f8f47216a11148bf845c80eb2d84536819d158900b650490a51b05008689b8f470889003603a8aa507260b1c03a802d146600841c9807518e200b400682bf112a0ab40528f4d09ca139c2f29123013a0fa47c2841d0f2a3674359840f0a2612cc19689de804301d40168393001a0afc2f29123014a19547a68085083a2fc40108895055a117401a8b7f13c6055c5758c2f08fe415a010c895055a00845bf8aeb16621db4617402183860082042c0c5072602947a685e5001a448c20e807518e200b415f8895055a) (q (ReplayFast.packedGroup 6 0x1d6227896680330034162801880e70ccc340402d83021e12015cd1100d634fc0494027809210246f3913e803300ac2f2800d003216940e1924b04c209c413985fd004e073c0e88151005a08945608cc103ca02447a686dd00ea2b040178e8300e60bb46e289f8812320bc415838b10a501d600e89470d36062a034c84106b60922015c5e5001a00642d281c3249609a4130827104e617f40138151005606040918f4d045201a4741802f00e2097c45f40698bca127424d80e12146271419b833b04221a6c8fc826c80cf208c2ee884e805700ac0e180b48057038c2f2800d249600642d285f10b4e009c0a885fd04e609c4134824d0de600ac01683f502ae2992016c00d0386006413885fd249616942f2802702a207ba015ca6f11aa239c46988d70686196c18a838b0d1600aa013c0a90ac100660068019004e0c2c132843e804f0034016806b004e00640e18069054a01d40b2806680eb103c1de830680cf1794033818102a2236403a87170e222ed4472820511cd019e006825b054a0a3c02485e500ce44cc04883411ffa01d489880dd1182236446b8383027901d663d8075200d00b603485e5038600644208249066a00b401380f903a607440788cc1020a3462062c0c50e2e1c144bb4105801a0bb47d682510d2214dc29d896b072a117473640f980d2070c420802d1bda01a42f281c3003221041248355004e347469280f90302236447288d511ae1c5c55640f980d217940e1800d00322104124835506c20cd401680271a4a048c12686070abe3abc17d81050c2e037411d82ec805b006409185e501f20744016801901f207440e1802700d234744208d25024600342f282650abe03dc17d8a1918f503e60e1802700d234746928019024600342f88141143235fc09f8181078203e20a0cc7b00ea236447382650722235209fcd1d10823494006813f1ffa0bec1328a1901ee31ea09fc00d108234941328f4d01ee05ac2a18c7b04fe36bc50c4123815229c2048c4070d3a0dd449d833e80d301a40138d13087d01a603480271a4210fa034c1c30032009c03485e5012207447f280f1047e157c2be40f18bca0d040f381e31fda24ec56586168123070c00c802700d2179412082371fca333c49d86170afa420c565406981ba074c1ef402780320034013814100d601a41b0829d0122111409190dd1b8a0504013801900d20d84048806b088a437409190af0bca3f9435c86b11a2203c42038db309a212646668341244e003492581710302236a034c141001a012476880270032070c0f5813f04123714034918e8413070c00c8027001a050476881eb04120744118822306361ae4358824e8413003400c802724963f9435c81711a220822114c5cf026e31320f5c0dd03a607ac2e78211245107ae25e923311b9050601381c30bca05041b08841049105060e18019004e05042f281eb04520fd46608fe50e4209e20f5c00d0386006401381410bca492c11e81d10462088c054831b0d7207aa18dcfcb0e721cd418586e10db622141ca423d801a070c00c80270282492c2f28fe50d72052411e8341063605c482a8a710db90c6e358800d004e00640e181412496420c351817109ea12540c08ec924450526394843e828303740e988e102922da2013c5e50032070c0068fe50d72009c024806b01260a9414e81411e320ca41c6831b15961c847d6432980d605960b281d086371ae42f2838d04822b2c38f8fac82833f9400680270092006403580930d72345406e81d311f1009e7f285e50032070c18d802706c605040e880a9065221042f2871f214209e21b1c721080a08e649d82b08283009c18d8fe50bca090411b871f1276050430b4105a0c204120a0c1c302320064006924b02e22b2c0388140804f3f9400c802704720742194c23f02c6262a11cc0a90d721794006924b03d5009e18d8fe503861794194824104723594390893b004e185a194c31b1fca179438f872d0e5224ec30b82370386009e0138aca863700640e185e501ba074c47083df108209241b1829f8bae23920b2c0a90bca0594133424fa4961794774864d080e217211dc1c3108237b46928bcd03c613bc3dc4141814e050413341718bca1ae43588ee9080e4812013c5e50032003492581711bda009c104c181126d009e0f18bcd02da13c434a8027110905960b2898a83d73ba44c541bb893600ba0b8c34122e905466bf883f06ed050644f86a2827b31c431e8c4c826f26c44d589af070e26b2097c81f109e20ec40c8d71026d03fe48b8171122903e646b88e511ce0f9c46c40f587aa0bea04cc4ed232900b60b3898a804307ac6384019801a006403580211c52099400c806b0042070c01681410bca0d049368099051202d64e0829e813300842f2802d068200640a081c306660ef411f806b1c520034925857d0dc2185c1e580991a2a19840f74099810a036c1c48266810b21fc76a873280431794016800d010a006404c80532496073c06c80b500420c8c08880910bfe198421f409980d6014c6f19115012e073c07a80a904cd00b600c806b001a0214029802d01fe0994049402d801a00640e185e5005a026478c806b1c52378c14e88bf087a45fc8994099801a0064016808503420ddc03581c3044a38a42d9914b03c900b60428019039e02a400680d900a63a0c0358579005a) (ReplayFast.packedGroup 6 0xfbe14a8c2a87cf0a5464f43e5852a315a1efc29517b10f5614a8ab284db092c017419d894a067413641b9894a06e21e6c2e50132475a0ddc0a71f6e45740dd8d0d1c410f262778470877b0a641de43c78dbe37c430c846b087a3a9a1e0c34b17850ef6019867e8777031c0088b42876f298c2528ab684e709cc1db43b980b200ba1d2c1b702860c648078f67021d0e4627481ad0e490e362b583eb1ba61b7c26684c903fe43041c6438f814a1fc40fb91fb1b263dbc065438d878e1cd21c4cf9302f90e0e23884e50982190c3378ee486fb0b8c7fa437796da2f840c18bca86eb042425e4371852e2fe21b6cf7f16ad0dae0998b2486c71dd45e9434b82662cca1a2cb2717590d0e9008bba86531f3c872431d896a48ba18dc3cb027d0c564208e028617075c10342958c4a0a52107c69f041d0c1e2fd813685f3168c17c413f86f21a7c09f42df80e23fc466082df03e61fa217ccf0911750a7630383cd1a7a367214acc3b0c5e120c144c00d187109fe277872a84f3136492a427386e23782107c6a108e106e6069804109be05fc0dc8e751d32083c6a3426d8d56166c7ce82650f66118c3f74265a02a3e72002c597000909863b0920c84bf129449042599c4a269c0864251894a2cca127c3f907de0cfa0ddc445216606ea126d191001a18ac6154249a15a1704922843284833ebc058423f979228e40998b3c817b1f3c05e423da02e1f6c767423b8e720f24398423988fe07ea111c223187107ee01881fa845f020c114c133165d089614c82951459088e31a8c2a84133e2c3fc42059ee609620fcd2630e6507be32285ac83d713640ca8557205d079619e8588838704cc004418b88260d2a0c3c6d10b6a16a421941718b4617fa0b2d1591a6d055e2408f7c82a33544374869b08e1051e1dc8dca804b1aa401240bf8902337c05f85d482830eec23840279206270c013406988d601a209fc58f06ee02a4238412f85d6278205ac0b512d21bf44b2412da3460542057c4df015d048e0528122820b197c1a240fd8b3e20e207cc0411629026619c89e48123197c248406b81420fc2033c0a903f100ae698816a804f0be448f4025833e4222010c6430c8e1b32006c38f001a30a200cc88501fa21ba006c019004a195400680270d7e209c3638a751a8a1adc3628023014e138c925864d09923d6c28a84af0a92008440a836b00cd00862f28025004201ac00c80270d6e1b14006924b0c9a1324271865500463d6c28a80f90a9227140248cdd24f6024a013c019004a19540538a75004e00ac6e983eb1b164522015c019004a195400682b9004e024441982c313821aca013c019001a0ae40128655014e00840358a751b4a051c01382890446374a013d1bb226a003415c840b0259009601281c3004201ac00685e500562b04161802681230244006402b804a0084035800d00920064925802b0f2a16941348bdb045e3c5a015c00d004201ac01281c30586051c1de840a804b070c00c8a75020a026401586bf025e0084035801900561b14006924b0d6e1934082809914ea351435f846d004a008c02485e5028e209c2fe813f0a321454402849f163a132c13a9133113610f4453413f9a92019e44b8b1d229631ea015c099001a00840248019027e1e542d282690056019a09fc5e50bfe00342d28099038619ec6b68c630c7630ca04cc00d0032492c2f28e37131601a627384e5214617fa010c13f0032008432a81c3003600940098023001a492c2f2806905861fcc04c852b0b4a1e54432840f2376102a09fc019004201a470b801900421954006813f1ca2156a09fc1c3020a00640108655001a01a400d802314ea492c2f2852b01320ddc4208140825b195489a856d2376210c1bb882f1066214c70c812c80d3006401086550036008c006924b0d8a1adc2954021801a006409f80210572492c2f281570f2a2b0403482c30b4a2f6c2048f4d06be019a0abc00d027e008415c80918586103a010c1c3003229d4006924b0bca00843ca86bf0b4a0b0c1348271012100860e1813f003229d4006924b0bca04140108e37025f397440f88330eca2b645b681df177d0086006801914ea04140e1813f24960b140978bdb083a39442c1845d004203dc1918673238d04be53a8f4d0d4639744298833103e1d945b68a510d26061c1c88387103620ac41781c90cfa22b40848ccb01c604ba09fc157001a04fc00c85e505721e5492581650d6e38dc69880a702d72b0413c4165827e3f920abc00d027e006415c879502ae21040b286c5028105960ab8333003204fc3ca8683001a0ae442082c3041629d42f881410c8239441be845d02c9055e006813f003229d42f282c305721e54105924b02ae099408c8d1d02d611b42728bdb1c5e38dc2688e510cea08e422e850b20e6369a0b5ca7506ee17c47a6884f105e20cc41583e70706214c63d8fed0189055e006813f003229d4161837705721e5410585f102821b14728845d02ae1a0c0b2c9351282255c1f3895482af191419b831d09a23d3c2224141801a00649258bdb0cf63d3442788231e4a20ca048c15117b63d340488911189904fe00685a50b4e006492585e508ba20dc5ed898a827b358c5e941058586003207cc3410dce153a078c0f10e221c5c4ba40f192921c244a54019801a0b0c00c407580ea02d638a870312ed))) (q (q (ReplayFast.packedGroup 6 0x342bd8571089a179422985770572175415e8fed03c3008493a41a3944220d417d416b801a0b1c5038de51c5a34b405285e50c0e2c3420381391cb6068c8a682bf002a05ac0b6814f068209c2015c00d0bca02942388e2d1bca14d41638a0709ce0b1469685ff057e3c142c285b11d861bb44ae86450056101c0f8864f1cb6068c71c801502da0d0411581e10a1905ae201816a85cb0efc3c98fac846b38b4006401b899a00342bb833b08b20ae4912895d1e9a008c00d80130b5a04420a1c5e5028617fc18184031f59050e266833b08b208d4006857b0aee050c1728ec31a610b8633589a684e336547d6414380a616941388a64827700342bd85770bca122c19d8459027608dc0a185ff05720af41708871115e043a170cd59076a36a43034143801a122c19d84590af60b9454082b91d8504ee2f2813b02860b8430a83090b7e0ae480e42e5801a15dc2f28fad1276184c1728de10b7a0e0c15c92248707200c67e810e867700342bd857722220e0a0a7cfed0b320cec199814f046d00b62f286ed0b12288441a82fb04d200b21c1c5e507060af424b402d815207440164497804249d45018fec88df02746f2827b0d9e3a3c05282b7102e312c24685d504660bec50c441da1ee34246ce41f1808a3ca423782312025079e8d1841d08e1062e2b880a91f9e079c27790190f4207c41ca8497002a062c09345f588fa105c05087bf0bbe03b224bc577092d176e05481a101b20ad4392846b09e614d4203858d0d960a1486f86bb00ed175669a8de8892f02a47f1888b0bd6125a2e4cfdb2479121e2f280a51dfa0144226828d2116121c4f988bb00e6160a2e0c4951d2d098636f856f04c113163db80ed20c611ac2624447a0ee3ada1f4cd8d11410bb6060874a850f167c0e74073801a1794052847107d21fac189804d00e649d44a989470e360a1c1428d5280e7179400683e90b02127c05284710626113491e8447096213d44a986b11f5a0bb4039816b0e6516d6176833b00ed0a1e3098615117e254c1438283128e00ba2d9c00d09d6113424f85e51cce12d42ce8bdb0a3a1afc26145ad8ce23e6c4e983370c96134482245a98bca029423887eb12ba160493a871f0bfd167e2f283b10bfd16262f282c30dd912ce00685e51c8e44641c184e70d6e146435e84b31515130635f85750a4213047e5441f8bca029423884e3083e160e24a81708ac319a42c285b08a4b1794052852508e1156e2f280a508e23ca4292c50f09cd04de09b8c7a89cb37640064139827211c2261ca21106a3fb2259cd3106063eb21c1c5e505721bb42ff40eb839202e410085e5001a488422890b1202647542de880d081e1d9425984710d7a0e0c77284e500d22f6c7828cc5098603ac50c8b4d14da2c449388b628967219c259887a898314842929041092a13022a6c5e50586003436385ff244211448588447202647542de85b10c8a130c2688ee11f5907ee23f8a4103f6326a1ffc055089a48f421884b105f1000664e800119350a2e27480a908e212dc1454171a10a05c425f43058bca02a423884f30d0a03640d484070609030623f8cdf0f860ffc0604305a2ca0d04182454ba21e23f42d184be8a8f179400688bb221d126617a88fb0aea1bd44ff447b894223f2237c4511d510dbe2b7836e8423103c108893d0dbe15bc907854d0a9612643e88e8a87d7073c53788d8879b128491e439b83ae05fc23d87d913450dce2a38372871b23ac17e88f2836306c42314373815213a40d680d91ba23d947c585e306e6447c48e855b021e45b42ba839a83ff0fac6e9812b03fe0d041e6846f0719151e2b480a90ac10a9e2718569096a399c18e8b851ebe19a46b382a707d6151c3718e48854f04ac0ff84d3079a0a9a2bfc607030d15f62f685eb131915e610b88ce84c32d1c93f846b0f7a09842a545738bda221a2b6c6ab0d4e15122b5c6d71b3915962cb8cf90bea1d122b0c7a10ab713a4054891d245d13162f58dff098a159212cd2451f1105be27b8195126104a60d48d23058e3ca42ac80d903520134094825920da447c0b74559858e09fa2a9c4a11c6105be0d480d902de163c8b24549a09a1d2c5f78bf520ee2dc20c5c44d2116062c218432d9e0a0cb43398d9c823b02a408e88c28a8b494c63d40a381461d647e2454380c6490214ec0a50539061e02b8186825306a409440bd88fe02f229dc079047d0d661ac83e68a6b11ac923452d902e0032295c33522b1144e278908689ff18a400644eb890e0032273c48d00191336245800c8967299c05488a914a202940bc8a7f014e07745274369832e0da224bc4b310e504a6054812884130684104441b80ae106a07cc4a501f1006624b80188997181c36444c98c8a190425c8e76895f43dc6849058823b047403b449f8b4612e473e449d83aa37443e7449b9bee09320d3c1a709d215dc8f58fe322261b14260864b24d616c43b5447588ea2a62249c3db05fd12463108c38878b0c4c60c421f878a087a242c2f10702082c0eb88ed127a247a241c61d149111de15b8c1888eb11d43138c1888eb0afc22e446385760c4c74d445d8c3a30e2227c56912c5111688e8fe30d8a130424b87a8852b0a54638443d852a328a204c29516a1101614a8b7e87f30a5461743f5852a30c21f8ca0707dd0bce14682f300a2422c0c5d2450315) (ReplayFast.packedGroup 6 0xe64085925f0496047211eca99048208f401290c318720b142d484e6833b067460c4241833a2a6460c8c37177608f401281dd23de30d48b18c1c847b348c0124223945233bc5bc419d87de00941898a98831310540ce40038312018c1c2800308d107b62f286d8838f06540ee8240834740945dd419d9f2e1f0c66f88010bbe071a0c2c3c31b95060e23e80631e5505660eb847d04c2010c53b8c628183017456387ba805b0b1c02682c5060900960128c208057155c3f2402582b200340158e2d005a060c060815900561a145858037001a179458c90d509ca075c83a81a316b61e943a88b530ac6117c3be802513462d1415e8b3c830703040ac802d14c609bc1628b2481cf1d2c6e540c182b200ac016805d018208d434288a9001a17940d18edb1dbe2f7a060c159005600347168159005a00ac342805d0182067415f80e70306358c76041839efe3e3c5ce40e7979248cc0c240c18d0a179439e8a7b1efe2a1a015cb33005a056401580c11db6060c02e8c5b05323b046dc80e70819060e76d8eef01d70ae460340c1805a00ac02e8159001a179444588a91e861d2c66f8cdb140e02e412980bd08c22e7a015c02d02b2003405c80c1140e12f4075802b001903ae01b8ab9156e0edc26c800d0bca12346f28551157e47cc847870912b50306016805d02b2030407582bf0306358c52a8bc88307060c7c78ca8830700dc38e40f99926140464840eb84462a1a060c0b902b200342f2888b04a6080403c814b018203ac29282c70982103c1bb81330eca25fa075c8c7150d03062f2888b057a307415f8ab9030629ea020c4d90aae0bb2016cb3302b200340608e2d01820564016804123c6056400685e522323b6c36c8c908083281c006402d818201040ac800d0172281c016802b82d63794406802a805b00342f28a2515720edc55b91191bca2afc8f98a23005a3b2a060c159001a1794060868501d622a40d180f91ac6201a0f0c551237103e63428dbd0e961d3c3a88cdb0ece33fc0f08a4501f228a20f0c1e11db6003488c8c9083c336f4409874a834702ac40788070392154a075c15901821a14075819d105a28ac5228a2903ae1dba0cec685156e139453d8abf07e62a1a075c15901a7387400640c182b2003406980eb0182068c0ce8d6317c22f7c5eb84d92062404a0cec00d034602ac2f28dbd031a1d2c3a88cff033a32a464984a51e4e404c2c9855110f106763e18cdf001a17940f681c720263242060c5e51456291c52281dd0aae064426c80c10339068e0f08ab903462a1a0f0c1e11851068e55b8aaf08a2068a075c0d302b21794445823d01d628ac5239271145103ae5dd80ab017205642f2888b040212cc0758265992649c45cc423d946a02e40ac85e5111608042ad8a87155e12cc075c54d01d5034e0ac80d3047a099476d8bde84cb018c4e78edb195108f6031823d1456291c1728a44847b2eec03185e50446029415f82c71e5211c4273817709ae15448068ca918b629ac639422395720edc7c08ab681a7018c23e80410bca02e4445825301a622a479d40d38172179444582530f761d643b88223014a156c2388a2b1452135c069422395721e8c54341ed99be15442f281dd1f66030416a84d71f5a11c405488b71b1d067625287ab0fae39d420c850882bb4a0c7964159984230e4599815907de38b40ae819d1f1a2eea0cec3ef02b2057468287b50e923cb470e8bde830b1d8c5c4417989be0614353826482b32ccc0bc8edb044605646544179844607b40ac819d047a31746f28178847b05740ac8223047a32a20cecca915720adc15d8c09033a31d211ec4a500f212f45f0814b0951088e0f6815902ba00dc61a84a509b2088c6f2848d0aa20cec847422382ba056461a8501177507b639d840907f2088c0ac83e507ce08f414a82bb07a905660ac8b3282f318cc65a415987de057461b8a07006e1c745dd40d381a605e40eb815882bb28d40ae8c20838f11fc0ee855709b21ff47d9415da42a05720dec9cf186d05765998c3907de2a640e381bd03da30d4318804517924534541815d171107b679481ed18690cee3538c3c83db12342a88f95234a46e42b681af0c622e220e3c1bd038e07b415b82bb091a154460e8b33239e30e402084250f6233fc61a84a5164507b655d8a871bca18b455f41c7837a2a6415b82bb091a154460e81c716a62d5c3f68b24838f30e45908c34837b07b41a081c714c606f458c41c7868202e410583531e5242ac0e38b0b167a3874580820106750d4e531834186822a640de8bba8683010405c820b15323ca485581c71c3a0804129833b171231747aa87730f5e412462f433b841612642a8848c83db122c5038e1d091a2a6405c80a5056e3ca415d846303da473c28c8c1d03ce080412989dd13ae0e1c1c589d906a627520dcc59b03710b962528f8084e344641f741e183e236ea0d1c5311d21053e03b85fe82431b1c2888ec90591008601084cc80ef17940d14021801a15ec2b885e51dfa14d42bb844d098601dc2cf802124ea171419c8fec80ef179400685770ae215ec77e844d024214d42c684530c0e01dc0a741218a5e0ea40f040778b063abc720842b128e0eb446182850216048403b414f84e200342bd8571089a179426182e508a615dc73e8433029e00547d6893b24ea1fac565816c84e3)) (q (ReplayFast.packedGroup 6 0xc08e8a2f148e28ac522803b03ba01047ea409b813605640018289004a205c0bf85e5057a222c60e88b5031239a43a58cdf065230da0c4ca2f148e28a401d844682ff000c6588a4918162f8c02e8f3f0eb605ce3a38cf8813705640018289004a205c0bf805d013643e40b985e5057e2a4455790f519f105ce01280030512379455d841d08dd026e0b9809b004a000c144881702fe32c455d8be319560c4c2808b5682e7026c0018025051205cc503881702fe2aec5f18ba106260db20bfca49057e28920b9c2890362222c2f28aba82b3000c15c8c38828730241c28b78827730245d58239145d00ae23f81dd00564402089cbc918b631541a48b8881cf2f2451c8c5d0472316a001c00301ce009409d83ef17e628d46e5874f0e8e43e479a8c288007000c089824d1bca056460c40038226009402b80e7017204ec0a183ef186a28d487c80311c5a3794614848d186e30f4001855109b21a9c5c090890bb6066c599414387e2044a09dc025025b205c1f74113825a00941f780e7102e044c5dd8c35146a08e47eb805d186e1d2c09d90f9099230a42b984c482770d0c51a411381ce0fbc01288170be202e45dd8a3500ba00c40898c372126113476f82a71665044e012847f03ba273c79d8b3302f621ac5c040e78be20094073811307de2a640528051150602dc6f2809d10620a7420e8e2d102e175424682fb046604a650c8c3c8227039c1f78a9917762fcc0898c35025204b63188c188253009440b8a35091a017415d85510aca3072089c0250be213ec01280b9062606c415d8e8f1c3a12340968c1d065a094c100851911fe23c41c588ee81cf2a64318847681830094526920f04c232fa05dcb3d18ba2f2442a8a38800b0c3c14b8004809b179445d4043839a265201bc1af1e510096610801b80ce006c11a817e8037010c0608289004a019c88880bb006e044c00d803d009a039c66f813b18ba398c5c4404d948e28a428f8a448037044c01b802501820a24033817f01761794246804d0aa205dc0db82310036140c2ff82b90d4a301c75c8b788227009402180c10512019c0bf81a1009a00dc01e81131dde04a409dc29920763c2c3a24129817a2fe2089c02500860304144806702fe068401b9111017a3c4c517404d8226123201bc02500860304144806702fe44446968a251572013453d81df08fe00dc137905715220a6415c8a9e809b009403380c1051234b4021817f222228940d080bd0099044e0a1813a817b02a47a684f109e603642f280532496428c77485ff0cda044a05dc0c10512281c033c0bb00ce02f409484e50bca47cc3428fef01563c342c98287053d056e15e8c1c8253485405d40bd80ce02ec06082890ad2139c90a40678176030403380bd023a04a45158be117be3bbc7988bab033e0b0c5e54129818202ec03380bd023a04a40ad8ca91dde0654604840d05720a6462e415b950a4402094ca470312291208ecbe3149232c411c8caa817b02ec03380c10512009405c811d0402094c09485e5017a41343a58cdf02b613342738357103e143c1a640bd94562f8402e80bc82b72e7c8808a2882532f8c65892711741019e060806681770304012812900ce056c0b98d2302fe15641638bbb146a00dc14c903b0e8a1d0c6eb8cdf1702075c7be80bb05aa452461a8c1d0fc630f20bfc0c1187105ce55d84e50c722afa0adc0c100ce0a240128a990626317c51c826f058a2fe2094c0c1004a02e40ad806702fe05cc09482c71a46094c0ce8a2b17c200dc23f8960833b02bc01b829904de427c1628c08815f291c5148a3b015e29120b9cbe3149205cc658417f950e289455c8173806e282a033c0670511056e0608043004a02e40b9819d153e317c5e48a3918ba029409482c71a46077402e910108fe3d345c48c1d06b21d643ae84d702fe056c2ab8dd70efa42e4282419d808603040b98289004a0c4c55d8a87144a2ae401b909f052e0ae45484173a2320a220acc6331879030639d819d01821c2c51a40c187de019e88c8042809b09bc5484043984230a4026873b0085013602181ed1871010e02180251a5a2a62021c067009a010c1f78c29177603040ac8c8106922e520acc03d019f3cf45c040c18182075c6838b9480cf010c0268c210d0a4852026c043009a019c5f180cf17ad02f605e8f0b0eb1033e0f68bd280cf010c03380cf0172094c3dd87590e9a41346418b9502f62872033c04d00860fbc01280b9023a019c0b9803d03da05620b9cc83038e32020acc06308fa32c41408caa823b02a41b984e90dfd01365dd80b9009a094c02180c1019f099463f40c18f761d643a68c2120ea2e02026c04d1775019e63f8c9303123242026c02507de17c405c8373008630d40268c7f0312324a026c47d00c6308461b803d0501010e5dd823d153200946918067009a03041f78c29014a11f461c85e508e2135c61a8b8103ae05fc02189a304c230f2060c3ef004a0c4c62f8c5506b22e2416384df02fe056460e4067809a08f401280b90d0a019c55d404d977608f454c811d017200941f78067185200946918313014a17c405c804d04220dbc61e8c3507362e02026c04d03820b047948c2100c611f411181d702e63d4406780c1146905ce5228cef180d04761f783c50049019e02680a5035203642778067079209fc79481730bd6) (ReplayFast.packedGroup 6 0x1204018805d0002372c0b4874b0e9e337c3a38f3f022e40ea01dc04100763082020c00d00ce0fbc61b803100ba120430080010082113406780e9180a451c67681830f7a07743a4876100f9033e00683ef186e0104226809a808300340108dbf00ce01041f783ff017f2fcc04dcb351851019e0068021093e0154018805d09023cdc77b809b07f20f9c033845b050202a406c8e8307be0824774886d01f9026e77b800d057200c404d8a970381026e1748c18808300c404d403b801a12040208c19007630da04dcc3524d22e02033c03107ce49a4202403ba42a00ec0068c3509b2105402e82bd183a067c7a180bf0e9500ee01d8c3680830b5c1a7403b828e07540ef81dd007612746e88a07080900ee0008409140e2c62010c0011665003651a8c3b00620004012803b044600840208b55173e0034654917309be1d2c2668123004a11342fa8c928083008401d8123006200040208b0b24d2281c5a94041804200ec11185e502460094018809b1dfa008c06a905300ce2e0473192690eb632443a380408137088c012812300421794018805d013613dc1c287eb00ce49d45cc869b0546390414b8ec90285026e01d8223004a048c0108031001a2e74731875b0e8e010487c8c9080831fd479a80eb18b5008601281230076088c2f280a9017201342ff8021091900ee001803100762f8c658811d0136282c62f403b8246009405c85e50076033c054847109e213cc07c90f909ce160402080571d92169c0b88fdb0bfe036407e91c90e3e0a142da8616808303e401d80e700ba3bcc02040f98076017415c82bd0082307407c81730e9d03e691c909517bd033e055803b1fde033c05c820104a6234415e81ce819f00ec7f780e70532103201dc5e50246009405c888b04a6080487c84e7103e391c35e814e801b00342bb85b28003000451a9079007502860eb82ad1191019e22684cc800309c40004061804a30ea000c001007704545dd400187de045407180670002018401d805b00c632fc6498a3f03ba012c70688f480c3017401dc001037900e67c18c94800341e41f78067000247f451a4001986a00ec2938001185200e47ea874b19be338c16d82d90f6e120403180a1082e01843aa84372056182c2dd87c509b6137426387d30faa18fc09a83308077000401c803b019e3f543a58c930f86337c240819a819f324401dc00100c600ec4e78ca8807700e40318481050230da000c0cf00ce00e4096815d000211f4031803b195a0a04659403b831a0fbc08a881702b200ec93c8040800305740968067019e0fbc08a8001102e056407c803a82bb04b4033815d192e000c64a8c910d0a0c2c5cc415d87de00e479e8c3b0006205c7df8234825b019c067818d07de045401c80ab025a06cc271856903f63cf411b815d149508de2b484e30006057411aca490d0a28a20fdc0e30296138c51f8c970266000c64a9277057a1a140e4885a836704b4067818d022a026c0d98c9d148211fc0ee87a48367045404d8063139e32ca096c12d00cf019c6104135826a129c186808680033274000847b03f5033e0d980031872033c0c68115015608d411b80e30472072c01284e51036203443488f88473072c05c82530402234211bc3ef004a04542f280e30152157c23884f10b06152c764814b044a0ab4499803a846b179401281130a8e157c07340cf836608d42f2888b185200e406742358366088e0018c38836730ec0d98c1880cf088c6de874b0f6e0454210806707de30a403189cf1cde341c6594223844636f43a587b72176474a111c1150842019c8f341b39b7a1d2c66f8d7b1851066e2ab84d903ba09e43018fb282b70fd4091c003051104561f7848b091a06cc08a815b0aa215dc2bd8571044611340918cab192a32c40cd8e7f1d6613643a585b90bea32da091c0030246066c30e8cac8247000c93c840d024612bc6068623181d088e01c8c89190a320464186a7141d084630e8a0d1929071e059874b0f6e451c62781c1889a31520d9c1152429048e1c990ad08ad045607181b3022a00946438a07166d04560d9844d038204540ac8c3a822b07046148e2d02b601e407181c70bca281c6f285d5022a0bec15e8122838f056c6068f350e8a1d3415e8a7d18f107060ad805d0382071c0eb8c3b03db179415141d785320dc20e3cc051de631520e0c03903823154161829918de40ec0cc8f5c838330ec2f282c301da1d2c2398e688367056c0d9844d0382056c6148b3505722fca0e0c3bd183106ce50391e11841056e0ad83ef146a06cc0e083ef23b2188c61e41c187de28d40dfcc3b102e00920d9c4531841069e0018c3a82b728d40e0815b034e189c62f85950366315424d8f2718b506ce2a191cc834f30640d382d70037108407184bd003602e4178825f1869069e126842101c6126c2bb81a71c3a111445481b318aa324c66c8b98836722a403181b318ba2e247378f7b1e0506ce8708d7a834f15dc210801b01c61b1c89a81bf0366454c2608521115243dc23681510e1e30f20adc3ef242a0ae40d3815b0332140c8f241a78842485415c8e2d01c60af40d388a90a0615220e0c421003630ea0d4c1e3251a1e640d083fd04e608da0cec39d1b26072a0c4c07121063fc466087eb0a824a120bfc293006a1d1c3c08255249904ee1f183db0d59010609d8c068077)))) (q (q (ReplayFast.packedGroup 6 0x32a039cd530bfd01ae193811080cf22640368203065d018e2f282c7058a1a3c78285fe807f00fc14981331f42002a02ec3130ccd010e43b8d04806f181c82d40358fbe3afa019c21f235100b6053860480570b9c73280cb1fbe01b40fa87fe804b13bc0fb80a7035e3774238400180022bb2011c645110a0c8c070401b80ca023c1e88e03012d004e00e80110215003e0fb8d86801700cc005400d8c4e316c000839680070d1454940018026000423a8c3b000630e400785251d1e0092001c0031869002e09980ee8007002c61d800f07de029427b80250446179416380030f4200344348d9d0bfe0984757400d801e0fbc11184f7001a082c01280b9090e30a2001c00f014a0fbc11185e508e2135c01280b9001a082c001802d09ee01cc3f584eb089a49d436a80230056006c6494023801e000c11182c7004a14b405c800d041600b41f7831309ee02bc51c401b84460fbc2f2800d0416003c0018313004a02e4016807309d6094c0c185b70c2a0b540768787014a11c427b87eb089a49d436a84d7058e00d40158c7518ba0b742494003806e000c61c800f006e009400d8035001a082c05284f70172179420f82bf08e20ab42c18d9d1f0e02ec1638253040208940118042806f002c61d401b81ce002e006820b001e0fbc27b801b02aa00dc189800b212e3ca2005c01b001a002c02e84f7001e006c0aa800d041600dc1f783130cce2d5c10b87631491017600782bf006f3064006803707b6006c16b81550c0202e42424037801e018400d800d001630e200dc01b183200dc15f800e806f006c01a800d0416003c1f784f70c3a302c62f831305762d5c0118c1d061e00dc0b0814b118a232c19683750af100de01a8c0b07de446440b8c950fee321200dc49105ae0bd43008035001e13dc05c805d00c62e041788a35006e430c60e8b3300360c3c61081b51235018e02e82d7001a003c74682930ebe1e242498061858e307202ec03517e50116276869908e100d600782c5001e0adc61c8003006900e65ab8cb70072292201acc391876188460c4023832e06445a24021808a28d2006c00d002718740d3400d87de004c011800d192a32dc87c8024801b008c009800f07de13dc05c800d00422f942438bd68043003c1f784f7017234b401a90f9004100d61798c96801b008c009800f07de009403e8c9717ca07c415f8a4b001a3182011c013187201840318435001e0afc0118be517921794162852d175628ac112803500fd008e00783ef017230ec010cd2d014a05ac2f2841f1bca053a009cc390c4e003c15f8c18801b003c52a84a50019003e0008a988017004c0058481001e004e26f85e10902028c03580070eee4862007c00f1ea1003602e8d2d1f4a09bc5b282c5165100061f780011666008c5c0802100ce0034716809900620174009848109de03645dd81951fae3cec3a9875103aa1e743be8d87242215bc60e83691879008e0108067001a38b40aa80990062004c05f9172804330d40338a3500ce003401080010062008c3ac874d1666286c1458c1d22e22e02011c067001a0084009800116660a2c71680a88043008401192151909008e010806714920174011800d087a15a40008b570026480c91f831d17c632545d08d7502ad00861f78021002617840118067001a010473384b50b263d7c71886a502ee335a011c3ef0046019c716800c8047008c020d2151841008e0008b330842019c00980230916010400980671512120a020ca391792316c0188195038d008e04c802300aa113421880411fde00c400980b3017f1d2c66f80a99702055c5dd404180ce003401880130902180406c84ef242e161c2f780410d3e1c940ba817703aa298204cc0671469010670985ee8047004c011861d00262f44108402380260ad405f401380ce003400080b902b630ec001802501d638b40098a4917c6010402e8031004632ac87c81951fae32543a5847d1e7a337c79d8e5f1742075416a80a909de44ec90887a11afe0de404c8618804748fc153401380ce30ec006815b004a03ac716800101721a1407486550ad20af40ff80230026035444780f9144e030425a889707d23d7c169811081f330ec07580250572019c006815b01d20af460e86851c5a22d4849844d00ba39a43a5874f04ee1d1c67c8c0481d330d40338a35187600940ad80e9089a13ac2a88067001a38b43428001006226643a88cff17762ccc5c083cd22dd03a66148c3b00ce003434280eb05722e0407c8a45180e0a5c07440f98692019c006815b1c5a2eea075cc3b004a000c0ad8067001a03ac07c8c5f0d0a387487c811281f330ec0018c3901f2019c006815b1876009426684e7089a15a414c80e99876019c006868503da03a464840f980ce00340ad8c3b147218e406040eb80ce28d4075815b00ce00342b88c3b004a03e4275844d022a316c648829903d90456018815b00ce00342b88c3b004a00042719203167a22245a740f9987600940018067001a00046559203008103ae61d8003187230ec0ad8067001a00940c5857109d611340748c3b0bca0a640c28c5481d330ec20681ed0891019e03380e7837e056a033c3ef00ce039c031904d23021d2a073c2711851033e36d927480fb00946434067902e3082020cb5900062d5a01dc46b0e49003651a800d0076010430e8cb08083) (q (ReplayFast.packedGroup 6 0xee200ac0010182122c24684ff0a56023c00a845916de3fc400b811d0a82112c68585ff0602052200bc0010916023c057801508b22dbc72381170182078c0f9817309fe14ac2358f21089636cc2688d270bc60ae415f80168053172c2eb8992802f0004053848b16de14ac0e980db020e30742fd80f6802b00040538e470182078c057848b09fe14ac87c801b0b8e005421480170052127c258803b21fa3c2477e403b800202bc06081e31c8e005427f852b21f2171c2458429002e00a4215848d011e00ec2ff82b90e5224b480e9265021500a600d81d30bc611ac2c140178002391c06081f302e613fc057852b0052036406f919f097e104c693833f0cf201fc0424015818205cc87c8f730a26005c00a80d4802f00040608173015e43e47b9851309fe14ac2e3801b1c8e078c24681791cfa10cc0e98011002e178c687919f08d613cc2ff807f06061ca404241798a260be2060c00102e6122c24684ff0a56023c66080c70b8e0074008801f057e0af408b816d02ea11640608de5137a127c0c889a902f106460ba846b0b22476a060c00109d2160406081799f0e10ca057c00105c607d406540a180020fbc05086d31c8e188c5f340a18002324492c8bde80c70e8439c404f8b4e0ab2025cc950c623152012cdd9004a30d402780fb00c6012c7478667146a052c0e683b1055a028414c88c9122e03b4353809480c737640128c35009e03ec0318b6d16322eac5f18be717a604f40bc40639bb2009461a804f01f630840578063187902be5ab81911741018e0318bf303722cca050c079029608fc0504025814e000402780fb1bb201840cb8381039a0afc20781e7016e03dc0088024809f013c00080fb015d06667268000815f02bc1a3419183c21232031c6a716da2c2c5ca8b790ac606442cd8a1e804b018c0128324832f000407d838f00c20e040e680b7002217ec0638a150239064e72780008317233417e88c882d702bc000404b8002114c0258ca6827f00040478f4481cf0004277811d03ee366c2a780e70ade0f3c5c1412780020fbc0c5816b05d613bc0fb811d01ce049c5b38175073a04fa0c7ce9309a5062e00081f7019506165588a9516562b220b9c1730307450c0004173800213bc0fb801d02ea48c408b416b9eea0002053c0a7000105a635e85fe82c3114451a415d931e17444c8415b943235b417d4159a33617cc687415782ae078c0d083bb23f1055e4df900903c64702067c7eb019e39020aac6412459053e0a191f0828f376429582e7091a032c877853f0c91050e24690f90a56391c05382e71cca032c008865921de354c2194135841e0dfa096c88b07da3f1c06a412396de122a090c60719f502e62ba86bf017104760538470822f04fc0fa83cb0195044e246852b0225045607d8bba8227029c03890f9198214f429c844b1e420d3207dce2d07dd036e32580db04d903e633086c881df03bc58f819314d903be0c78199151903b66818be681d73d0c71d8e3c81d311ac80481e3003a032c0ba83cb0729039e053846b0c1e01142a740a5a25e029203bc6a30bca13fc053801b00ee04842ff40e18826390206ac2f90865030623581e301961b4c2458583085226fc1df85fe81770cf40368898817341346bc874f08d61ebc44185fe815f07dc6c991fb0636032a03ec6eb03fa01f2054d0c51a0243fa052cfcb0d45025e00f886508160ac41d18f4e80d711340388057037638d2028c0790295009619a889880370fbc0288001057e01841c080a5058a02dc00d82ad21f201ac6ce809703d246dc7b08025065a02bc24685ff0b0217940548249019613f407b89ed1259025e0528051016e01ac6ce8097015e0b140308381065a079c2468517017102be2fd851b0b063bf204bc06b1b3a014405b80610702029469184b1012e17942ff86071392376409c409780a2000405b806b1b3a0424258849f1a5a01841c080a503ce43e415f80af012e007c03785c700ce467c4d2864d0c0e03da057c06b1b3a014400080b701f60404084849f1a5a43e400d82c5057e01841c080a5091a3a4c6be87f1055a15bc207867b13b60d9c2ff80af1a1e032c0378f68815f183c0fe80c30be501ae87c82bf00360b141568061070202942d185fd015e34b486181e7018242b460c806b1bb2103c33d80ba80d7030400080af218634b405285f91dfa122c24689a900a202dc28785a300360b1415f80610702160404b80a9003a01bc065806724e60ccc03540c180c20e040528001015e430c0f385f91dfa12342fe90f9057e006c16282ad0192288441a8d530a6e1c9c71787230176306205fc5d30bba285a05dc2250176241c1c38916817727bc2e889f0815f02942fc8efd00a202dc246850f21f201841c080af144220d429b8e2f1bca22ec0e640af858a01841c0832d014a17e477e848d00a202dc28785fd015e079c05cc1cd046603da057c001014a17e477e8051016e12342878061070246dc01281630b02032c054c0011bb2391c6f2801b00a202dc16282bf014a028c94780c722f20bbc8d4801d066641b41e980a9039a127c193868102221ccc25885fb027102a60f4817508d63e1c35740a39f26030c0be889902be0a0c017401b80a200046e68ddf0a5a114c00d409987a60bea039c5e50d46032429a86bd00e5025e1c48d0e80ff3f9c378807d87a6) (ReplayFast.packedGroup 6 0x29c1f7852b002a001450385071bca123427f805d0156023c03890f922ae42847f88cc103120cdc03f822b08e2112c2f38db31a821344017864500b216c433d83a5021e3c54496406d85720052020c01505722fcc000820b07de14ac00a848b091a13fc002808f00da1084020406d8002023c51a801507de13fc6108c3b21f2026a020c4590226035200ac3ef0082005422e8c3a8083000402e8c39013e00140478a35008243e40508b6d00da2f5c23284df09c22f7c059ce1d17c101b6050804100da2f92050c041016630ec036d0f9014201b2059c04121f230a40028b810002023c51a805d006205ec75680b28083010402e406d802a01b200bc8df002e231206ac00100e233047f8817d00fe04ac661405d95320afc02e8c3880ff029c6858f2102d2035202ec3ef00ba005403f80db0c3a2af206dc001015e14ac18982b705763794747841d065a037c1808303091a08c406d40df8002032c113848c81b70d9c69b407f80ba01fc057c37d000101fe1f7805d140e17c424580af066e000400a80fb000a023c5b784591a1e062406a807f023902be000816500b900560008ff701f612346f28014814300040ed814680db0004295800505ce3994065806d0ca5017654c83ef00ba0c4c00280af01422f3a057ce1d00490286000808f091617c40508421015e116206ac0011ffe162c060c7eb023902be0008005056e14ac03881db19823fc40be812b19863ffc790811d0fd6391c60a40a181420adc42640a180020e0424682b7062600140e685170a1e04740508c0280bb01741f740a180020adc0a1856a80bb01747238cba80bb00040478a35052e165c189848d0296154415b85f10a560014012805d02a602841a58001000a023c4c2861d055e00ec730898103b23122050cb6d16262ef48dc8bb680770cdc7ac4035814e1bc434c8880805700c401a4005800a0fba00bc21911b10056000852b03b60b9c06590ef0b8a191c2f59116800b005461c80171c8e30d400080a102e6023c51a802b15320c4c15d82b7183a30dc72287dd0f062ccc0028bf280570004050808f146a00ec02f801702e63f5c3a5874f0f6e1d1c8a38cf9015e32cc0158c08815f00043db808f146a027c23c90f10872177c61d85b7033100ee0b98017014202bc30e803a815f00040ed8c288077391c6568cb3192e43e4643803b1f2a0c4c5ac40a1802e37945dd4085810a261c2ec898e810b172c2e98984802f00040b9801705ce032c0f1800103b6023c0a7808080ff00040388f6b089500ee55e873b190d007e000806d03e6031a00bc001002e031c00f80110a5633042e381230866032c87b83011259007e0008015002e031c00e803b091a33040b9808f091604744458459135216048db801f02da06947a982d0803f00040538173002e031c2468015003a00ec4458581236e3304047848b08b20474684852b0b8e02bc51a81670b1e0ff45878131003e190c2d081a90996407403f401f8002005400b80c7003a00ec0b9848d111616040d48001014e05cc00b80c7091a005400e803b1116160408e80af0b1e0ff4587813102ce46dc2788d09003e00442958cc10b8e023c51a837b056a048403fc15b030a19dc21d403b814e11ac2c38175041e17ba00bc001002a02bc0ea81f303c6005c06080a1111603540bb807f035a0004047814b0b0e342424685510a563c8415b8a3502aa16ac87c82a101b600ec04240db81da036c4c385d11311036e2e985dd132501fe000888b02e60054295808f20b23dac03f40d5814e00044458173002a14ac0478523151e416406a807e814300040f180a081830004060801703c607cc0b980150a56023c040888b10d63d948b6807f0d2e03567e484d0818715545f040c18002005c0f181f3002a023c0a580a11116122c06180c0810b188c3168bea807728d401d8e690109030644580150182055433d40c3800200445b786d70865030600081b1002a343c0c9830106060b441b383ad221902860b980818b02123200bc00103c605cc24685810a2e028400e8fd3022e0004047852b02e6078c0f98d41002e12342c085170142030c02d848b085602dc2148e670a2a43e487b80af0dde28d419f83f7056a286418480ed051e06140188edd01010286000808f0a5605cc0f181f31a82005c24685811116122c21580150142459c30680f2814300040f980af011e14ac0b981e31a82005c24685810326343c28b848b085610a4733851521f2171c87b80a1016e0304181815a818300040478a3518f603bc076813e814343dc1fb82b507660cac4964017800201fc2c08973091e170c00b845880ff000444591f11e42455200ac2bd0029005e5b7844a802b000406081e302e6123427f80150b0213dc00b807f01422f0a03fc00109fe05cc06081e3002a12342c08017011e0e440a5848b146a10d47b98459057204b40088d0f060201fc0768bed16562eca03fc62317620f048214017800212340b980c103c600542c0839103aa154427f808f002e43e406a88a500fd035600080c102e6005c87c848d03c600542c082b9011e0e4427f81b1146a1e7c0c280858c462af203fca351cd200ee51a874b0ea21edc3be821d02660f048a38b4e802f000404780c103c612340b980150b020e4429584ff11163c840d8848b23e22dbc2258db305720004053808f05be))) (q (q (ReplayFast.packedGroup 6 0x31c947809680df001420786f507d500460008005091a00442b7857b00de443c156801921f2033c49682f70e5e1ca40428e7d1a720cdc19a833301b647bc0f48c4d0406032c8bc80f681b70004002848d002215ec2b7910f055a006487c80cf125a0bdc037808500aa39f48658d390666036c19a832f000a00ec0d582c881b70004009810b233a031a042c005146a052c077401180020014037910f055a006487c80cf091a28d4496841d05ee43dc68992431a4219ec4588433010a1904008853b018e343c804822710960b22037c001000a443c51a8299055a006487c80cf091a24b4037919b1a1e0bbc19a8d390d0639f42bd814b010a189c1e0406f8002001400c90f9019e24b4246801100de10cc69c856706660bbc48140cf800247142e3806f1a1d03060008d7d1d26438a05dc365095502be00080a702b10296000800504ea3d3c12288988143000400280ba8137000408e91990b810266000806f04fa343a03fc005066a0ce42084077814e000407a8099019500662468001014e001400c807700363674747851700fe20c413d82331fee3794257857f05f604a203fc001000a443c03b801b051a367474780c900fe0174165407f800a145c51a91ef05820e9c0a59245055a171403f80af031501fe00280ee80ef000400c80a11cce01fc2c08e7d00ee04240bb910f01361a8c14380a502c6031c02d8f4f051e2a641548a348137000400280190142399c03f858100aa10c4064844d00ee443c06089ed01b606ac1fd809b0562033a06dc005059d030600080190142399c03f858100aa10c40648e7d089a030469d87231a7215f419980df24e9030605380a11cfa12e473380770032030430386d10356026c7ed40c1800a028400c8e6700fe160403b8e7d0e66254c7ed809b03560b3a03fc005014201dc73e81b71bca01fc16740a1814e000403b8019221e28d4060823321423fdc6f2822705f6031c008843321ee01fc01b80a08183000400280770182145c28790590d460b3206ac22917ad0306002807703a6167c887814b146a03041568e3520b2113469d92451ad6001406a40c180ee074c2cf800503a6443c0a58a35059a015c71a918d089a163406040cf8b8a24b203bc00500ee033c82c80a50599033e06780db00aa15f206dc001000a01dc2bd910f0296033c2f285eb146a036c22680c90b8a03a469d80d481d315ec0a580e9146903be29d808481d30014060c0c10109036e0028e350599033e000811d092a01dc71385750af6006488780c921f2033c00f84f301b612e406c864d01d2091c06f80a58002001405240e9800a0ab469792611f51037e0008005048e0b3206dc001000a032424a8a35029649140b884bf0b8a199406ac029018314ec057c631012900a6014815c81131e7c54340778002001400c808920b210b42198011015e01dc16640af8002029c002919b05f61604804809b24ea1794166409b800217ac06040898002006404486470bda047429a869b127643e42e24089803202242c080a70cb102260538001011201fc01b80190aee3fdc87c924505f649d40748071014e00040028ff7026a03248fc8337059e0c5c12783b28113029c00c8e67096212e42c0808909ea20f2044c00502ae000201bc0a7006d01fe05380050002006435185e5092a142c2ff85830b02055c09c40198002049c246807f0ade15a41a890f70032006c0128e8f20b6042404485eb0e35022605380051d1e15a401291ef03ce03ec2b790c70a4e195c50c80f70a89006600080a7000a12342b7812700fe43dc2b4835101f6443c51a801900aa12c425c8431089a0324044810102120a1c82d809b05620d6c6ff865701432864047409b800203ec2b48127039e3a4c06483a700020d9c6ff812f067d02262b790f7087e00140008e930192210469792611bfe004c08e8539018d0066002856f00fe43dc2b480fb221e02240e58937055a015c71a844d003101fe002856901f6443c51a90591b3a39f40e5811b00fd023e0028c9918c638cc55f4019a1ee03ec01292450112072c04780191ad6023647188e50b9a238200cc0a7011a006427c408f800a28d403fc2ad03ae234a038c005059901b600283db00f20a64036820b00e20ab43a0814b00fe1e7c466407fa12a0a6c3a78747045d01c603c83db041627a4226814b13061e7c099829b169d01b600282c5055a242202ec2c500b3001460c80418c6230e2017c0051c66306200acc19000b010408a804117760004057852b08020004057852b1a6e0004036802f07de14ac00a808f091611646f28059203a34741aa82bd002a00142f385e900ba3f6c03f405d87de37945038db500b9001600080a707de37945038005023a1fac038807f0282017605383ef140e001402e80ab0302074405781351bca056c09b407f80020fbc2468055021e0444113914080e3000405383ef002a0474245848d0136160a02cc001014e01b4017808f002a0fbc24584590a5613fc2e38de5140e123400282bd00b204748f987eb00fe01c404dc9a908863f6a03fc05d015600140e88181087501c6000801507de023c24584591bca02bc73e85fd02b630f202cc00107de0054036802f011e122c22c85e70bd217e451b80a7002a0fbc00280af026a3794503805d015607440c080590cfa0c1c60e4059802a17e449b402f8002) (ReplayFast.packedGroup 6 0x348c70e8e4701d20184245800504160474042800101da014404a40b387de038450380b281c303841f78a07019e15d4074852700420216002848b00ee047450c8097101a021434140e1819e0fbc2ba8a0717cd035e199835f1d9900861f780210919033e24683ee816f122c1f740218bf6050a000c0970136008405b8001011a04e40b18166819702a45dd40c1828e0382022c147008902be0308a98815300546f286391879029e1478131232d029649580e5119d01e604c807881470014610409d8c62005204ac01507b62332049c06f00da0132048c06500de02ba047c26900e5023619b8125023e0504026825b02d9022600f80c9067d018e39d83ae8097023407a8f95011d00ce2b4800501f6012c35f803300c5021619a833301dd020e032809680f301e4060407380f20292026c04d146901be0a28a3480db0a9451a4047808e28d2024c049146901960328a3480d701cc273405f841601ba025cde5009501760bc81d280af0654054405581d60052021c0430029007606c801c806f00dc0a8404f8a220b82026c065012501161ad80e080830254044873b06c500e60aa816f031a03ca01bc04500f900ae29b853f02260272012c16b0049006e00d80f6805300141f7401b800a032a008c139030900263d38e3c800b005400480051531002640b8a3500120a64052802904160044210801b1d1e43e40f7848b085200dc486890f00560e048f783ab0296241446481050f1e0242015c0090036033a004c00500ba2a62002c817146a019c00a8009002200ac3188005085219bc25680410052205c51a80110b262d5c0e18c0b02b601ac01c40418b3a0462002c029102e00ac0048a35015600442c980410b4e001488d834b041643545f98031009d001640b8011000a00a4105814b146a012c074804d00da1f32025c57500950136105815d01d2260a025cfbd0d7e2f02020c02b0c6200a440b80110b26010402b908b102e28d40178c94808328d460581c316ad00ae0048817146a48fc25a802b026a38c48408177008100ae40b8a35006200ac0988ee7010500ae0158009096a0044025859d0b462f6c77c81188097002402a84b51b8e205c91f8029041628d402581c5021a007600e80d702cd012e020817b11ed0106154805f009500ae00484b5247e0154008802b008205a412b8263141101060048dd9026900ae008923f008203c42c3802b096a07bc7b88f5f099d0106271861a805712d491f8011029e3d7c0be4009802201042d38085089a04ac090800900aa48f4258813f09a2079409b4009808200ac00885a70052205c51a8593001100ae0518817146a00a40ca80850022010400285a70156082c015836b029625ec0e5804d0c4e3032015c0110b4e16740148817146a48f42e484a1030200ac60440a3902e28d40148085089a048409580410022164c0e18cd504862ccc02a923d026e12c409f40858052205c51a8031010a1fd43a2874d1faa30d2042cc91002201042d38029102e28d401885931faa1d3c0bf8c04809f02142134005800a013a025c005009500060028001014e028a03ec07d000100ce0028032830b001444c8000805b00b4000406b80d600020c0c0a70fe101ce00080a700e5003e0078000808b029c022417d840a00020bcc19d000105be002816e82eb38840004171800a46a20b6c0a7000a1ad20a8c0a702a105a605384d482cf05f40004165911a00020aec0050ec9056e20d800082b326e40004157800a380a0aac0051261054e00289b2829f029c3614149800a24fa0a3c9a50001050e05386bc8283029c35d413f814e09aa09cc6a3000104de0538440826b029c2fb412f800a318a096c005246504ae8ae80008253466c00041279d260002091cba3000104868398000823b2dbc0004119814e194208bce230001044e053861e821300148634107814e181a080ccc100010326064800081fb383c00040cd819a000207bc005189d03d60028aa081e7001459f40f1814e11c2077c00505dd03a6002840e81c3001420840df814e099a06dc0050591033e00282ca819700141f240c7800a0aaa060c005056101960328000814b0014156409d8196000204dc0c70001025e6878000811f0014551408d800a296a042c75321e61d3a004c7190012301a014cbbb1bca00a2033c00505323062014cbbb01f600a4747809d04f6006c20e8077091a00143678233143232e43188c628053205c51a8029153100de000818f040900a601780291776379487c8639193100a600290f918a900665d28be7195e081c55f4011802a00142468011003243e4067805720b20294887892d01320ac40608a35012e00a407d8e1d01ce15bc01b8627157900de496835b20b23fbc04681cf058600dc078808e8053001404b910f0022006487c80cf00ae4164052892d023228d40428db70052019c04483c105d20352033c0a700020014887848d0022006487c80cf00ae4164052892d023236dc04c82b106b6210473384b90b02026c39986071fb603f4033916b030d026e37886990135029617b8d3b0149021604b801120b212348878057003243e406785770af60214257892d0132001400080a7023221049308d2f02a228d414c83151132032c00e805b03c6089c7d480e108e209642fd82c3143206041548a9c812f01740084085800200142bd822d134a)) (q (ReplayFast.packedGroup 6 0x2e04183190016007c0168099018d007e032809b0252007200dc0210036019404d81290006011c0418009000a013c1058a6500de002c00ecdd90565002e023800a8037000c0238321003603640d5801f0122042a00dc0030012019404d8047009e082c0468dd902cd001e00191ef000e2a6200cc2fd1209005e00a82fd122900466ec803a801701940948016800f000c00482c3063e014c027820b0016019404180930252001c008801781120092008c0531bb20654032809b02520014105801d056604442508807003607ac3188c8a800f0b0c003873b004232aa005c0a3009e000c18f82c30022008c0ca8c2902023cbc0ea806700150046826874f0f5e1d1c018904f1dea108c05391dc801b013c1ed8c1c801700846558807094244f40568ba08013004c61e40078042001464040038146001c0278003002a0f6c005879f001a00540088f8f001229741618a588023008454d400d80421e7c0218ac31f1e29a2005c0210006001c02780050416002c031804100a9002e010804f000600541ed84551e260154099860906d5001e027801507b600da001c04f04160194005800300020162001c0210016019404d81d5000e001402780170be2122c24681610aa2004444e812d07b6000c00c8f0d0b2609440068cad1fca1b0463940198042004c027812d07b2027c01590c50e961f0c6418b4918fe136402b90f10946129c23c86890a6604ec2d7880880070084027820b113a037408181951e260b0c001401195320084027800b002e006400284bd00ca026c1058d8105fa040c48688dd0132072c0b180108033008400d8039100e0084025801a802f01c40108005097a013c105800b002e007c0248083004a00f400c8039042600fc467814d05fa0d84486403f8042115444e403d8042001c032809b009e082c1eb81d302c6057c064804900ca026c04183b101be013405d81130e6500960328129030a055c035804c8033008400284bd11ba04b4032812907ae173c0368088802f012403280690135002e0108065000e0014027820b07ae00942b781270306072c08d8017097a053446e83610b9e04b2003c013009e04bc1ed80450026013c0308cb50156001c032809b0306075459980210026082c00c400780260174027812f00be0f641ed83e11666004c09790250e9e1d9c3a38195007a12947938133007e002c043800701a2197403d831105221e2a030c05d009e017c88580131671017e00980211889017600980051911013e01a8bba808b2a6401bc06100b100ae0108c228047008461a401387de02a401083ef0de6008c009807f008a00ac01b81070d9a1984062403787de0114379802b002a286468e803705fa1c4448b404580420fbc37980808027008401186f3002601142c0805d002a013c4a2405d8042157406180210aba2f7a027c6f302ba0f745e5404582e60084379801500be0452009c023008a004c00a803707c6045201bc3ef0de6252c37b802b1299004e010803707de001437983b1075a01746c88ceb021e004c19a8d17009e004407c405d8de600dc02280c500420eb41d8812700f21a4403e86c901921b9c3358669067e01c408783610a51011601b805d00421bcc2c083ef000a284c02286611b2219f467583b1073e0cdc087801302ce49ac25d405d8de601da01bc0370de601d402e807680eb00dc3798077004203f408d802107de001425e88d911ba04b41f1813c806f00841f78005097a1bcc01b83b1075a01d42c080fd1666046c83088d911d244a438088e480eb00841f780050de601d4096813d07c6284c46c89451b220854466407580420fbc00284bd12be250c3838958806f008437980370b020116022894d12961be44a24045808a25e43898968808b1bec3838966806f008402e80fd023623a446c86fb11cd008e1f786f30212051c07480c1008a05241d4835f06ba00dc011808500ea00843798581005a005407f825d052615745d5408580ea00747d4407f858e016203ac02107de001425e86f30b021c3c12e808b0aba04f40528b1a8047008437983ef006e03041af80e90752042407e899b0046009408d402380421bcc08483ef008a03a4060835f06ba00dc07e8147029201fc0a9800523de004c087807514ca042c3378023010a02d203ac6f302120fbc07483a901820d7c1ae803723de051c0a4801300fe014c03a8085813614e40088070806f01dc015c0370056123203cc0370056139a02ec02101f60172035c2831186487a034c08d02cd0086010805880a3047c739403581520fba016c047009900860168021070202ba016c0b7005a014400a86f307de00843638e1d00ee00d47f2880d011e0a6407f4035805a02841f78e1d0de6281c01086c70069014637983ef140e008436380831c3a122c0b0808500d601fc0b8403580d201fc042402d805a00ce05183ee805b0fbc05c8c3c80430fbc059820b0042001402880350ad200b4069818121263d7c22784b703920474073817502b200cc91b4035812a02cc01a815d041603a400286830916047404b812900f2058403591c5017e055c484407980f225242ee8908812b02cc1058337066a122c034c005023a059c2748010806b0144010857500d21cc411d803502ca036a034c02100a2036c2ba816500d203c404a85e901ad02560348d390a390146059820b0042) (ReplayFast.packedGroup 4 0x59002a002400280110026000454c8009002e013c06785510026001c00181950346357c0074003802e001c02780cf0aa23c2c3bd8003001a3c4c161800a800f001c00b804f019e15440ca800f0ef61d34058401783aa026c00ac065000b027461c8005153200cc162801517e60a4c23340139bca0fba008cdd907dd000e0019160801f000c110400d804231ca005c021180d001e014802a800b008c0098c3d006630e40178067000600d400a81a30e9e00143a9878905fe0b543a8877d0e8e001c0ea80cd00b63722003c003006a2f5c0ca8221043615442ab80d5192610bc0078b98800b000c1f7801503461d4c3c482ff05aa045c0ea874f0f5e1d443be8f131d9e189c21780cb00060fbc08b81d5032a08842a8855709122ccc09183c702722e7c60481630179000e1f78003001a0052001c007001601cc00a8003009e082c1eb800500320042002c007001601cc1eb8015004e0a6400480050036005c2e8843f122615840fc401b800e000c8f7807100160054003829900e6013c1f083810012000c07185f10d82123448b87230cb63c0448c873f0d0e204409d401986320eac2e7820d04260e34028818a8023006400a400b80ca026c0948003008e001c004804f0416002c00d81ab00220074026401180ca026c04c8011018d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26010 : (runProg 6 (evenMask 217) (s26010,get4 s26010 0) p26010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h56 h72 h85 h86 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s26010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z772,Z5405,Z772,Z772⟩,⟨Z1649,(R (R Z7515 u44 44) u108 108),Z1649,Z1649⟩,Z2806⟩,⟨⟨(R Z165 u36 36),Z4296,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u91 Z971 91),(R (R Z6933 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1974 37),(R (R Z7748 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨⟨Z498,(R (R Z4783 u8 8) u72 72),Z498,Z498⟩,⟨(R u86 Z1228 86),(R (R Z7153 u44 44) u108 108),(R u86 Z1228 86),(R u86 Z1228 86)⟩,(R Z2350 u38 38),Z3271⟩,⟨⟨Z676,Z4931,Z676,Z676⟩,⟨Z1500,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z1500,Z1500⟩,(R Z2484 u108 108),Z3491⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3984 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z801 u8 8),Z5854,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1712,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),Z1712,Z1712⟩,(R u56 Z2863 56)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4550,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1026,Z6976,Z1026,Z1026⟩,⟨Z2117,(R (R Z7798 u44 44) u108 108),Z2117,Z2117⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z546 91),(R (R Z4817 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1352,(R (R Z7202 u21 21) u85 85),Z1352,Z1352⟩,(R Z2379 u102 102),Z3294⟩,⟨⟨Z698,(R Z5078 u36 36),Z698,Z698⟩,⟨Z1536,(R (R Z7380 u44 44) u108 108),Z1536,Z1536⟩,Z2577,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4020 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z829 u72 72),Z6854,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1811,(R (R Z7620 u21 21) u85 85),Z1811,Z1811⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z324 u8 8),Z4708,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u86 Z1138 86),Z7022,(R u86 Z1138 86),(R u86 Z1138 86)⟩,(R Z2167 u108 108),Z3199⟩,⟨⟨Z602,(R (R (R Z4849 u8 8) u36 36) u72 72),Z602,Z602⟩,⟨(R u27 Z1395 27),Z7235,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2421,Z3341⟩,⟨⟨Z714,Z5172,Z714,Z714⟩,⟨(R u27 Z1570 27),(R (R Z7420 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2641 u116 116) u123 123),Z3663⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u86 Z916 86),Z6909,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u37 Z1881 37),(R (R Z7671 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z455 u89 89),(R (R Z4762 u8 8) u72 72),(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1181,Z7085,Z1181,Z1181⟩,(R u37 Z2291 37),Z3246⟩,⟨⟨Z647,(R (R Z4876 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1428 91),Z7282,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2450,Z3390⟩,⟨⟨Z751,Z5352,Z751,Z751⟩,⟨Z1623,(R (R Z7469 u44 44) u108 108),Z1623,Z1623⟩,(R u37 Z2703 37),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z776,Z5599,Z776,Z776⟩,⟨Z1653,(R (R Z7547 u44 44) u108 108),Z1653,Z1653⟩,(R u56 Z2815 56)⟩,⟨⟨Z176,Z4452,Z176,Z176⟩,⟨(R u91 Z980 91),Z6940,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7753 u44 44) u108 108),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u57 Z3110 57)⟩,⟨⟨Z504,(R (R Z4788 u8 8) u72 72),Z504,Z504⟩,⟨(R (R Z1252 u72 72) u120 120),Z7178,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R Z2355 u38 38),(R u56 Z3275 56)⟩,⟨⟨Z680,Z4949,Z680,Z680⟩,⟨Z1506,(R (R Z7336 u44 44) u108 108),Z1506,Z1506⟩,(R u121 Z2523 121),Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3996 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,(R (R Z6772 u44 44) u108 108),Z809,Z809⟩,⟨Z1752,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z1752,Z1752⟩,(R u56 Z2867 56)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4594,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1036,(R (R Z6994 u44 44) u108 108),Z1036,Z1036⟩,⟨(R Z2140 u44 44),(R (R Z7818 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3174⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1356 u89 89),Z7213,(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2388,Z3302⟩,⟨⟨Z702,Z5085,Z702,Z702⟩,⟨(R u86 Z1541 86),Z7400,(R u86 Z1541 86),(R u86 Z1541 86)⟩,Z2587,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4028 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z872 65),(R (R Z6866 u44 44) u108 108),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1815,(R (R Z7625 u21 21) u85 85),Z1815,Z1815⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4735 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u86 (R Z1142 u85 85) 86),Z7036,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,Z2207,Z3205⟩,⟨⟨Z612,(R (R Z4856 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1399 27),(R (R Z7250 u44 44) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2430 u103 103),Z3359⟩,⟨⟨Z718,Z5178,Z718,Z718⟩,⟨(R u91 Z1586 91),(R (R Z7427 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2646 u123 123),Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4150 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z922 86),Z6914,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u101 Z1899 101),Z7676,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z475,(R (R Z4767 u8 8) u72 72),Z475,Z475⟩,⟨Z1193,(R (R Z7097 u21 21) u85 85),Z1193,Z1193⟩,(R u101 Z2311 101),(R Z3258 u123 123)⟩,⟨⟨Z656,(R (R Z4888 u8 8) u72 72),Z656,Z656⟩,⟨Z1447,Z7296,Z1447,Z1447⟩,Z2463,Z3417⟩,⟨⟨Z755,(R Z5363 u36 36),Z755,Z755⟩,⟨Z1630,Z7476,Z1630,Z1630⟩,(R u101 Z2734 101),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,Z5695,Z787,Z787⟩,⟨Z1657,Z7558,Z1657,Z1657⟩,Z2850⟩,⟨⟨Z187,Z4480,Z187,Z187⟩,⟨Z995,(R (R Z6952 u44 44) u108 108),Z995,Z995⟩,⟨(R u57 Z2067 57),(R (R Z7776 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3132 121)⟩,⟨⟨Z509,(R (R Z4793 u8 8) u72 72),Z509,Z509⟩,⟨(R Z1329 u25 25),Z7187,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2361,(R u56 Z3279 56)⟩,⟨⟨Z684,Z5044,Z684,Z684⟩,⟨Z1513,(R (R Z7346 u44 44) u108 108),Z1513,Z1513⟩,Z2537,Z3570⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4004 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z816,(R (R Z6806 u21 21) u85 85),Z816,Z816⟩,⟨(R Z1761 u102 102),(R (R Z7610 u21 21) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4662,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R Z1040 u116 116),Z7008,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2152,(R (R Z7824 u44 44) u108 108),Z2152,Z2152⟩,Z3186⟩,⟨⟨Z565,(R (R Z4836 u8 8) u72 72),Z565,Z565⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7219 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2404,(R Z3311 u120 120)⟩,⟨⟨Z706,Z5127,Z706,Z706⟩,⟨(R u86 Z1546 86),Z7409,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R Z2591 u116 116),Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4040 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z904 u22 22),Z6886,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1851,Z7646,Z1851,Z1851⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z408 1),(R (R Z4751 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u86 (R Z1146 u85 85) 86),Z7057,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,(R (R Z2219 u108 108) u123 123),Z3209⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1404 27),(R (R Z7265 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2435,Z3376⟩,⟨⟨Z722,Z5191,Z722,Z722⟩,⟨(R u91 Z1596 91),Z7441,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u56 (R u52 Z2652 52) 56),Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z927 86),(R (R Z6919 u21 21) u85 85),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7705 u44 44) u108 108),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u121 Z2981 121)⟩,⟨⟨Z484,(R (R Z4772 u8 8) u72 72),Z484,Z484⟩,⟨(R Z1197 u85 85),Z7108,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2320 101),(R Z3263 u123 123)⟩,⟨⟨Z668,(R (R Z4895 u8 8) u72 72),Z668,Z668⟩,⟨Z1476,(R (R Z7307 u21 21) u85 85),Z1476,Z1476⟩,Z2470,Z3443⟩,⟨⟨Z760,Z5370,Z760,Z760⟩,⟨Z1640,(R (R Z7493 u21 21) u85 85),Z1640,Z1640⟩,Z2753,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3974 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z796,Z5750,Z796,Z796⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z191,Z4536,Z191,Z191⟩,⟨(R u52 Z1008 52),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u121 Z2102 121),(R (R Z7781 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4798 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1345,(R (R Z7195 u44 44) u108 108),Z1345,Z1345⟩,Z2371,Z3283⟩,⟨⟨Z688,Z5066,Z688,Z688⟩,⟨(R u86 Z1531 86),(R (R Z7363 u44 44) u108 108),(R u86 Z1531 86),(R u86 Z1531 86)⟩,(R u52 Z2557 52),Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z825 u72 72),(R (R Z6822 u44 44) u108 108),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1788 u36 36),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u56 (R u52 Z2877 52) 56)⟩,⟨⟨Z300,Z4676,Z300,Z300⟩,⟨(R u86 Z1134 86),(R (R Z7017 u44 44) u108 108),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2163,(R (R Z7831 u44 44) u108 108),Z2163,Z2163⟩,Z3195⟩,⟨⟨(R Z589 u44 44),(R (R Z4843 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1387 91),(R (R Z7226 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2412,(R Z3316 u120 120)⟩,⟨⟨Z710,(R Z5152 u36 36),Z710,Z710⟩,⟨(R u27 Z1559 27),(R (R Z7415 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2600 52),Z3644⟩⟩,⟨⟨⟨Z87,(R (R Z4048 u8 8) u72 72),Z87,Z87⟩,⟨(R Z909 u22 22),Z6903,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R (R Z1868 u108 108) u116 116),Z7665,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z437 65),(R (R Z4757 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1167,(R (R Z7069 u21 21) u85 85),Z1167,Z1167⟩,(R u37 Z2278 37),(R Z3233 u59 59)⟩,⟨⟨Z640,(R (R Z4869 u8 8) u72 72),Z640,Z640⟩,⟨(R u91 Z1424 91),(R (R Z7276 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2443,Z3384⟩,⟨⟨Z728,Z5262,Z728,Z728⟩,⟨Z1614,(R (R Z7461 u44 44) u108 108),Z1614,Z1614⟩,(R u56 (R u52 Z2660 52) 56),Z3743⟩⟩,⟨⟨⟨Z141,Z4184,Z141,Z141⟩,⟨(R u27 Z954 27),Z6924,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1969 37),(R (R Z7716 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3091⟩,⟨⟨Z491,(R (R Z4776 u8 8) u72 72),Z491,Z491⟩,⟨(R u56 Z1208 56),(R (R Z7130 u44 44) u108 108),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2341,Z3267⟩,⟨⟨Z672,(R (R Z4903 u8 8) u72 72),Z672,Z672⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7313 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2477,Z3469⟩,⟨⟨Z766,(R Z5379 u36 36),Z766,Z766⟩,⟨Z1644,(R (R Z7505 u44 44) u108 108),Z1644,Z1644⟩,(R u86 Z2786 86),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z773,Z5409,Z773,Z773⟩,⟨Z1650,(R (R Z7524 u44 44) u108 108),Z1650,Z1650⟩,(R u56 Z2810 56)⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z4304,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z973 91),Z6935,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2011,(R (R Z7749 u44 44) u108 108),Z2011,Z2011⟩,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z499,(R (R Z4785 u8 8) u72 72),Z499,Z499⟩,⟨(R u86 Z1229 86),(R (R Z7157 u44 44) u108 108),(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R Z2351 u38 38),(R u56 Z3272 56)⟩,⟨⟨Z677,Z4941,Z677,Z677⟩,⟨Z1501,(R (R Z7329 u21 21) u85 85),Z1501,Z1501⟩,(R Z2486 u108 108),Z3495⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3986 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z804,Z5860,Z804,Z804⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7591 u21 21) u85 85),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u56 (R u52 Z2864 52) 56)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4568 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1027,Z6977,Z1027,Z1027⟩,⟨Z2124,(R (R Z7800 u44 44) u108 108),Z2124,Z2124⟩,Z3155⟩,⟨⟨(R u91 Z548 91),(R (R Z4824 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1353,Z7205,Z1353,Z1353⟩,(R Z2380 u102 102),Z3296⟩,⟨⟨Z699,Z5081,Z699,Z699⟩,⟨(R u86 Z1537 86),(R (R Z7381 u44 44) u108 108),(R u86 Z1537 86),(R u86 Z1537 86)⟩,Z2584,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4022 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z830,(R (R Z6856 u44 44) u108 108),Z830,Z830⟩,⟨(R Z1812 u103 103),(R (R Z7621 u21 21) u85 85),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u121 Z2932 121)⟩,⟨⟨Z343,Z4726,Z343,Z343⟩,⟨(R u86 Z1139 86),Z7024,(R u86 Z1139 86),(R u86 Z1139 86)⟩,(R Z2169 u108 108),Z3200⟩,⟨⟨Z603,(R (R Z4850 u8 8) u72 72),Z603,Z603⟩,⟨(R u27 Z1396 27),Z7238,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2424,Z3351⟩,⟨⟨Z715,Z5175,Z715,Z715⟩,⟨(R u91 Z1580 91),(R (R Z7421 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2642 u116 116) u123 123),Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4124,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z918,(R (R Z6910 u44 44) u108 108),Z918,Z918⟩,⟨(R u37 Z1885 37),(R (R Z7672 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z459,(R (R Z4763 u8 8) u72 72),Z459,Z459⟩,⟨Z1182,(R (R Z7088 u44 44) u108 108),Z1182,Z1182⟩,(R u101 Z2304 101),Z3251⟩,⟨⟨Z648,(R (R Z4882 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1429 91),Z7286,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2451,Z3412⟩,⟨⟨Z752,(R Z5353 u36 36),Z752,Z752⟩,⟨Z1626,(R (R Z7471 u44 44) u108 108),Z1626,Z1626⟩,(R u37 Z2712 37),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z777,Z5674,Z777,Z777⟩,⟨Z1654,(R (R Z7549 u44 44) u108 108),Z1654,Z1654⟩,Z2819⟩,⟨⟨Z181,Z4460,Z181,Z181⟩,⟨(R u91 Z982 91),Z6941,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z7760,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,(R u57 Z3112 57)⟩,⟨⟨Z506,(R (R (R Z4789 u8 8) u36 36) u72 72),Z506,Z506⟩,⟨Z1307,(R (R Z7181 u44 44) u108 108),Z1307,Z1307⟩,Z2356,Z3276⟩,⟨⟨Z681,Z4980,Z681,Z681⟩,⟨Z1507,Z7337,Z1507,Z1507⟩,(R u121 Z2525 121),Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3998 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,(R (R Z6786 u44 44) u108 108),Z810,Z810⟩,⟨Z1753,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z1753,Z1753⟩,(R u56 Z2869 56)⟩,⟨⟨Z247,Z4604,Z247,Z247⟩,⟨(R Z1037 u116 116),Z6995,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2141 u44 44),(R (R Z7820 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3178⟩,⟨⟨(R u91 Z557 91),(R (R Z4829 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1357 u89 89),(R (R Z7216 u21 21) u85 85),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2389,Z3303⟩,⟨⟨Z703,Z5115,Z703,Z703⟩,⟨(R u86 Z1543 86),(R (R Z7404 u44 44) u108 108),(R u86 Z1543 86),(R u86 Z1543 86)⟩,(R Z2588 u116 116),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4030 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z878 u85 85) u89 89),(R (R Z6867 u44 44) u108 108),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R Z1817 u103 103),(R (R Z7631 u21 21) u85 85),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4738 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u86 (R Z1143 u85 85) 86),Z7037,(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,Z2211,Z3206⟩,⟨⟨(R Z613 u108 108),(R (R Z4857 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1401 27),Z7251,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2432 u103 103),Z3372⟩,⟨⟨Z719,Z5180,Z719,Z719⟩,⟨(R u91 Z1590 91),(R (R Z7437 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 (R u52 Z2648 52) 56),Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4152 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z923,Z6915,Z923,Z923⟩,⟨(R u101 Z1901 101),Z7680,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z478,(R (R Z4768 u8 8) u72 72),Z478,Z478⟩,⟨Z1194,(R (R Z7099 u21 21) u85 85),Z1194,Z1194⟩,(R u101 Z2313 101),(R Z3259 u123 123)⟩,⟨⟨Z657,(R (R Z4889 u8 8) u72 72),Z657,Z657⟩,⟨Z1450,Z7299,Z1450,Z1450⟩,Z2464,Z3432⟩,⟨⟨Z757,Z5366,Z757,Z757⟩,⟨Z1631,Z7486,Z1631,Z1631⟩,(R u101 Z2738 101),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z789,Z5735,Z789,Z789⟩,⟨Z1658,Z7560,Z1658,Z1658⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R Z188 u72 72),Z4520,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1001,Z6953,Z1001,Z1001⟩,⟨(R u121 Z2093 121),(R (R Z7777 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z510,(R (R Z4794 u8 8) u72 72),Z510,Z510⟩,⟨(R Z1330 u25 25),(R (R Z7189 u21 21) u85 85),(R Z1330 u25 25),(R Z1330 u25 25)⟩,Z2362,Z3280⟩,⟨⟨Z685,Z5048,Z685,Z685⟩,⟨(R Z1524 u22 22),Z7347,(R Z1524 u22 22),(R Z1524 u22 22)⟩,Z2541,Z3572⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4006 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z819,(R (R Z6810 u21 21) u85 85),Z819,Z819⟩,⟨(R Z1763 u102 102),(R (R Z7611 u21 21) u85 85),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u56 Z2874 56)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4664,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1041 u116 116),(R (R Z7009 u44 44) u108 108),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2160,(R (R Z7825 u44 44) u108 108),Z2160,Z2160⟩,Z3187⟩,⟨⟨Z576,(R (R Z4838 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2406,(R Z3312 u120 120)⟩,⟨⟨Z707,Z5136,Z707,Z707⟩,⟨Z1549,Z7410,Z1549,Z1549⟩,Z2592,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4042 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z905 u22 22),(R (R Z6894 u44 44) u108 108),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1857,Z7647,Z1857,Z1857⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z411 1),(R (R Z4752 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1147 86),(R (R Z7061 u44 44) u108 108),(R u86 Z1147 86),(R u86 Z1147 86)⟩,(R (R Z2220 u108 108) u123 123),Z3210⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4863 u8 8) u36 36) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1421 91),(R (R Z7272 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2437,Z3378⟩,⟨⟨Z723,Z5199,Z723,Z723⟩,⟨(R u91 Z1597 91),(R (R Z7446 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 (R u52 Z2654 52) 56),Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z928 86),Z6920,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u37 Z1959 37),(R (R Z7712 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z485,(R (R Z4773 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1198 u85 85),(R (R Z7111 u44 44) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2322 101),Z3264⟩,⟨⟨Z669,(R (R Z4896 u8 8) u72 72),Z669,Z669⟩,⟨Z1483,Z7308,Z1483,Z1483⟩,Z2471,Z3445⟩,⟨⟨Z761,Z5372,Z761,Z761⟩,⟨Z1641,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1641,Z1641⟩,(R u56 Z2764 56),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3978 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z798 u8 8),Z5751,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7572 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2858 u103 103)⟩,⟨⟨(R Z192 u72 72),Z4542,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1016,(R (R Z6965 u21 21) u85 85),Z1016,Z1016⟩,⟨(R u121 Z2106 121),Z7785,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4813 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1347,Z7196,Z1347,Z1347⟩,Z2374,(R u56 Z3284 56)⟩,⟨⟨Z689,Z5072,Z689,Z689⟩,⟨Z1533,Z7371,Z1533,Z1533⟩,Z2560,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4014 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z826,(R (R Z6832 u44 44) u108 108),Z826,Z826⟩,⟨(R Z1789 u36 36),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R Z321 u8 8),Z4684,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u86 Z1135 86),(R (R Z7019 u44 44) u108 108),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R Z2164 u108 108),(R (R Z7832 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3196⟩,⟨⟨Z592,(R (R Z4846 u8 8) u72 72),Z592,Z592⟩,⟨(R u91 Z1388 91),Z7228,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2414,Z3322⟩,⟨⟨Z711,Z5163,Z711,Z711⟩,⟨(R u27 Z1560 27),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2606,Z3645⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,⟨(R u86 Z910 86),Z6905,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7667 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1168,Z7071,Z1168,Z1168⟩,(R u37 Z2281 37),Z3239⟩,⟨⟨Z642,(R (R Z4873 u8 8) u72 72),Z642,Z642⟩,⟨(R u91 Z1425 91),(R (R Z7277 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2444,Z3385⟩,⟨⟨Z729,Z5282,Z729,Z729⟩,⟨Z1620,Z7462,Z1620,Z1620⟩,(R u52 Z2662 52),Z3746⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4210,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z964 91),(R (R Z6925 u44 44) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1970 37),(R (R Z7717 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R (R Z3099 u108 108) u116 116) u123 123)⟩,⟨⟨Z492,(R (R Z4777 u8 8) u72 72),Z492,Z492⟩,⟨(R u56 Z1210 56),Z7131,(R u56 Z1210 56),(R u56 Z1210 56)⟩,Z2342,Z3268⟩,⟨⟨Z673,Z4905,Z673,Z673⟩,⟨(R Z1496 u89 89),Z7315,(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2481,Z3470⟩,⟨⟨Z768,(R Z5380 u36 36),Z768,Z768⟩,⟨Z1645,Z7506,Z1645,Z1645⟩,(R u86 Z2788 86),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,Z5415,Z774,Z774⟩,⟨Z1651,(R (R Z7532 u44 44) u108 108),Z1651,Z1651⟩,(R u56 Z2811 56)⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z4424,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z977 91),Z6936,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7751 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3105⟩,⟨⟨Z501,(R (R Z4786 u8 8) u72 72),Z501,Z501⟩,⟨Z1232,Z7173,Z1232,Z1232⟩,(R Z2353 u38 38),(R u56 Z3273 56)⟩,⟨⟨Z678,Z4946,Z678,Z678⟩,⟨Z1503,(R (R Z7330 u21 21) u85 85),Z1503,Z1503⟩,(R u121 Z2516 121),Z3539⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3988 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z806,(R (R Z6724 u44 44) u108 108),Z806,Z806⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7595 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4572 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1029,Z6982,Z1029,Z1029⟩,⟨Z2135,(R (R Z7802 u44 44) u108 108),Z2135,Z2135⟩,Z3158⟩,⟨⟨(R u91 Z550 91),(R (R Z4826 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1354 u89 89),(R (R Z7208 u44 44) u108 108),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R Z2381 u102 102),Z3297⟩,⟨⟨Z700,Z5082,Z700,Z700⟩,⟨Z1539,(R (R Z7382 u44 44) u108 108),Z1539,Z1539⟩,Z2585,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4024 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z859 65),(R (R Z6863 u44 44) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1813 u103 103),(R (R Z7622 u21 21) u85 85),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z347 u72 72),(R (R Z4733 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u86 Z1140 86),Z7026,(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z2170,Z3201⟩,⟨⟨Z605,(R (R Z4852 u8 8) u72 72),Z605,Z605⟩,⟨(R u27 Z1397 27),(R (R Z7241 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2427,Z3352⟩,⟨⟨Z716,Z5176,Z716,Z716⟩,⟨(R u91 Z1584 91),Z7424,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2644 u116 116) u123 123),Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z920 86),Z6911,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7673,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2975 121)⟩,⟨⟨Z471,(R (R Z4765 u8 8) u72 72),Z471,Z471⟩,⟨Z1183,Z7089,Z1183,Z1183⟩,(R u101 Z2307 101),Z3252⟩,⟨⟨Z651,(R (R Z4886 u8 8) u72 72),Z651,Z651⟩,⟨(R u91 Z1430 91),Z7290,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2455,Z3413⟩,⟨⟨Z753,Z5354,Z753,Z753⟩,⟨Z1628,(R (R Z7472 u44 44) u108 108),Z1628,Z1628⟩,(R u101 Z2729 101),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,Z5675,Z780,Z780⟩,⟨Z1655,(R (R Z7550 u44 44) u108 108),Z1655,Z1655⟩,Z2821⟩,⟨⟨Z182,Z4472,Z182,Z182⟩,⟨Z985,Z6945,Z985,Z985⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7762,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,(R u57 Z3116 57)⟩,⟨⟨Z507,(R (R Z4790 u8 8) u72 72),Z507,Z507⟩,⟨Z1323,Z7182,Z1323,Z1323⟩,Z2358,Z3277⟩,⟨⟨Z682,Z5003,Z682,Z682⟩,⟨Z1510,Z7338,Z1510,Z1510⟩,(R u121 Z2529 121),Z3564⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4000 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z813,(R (R Z6793 u21 21) u85 85),Z813,Z813⟩,⟨(R Z1759 u102 102),(R (R Z7606 u21 21) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u56 (R u52 Z2870 52) 56)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4614,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1038 u116 116),Z7000,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2148,(R (R Z7821 u44 44) u108 108),Z2148,Z2148⟩,Z3180⟩,⟨⟨(R u91 Z558 91),(R (R Z4832 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1358 u89 89),(R (R Z7217 u21 21) u85 85),(R Z1358 u89 89),(R Z1358 u89 89)⟩,Z2392,Z3306⟩,⟨⟨Z704,Z5116,Z704,Z704⟩,⟨(R u86 Z1544 86),Z7405,(R u86 Z1544 86),(R u86 Z1544 86)⟩,(R Z2589 u116 116),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4032 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R (R Z6868 u44 44) u108 108),Z883,Z883⟩,⟨Z1845,(R (R Z7636 u44 44) u108 108),Z1845,Z1845⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z352 u103 103),(R (R Z4740 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u86 (R Z1144 u85 85) 86),Z7038,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,Z2214,Z3207⟩,⟨⟨(R Z614 u108 108),(R (R Z4858 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1402 27),Z7256,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2433 u103 103),Z3373⟩,⟨⟨Z720,Z5184,Z720,Z720⟩,⟨(R u91 Z1591 91),Z7438,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2649 52),Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,Z6916,Z924,Z924⟩,⟨(R u101 Z1902 101),Z7691,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z480,(R (R Z4770 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1195 u85 85),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u101 Z2316 101),(R Z3260 u123 123)⟩,⟨⟨Z665,(R (R Z4891 u8 8) u72 72),Z665,Z665⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7300 u44 44) u108 108),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2465,Z3437⟩,⟨⟨Z758,Z5367,Z758,Z758⟩,⟨Z1632,Z7488,Z1632,Z1632⟩,(R u101 Z2740 101),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z5737,Z790,Z790⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7566,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z189 u72 72),Z4524,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u52 Z1002 52),Z6958,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u121 Z2096 121),(R (R Z7779 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3137 121)⟩,⟨⟨Z511,(R (R Z4796 u8 8) u72 72),Z511,Z511⟩,⟨(R Z1331 u25 25),Z7191,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2367,(R u56 Z3281 56)⟩,⟨⟨Z686,Z5057,Z686,Z686⟩,⟨(R Z1526 u22 22),(R (R Z7355 u44 44) u108 108),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u52 Z2553 52),Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4008 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z822,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z822,Z822⟩,⟨Z1765,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z1765,Z1765⟩,(R u56 Z2875 56)⟩,⟨⟨(R u86 Z290 86),Z4666,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1132 86),Z7010,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2161,(R (R Z7826 u44 44) u108 108),Z2161,Z2161⟩,Z3188⟩,⟨⟨Z577,(R (R (R Z4839 u8 8) u36 36) u72 72),Z577,Z577⟩,⟨(R u91 Z1380 91),(R (R Z7224 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2409,(R Z3314 u120 120)⟩,⟨⟨Z708,Z5139,Z708,Z708⟩,⟨(R u27 Z1554 27),(R (R Z7412 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2593 u116 116),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4044 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z906 u22 22),Z6901,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z7653 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z417 1),(R (R Z4755 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1148,Z7062,Z1148,Z1148⟩,(R (R Z2221 u108 108) u123 123),Z3211⟩,⟨⟨Z618,(R (R (R Z4865 u8 8) u36 36) u72 72),Z618,Z618⟩,⟨(R u91 Z1422 91),(R (R Z7273 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2438,Z3380⟩,⟨⟨Z724,Z5241,Z724,Z724⟩,⟨(R u91 Z1598 91),Z7447,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2656 52),Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4178,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,Z6921,Z933,Z933⟩,⟨(R u37 Z1960 37),(R (R Z7713 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2998⟩,⟨⟨Z486,(R (R (R Z4774 u8 8) u36 36) u72 72),Z486,Z486⟩,⟨Z1201,Z7112,Z1201,Z1201⟩,Z2325,Z3265⟩,⟨⟨Z670,(R (R Z4901 u8 8) u72 72),Z670,Z670⟩,⟨Z1489,Z7309,Z1489,Z1489⟩,Z2475,Z3446⟩,⟨⟨Z764,(R Z5373 u36 36),Z764,Z764⟩,⟨Z1642,(R (R Z7496 u21 21) u85 85),Z1642,Z1642⟩,(R (R Z2778 u22 22) u38 38),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3980 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z799 u8 8),(R Z5776 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R Z193 u72 72),Z4544,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1018,(R (R Z6970 u21 21) u85 85),Z1018,Z1018⟩,⟨(R u121 Z2109 121),Z7789,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z541 91),(R (R Z4814 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1348,Z7197,Z1348,Z1348⟩,(R Z2376 u102 102),Z3291⟩,⟨⟨Z690,Z5075,Z690,Z690⟩,⟨(R u86 Z1534 86),(R (R Z7377 u44 44) u108 108),(R u86 Z1534 86),(R u86 Z1534 86)⟩,Z2573,Z3603⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4016 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z827 u72 72),(R (R Z6841 u44 44) u108 108),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1799,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z1799,Z1799⟩,(R u56 Z2879 56)⟩,⟨⟨(R Z322 u8 8),Z4692,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u86 Z1136 86),(R (R Z7020 u44 44) u108 108),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R Z2165 u108 108),Z7836,(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z3197⟩,⟨⟨Z593,(R (R Z4847 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1390 91),(R (R Z7231 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2415,Z3337⟩,⟨⟨Z712,Z5165,Z712,Z712⟩,⟨(R u27 Z1565 27),(R (R Z7417 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2632,Z3651⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4080,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z911,Z6906,Z911,Z911⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z7668 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4759 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1170 u21 21),Z7072,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u37 Z2284 37),Z3240⟩,⟨⟨Z643,(R (R Z4874 u8 8) u72 72),Z643,Z643⟩,⟨(R u91 Z1426 91),Z7278,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2445,Z3386⟩,⟨⟨Z733,Z5301,Z733,Z733⟩,⟨Z1621,Z7467,Z1621,Z1621⟩,(R u56 (R u52 Z2665 52) 56),Z3747⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4226,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z967 91),Z6926,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1971 37),Z7720,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z495,(R (R Z4781 u8 8) u72 72),Z495,Z495⟩,⟨(R u56 Z1219 56),Z7132,(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2345,(R u56 Z3269 56)⟩,⟨⟨Z674,Z4910,Z674,Z674⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7323 u21 21) u85 85),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R Z2482 u108 108),Z3472⟩,⟨⟨Z770,Z5401,Z770,Z770⟩,⟨Z1646,Z7507,Z1646,Z1646⟩,(R u86 Z2797 86),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z775,Z5417,Z775,Z775⟩,⟨Z1652,(R (R Z7546 u44 44) u108 108),Z1652,Z1652⟩,(R u56 Z2813 56)⟩,⟨⟨Z175,Z4428,Z175,Z175⟩,⟨(R u91 Z979 91),(R (R Z6939 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z7752 u44 44) u108 108),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,(R u57 Z3106 57)⟩,⟨⟨Z502,(R (R Z4787 u8 8) u72 72),Z502,Z502⟩,⟨(R u86 Z1238 86),Z7177,(R u86 Z1238 86),(R u86 Z1238 86)⟩,(R Z2354 u38 38),Z3274⟩,⟨⟨Z679,Z4947,Z679,Z679⟩,⟨Z1504,Z7333,Z1504,Z1504⟩,(R u121 Z2519 121),Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3994 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z807,(R (R Z6757 u44 44) u108 108),Z807,Z807⟩,⟨(R Z1737 u38 38),(R (R Z7597 u21 21) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4578 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1032,Z6986,Z1032,Z1032⟩,⟨Z2136,Z7810,Z2136,Z2136⟩,Z3172⟩,⟨⟨(R u91 Z554 91),(R (R Z4827 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1355 u89 89),Z7209,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2382,Z3300⟩,⟨⟨Z701,Z5083,Z701,Z701⟩,⟨(R u86 Z1540 86),Z7383,(R u86 Z1540 86),(R u86 Z1540 86)⟩,Z2586,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4026 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z866 65),(R (R Z6864 u44 44) u108 108),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1814 u103 103),(R (R Z7624 u21 21) u85 85),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4734 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u86 Z1141 86),Z7035,(R u86 Z1141 86),(R u86 Z1141 86)⟩,(R (R Z2193 u44 44) u59 59),Z3204⟩,⟨⟨Z608,(R (R Z4853 u8 8) u72 72),Z608,Z608⟩,⟨(R u27 Z1398 27),Z7242,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2429 u103 103),Z3353⟩,⟨⟨Z717,Z5177,Z717,Z717⟩,⟨(R u91 Z1585 91),Z7426,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R Z2645 u116 116) u123 123),Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z921 86),Z6912,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u101 Z1898 101),Z7675,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z472,(R (R Z4766 u8 8) u72 72),Z472,Z472⟩,⟨Z1184,Z7094,Z1184,Z1184⟩,(R u101 Z2310 101),Z3257⟩,⟨⟨Z654,(R (R Z4887 u8 8) u72 72),Z654,Z654⟩,⟨Z1446,(R (R Z7294 u21 21) u85 85),Z1446,Z1446⟩,(R Z2458 u44 44),Z3415⟩,⟨⟨Z754,Z5356,Z754,Z754⟩,⟨Z1629,(R (R Z7473 u44 44) u108 108),Z1629,Z1629⟩,(R u101 Z2732 101),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z784,Z5677,Z784,Z784⟩,⟨Z1656,(R (R Z7551 u44 44) u108 108),Z1656,Z1656⟩,Z2847⟩,⟨⟨Z183,Z4478,Z183,Z183⟩,⟨Z989,Z6949,Z989,Z989⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R Z7769 u44 44) u108 108),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R u57 Z3118 57)⟩,⟨⟨Z508,(R (R Z4791 u8 8) u72 72),Z508,Z508⟩,⟨Z1324,Z7183,Z1324,Z1324⟩,Z2359,(R u56 Z3278 56)⟩,⟨⟨Z683,Z5042,Z683,Z683⟩,⟨Z1512,Z7340,Z1512,Z1512⟩,(R u121 Z2532 121),Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z815,(R (R Z6799 u44 44) u108 108),Z815,Z815⟩,⟨(R Z1760 u102 102),(R (R Z7607 u21 21) u85 85),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4632,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1039 u116 116),(R (R Z7002 u44 44) u108 108),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2150,(R (R Z7822 u44 44) u108 108),Z2150,Z2150⟩,Z3181⟩,⟨⟨Z560,(R (R Z4835 u8 8) u72 72),Z560,Z560⟩,⟨(R u27 Z1363 27),(R (R Z7218 u21 21) u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2401,Z3309⟩,⟨⟨Z705,Z5125,Z705,Z705⟩,⟨Z1545,Z7406,Z1545,Z1545⟩,(R Z2590 u116 116),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4038 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,Z6885,Z898,Z898⟩,⟨Z1848,(R (R Z7645 u44 44) u108 108),Z1848,Z1848⟩,Z2946⟩,⟨⟨Z406,(R (R Z4742 u8 8) u72 72),Z406,Z406⟩,⟨(R u86 (R Z1145 u85 85) 86),Z7054,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,(R (R Z2217 u108 108) u123 123),Z3208⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1403 27),(R (R Z7258 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2434 u103 103),Z3375⟩,⟨⟨Z721,Z5190,Z721,Z721⟩,⟨(R u91 Z1592 91),Z7439,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2651 52),Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z926 86),Z6917,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u101 Z1903 101),(R (R Z7698 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z481,(R (R Z4771 u8 8) u72 72),Z481,Z481⟩,⟨(R Z1196 u85 85),(R (R Z7101 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨⟨Z666,(R (R Z4892 u8 8) u72 72),Z666,Z666⟩,⟨(R Z1470 u25 25),Z7301,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2469,Z3441⟩,⟨⟨Z759,Z5368,Z759,Z759⟩,⟨Z1635,(R (R Z7490 u21 21) u85 85),Z1635,Z1635⟩,(R Z2748 u85 85),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z793,Z5744,Z793,Z793⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7568 u21 21) u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z190 u72 72),Z4526,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u52 Z1005 52),(R (R Z6960 u21 21) u85 85),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2100 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4797 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1344,Z7192,Z1344,Z1344⟩,Z2368,(R u56 Z3282 56)⟩,⟨⟨Z687,Z5065,Z687,Z687⟩,⟨Z1527,Z7356,Z1527,Z1527⟩,(R u52 Z2554 52),Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u72 72),(R (R Z6812 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1787 u36 36),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 (R u52 Z2876 52) 56)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4670,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u86 Z1133 86),(R (R Z7016 u44 44) u108 108),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2162,(R (R Z7830 u44 44) u108 108),Z2162,Z2162⟩,Z3192⟩,⟨⟨(R Z588 u44 44),(R (R Z4842 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z7225 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2411,(R Z3315 u120 120)⟩,⟨⟨Z709,Z5146,Z709,Z709⟩,⟨(R u27 Z1558 27),(R (R Z7413 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2594,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4046 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z908 u22 22),Z6902,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1867 u116 116),(R (R Z7660 u44 44) u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z434 65),(R (R Z4756 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1158,Z7068,Z1158,Z1158⟩,Z2276,Z3219⟩,⟨⟨Z621,(R (R (R Z4866 u8 8) u36 36) u72 72),Z621,Z621⟩,⟨(R u91 Z1423 91),(R (R Z7275 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2439,Z3382⟩,⟨⟨Z726,Z5252,Z726,Z726⟩,⟨Z1606,(R (R Z7454 u44 44) u108 108),Z1606,Z1606⟩,(R u56 (R u52 Z2658 52) 56),Z3742⟩⟩,⟨⟨⟨Z139,Z4182,Z139,Z139⟩,⟨(R u27 Z941 27),Z6922,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1962 37),(R (R Z7715 u44 44) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z488,(R (R Z4775 u8 8) u72 72),Z488,Z488⟩,⟨Z1206,Z7122,Z1206,Z1206⟩,Z2329,(R u56 Z3266 56)⟩,⟨⟨Z671,(R (R Z4902 u8 8) u72 72),Z671,Z671⟩,⟨(R (R Z1494 u85 85) u89 89),Z7310,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2476,Z3449⟩,⟨⟨Z765,(R Z5376 u36 36),Z765,Z765⟩,⟨Z1643,Z7504,Z1643,Z1643⟩,Z2784,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3982 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z800,Z5851,Z800,Z800⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7589 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4548,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1021,(R (R Z6975 u44 44) u108 108),Z1021,Z1021⟩,⟨Z2112,(R (R Z7797 u44 44) u108 108),Z2112,Z2112⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4815 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1350,Z7201,Z1350,Z1350⟩,(R Z2377 u102 102),Z3293⟩,⟨⟨Z691,Z5077,Z691,Z691⟩,⟨(R u86 Z1535 86),(R (R Z7378 u44 44) u108 108),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2574,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4018 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z828 u72 72),(R (R Z6849 u44 44) u108 108),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1801,(R (R Z7618 u21 21) u85 85),Z1801,Z1801⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R Z323 u8 8),Z4700,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u86 Z1137 86),(R (R Z7021 u44 44) u108 108),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R Z2166 u108 108),Z7847,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3198⟩,⟨⟨Z596,(R (R Z4848 u8 8) u72 72),Z596,Z596⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7232,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2418,Z3339⟩,⟨⟨Z713,Z5171,Z713,Z713⟩,⟨(R u27 Z1566 27),(R (R Z7418 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2639,Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4104,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z914 86),Z6907,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u37 Z1879 37),(R (R Z7670 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4761 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,(R (R Z7075 u44 44) u108 108),Z1180,Z1180⟩,(R u37 Z2285 37),Z3245⟩,⟨⟨Z645,(R (R Z4875 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1427 91),Z7280,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2449,Z3388⟩,⟨⟨Z739,Z5341,Z739,Z739⟩,⟨Z1622,(R (R Z7468 u44 44) u108 108),Z1622,Z1622⟩,Z2700,Z3749⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4292,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z970 91),Z6927,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1973 37),(R (R Z7734 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z497,(R (R Z4782 u8 8) u72 72),Z497,Z497⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z7152 u44 44) u108 108),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2348,Z3270⟩,⟨⟨Z675,Z4926,Z675,Z675⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7324 u21 21) u85 85),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R Z2483 u108 108),Z3489⟩,⟨⟨Z771,Z5403,Z771,Z771⟩,⟨Z1648,Z7509,Z1648,Z1648⟩,(R (R Z2800 u102 102) u120 120),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26010 ok26010)
