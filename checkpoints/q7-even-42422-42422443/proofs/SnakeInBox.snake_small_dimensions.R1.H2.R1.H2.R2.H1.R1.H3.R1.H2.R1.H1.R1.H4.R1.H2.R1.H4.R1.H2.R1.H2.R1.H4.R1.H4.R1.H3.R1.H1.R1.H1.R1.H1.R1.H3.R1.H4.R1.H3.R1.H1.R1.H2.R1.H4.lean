import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s31640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774702708119928856) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 9150620974244193681436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1835208) (lf 1062927584633184270) (lf 1835208) (lf 1835208)) (node (lf 8389599349) (lf 8781713113267584204826) (lf 8389599349) (lf 8389599349))) (node (node (lf 900803497552822404) (lf 1144050653250650179) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745468585) (lf 6862999537914772619308) (lf 11745468585) (lf 11745468585)) (node (lf 12839366271999406669852) (lf 6051162634893771505672) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513899808129212) (lf 8781641078763290329156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2214797321) (lf 131953475846196) (lf 2214797321) (lf 2214797321)) (node (lf 4094124059) (lf 9298023806540972556346) (lf 4094124059) (lf 4094124059)) (node (lf 15369789603) (lf 5903597691702104670220) (lf 15369789603) (lf 15369789603)) (lf 3293449)) (node (node (lf 105014166282395) (lf 8265096191712208519192) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114341567) (lf 9372063007504822370404) (lf 17114341567) (lf 17114341567)) (node (lf 13429788191944845590572) (lf 7231844330904412749838) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424597))) (node (node (node (lf 1335431) (lf 109961767116830) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 8855464062964560855070) (lf 1384489) (lf 1384489)) (node (lf 14295916741) (lf 1112496870838009888) (lf 14295916741) (lf 14295916741)) (node (lf 974935) (lf 8117450185926272122912) (lf 974935) (lf 974935))) (node (node (lf 94568470126730) (lf 102265050841116) (lf 94568470126730) (lf 94568470126730)) (node (lf 434227) (lf 1080973873275338796) (lf 434227) (lf 434227)) (node (lf 1135028616763703452) (lf 8781289765007005958152) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9408965512754617893054) (lf 9445804944504986124382) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497435301) (lf 8781343810401557757964) (lf 130307497435301) (lf 130307497435301)) (lf 3277083)) (node (node (lf 8191210140627843104918) (lf 8264852999531353325596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171361) (lf 846775145363636232) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826572574823) (lf 8707709957593427836942) (lf 69826572574823) (lf 69826572574823)) (lf 3318163))) (node (node (node (lf 1155205) (lf 1135009370007896122) (lf 1155205) (lf 1155205)) (node (lf 1342130966965354530) (lf 8265006128515753967656) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8120885273) (lf 1112510066856788028) (lf 8120885273) (lf 8120885273)) (node (lf 16980599003) (lf 8191201135623248773156) (lf 16980599003) (lf 16980599003))) (node (node (lf 10403111059) (lf 138549069316126) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 9371954890327439704108) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 8707583853505326350344) (lf 140202833862815) (lf 140202833862815)) (lf 70926889394241)) (node (node (lf 51129505521677) (lf 138553498501216) (lf 51129505521677) (lf 51129505521677)) (node (lf 95507501207548606221221916) (lf 9150548947436481200212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7584145449) (lf 9445471633052583362572) (lf 7584145449) (lf 7584145449)) (lf 3244331)) (node (node (lf 123708011454623) (lf 7822194192156302082076) (lf 123708011454623) (lf 123708011454623)) (node (lf 125358554284229) (lf 806229005090111500) (lf 125358554284229) (lf 125358554284229)) (node (lf 1974385) (lf 9445795893325266255886) (lf 1974385) (lf 1974385)) (lf 3342703))) (node (node (node (lf 1171591) (lf 1008923973604081750) (lf 1171591) (lf 1171591)) (node (lf 12684992653) (lf 9298167911833444024360) (lf 12684992653) (lf 12684992653)) (node (lf 16846135515) (lf 1153057307447263300) (lf 16846135515) (lf 16846135515)) (node (lf 114852565098911132447113276) (lf 8117450201319434911804) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 810733705035399300) (lf 105564659515436) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4362543157) (lf 9298023799943902789678) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313249) (lf 8117450172732132589576) (lf 70925010313249) (lf 70925010313249)) (lf 141304224555201)) (node (node (lf 121506840682637) (lf 6862900447727854010392) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084401006900703232156) (lf 9371972933313251541088) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1007723) (lf 8707863078881247084556) (lf 1007723) (lf 1007723)) (lf 3350935)) (node (node (lf 1017911383462019235) (lf 1117002669220626460) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490495625) (lf 1071955127001006092) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 8191201130125690634266) (lf 2023669) (lf 2023669)) (lf 3211649)))) (node (node (node (node (lf 155655) (lf 1116976279800709144) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 6346436652957855711262) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 1112519959374577678) (lf 5839167571) (lf 5839167571)) (node (lf 16980582645) (lf 7231862355198526914592) (lf 16980582645) (lf 16980582645))) (node (node (lf 900812294652502148) (lf 13423018008) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16174669993) (lf 7084387488397454164012) (lf 16174669993) (lf 16174669993)) (node (lf 123709890978005) (lf 8190984947447971807240) (lf 123709890978005) (lf 123709890978005)) (node (lf 70927023726687) (lf 9445732872617296904260) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 12416458905) (lf 123157785346106) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 8486529196882861523002) (lf 105016045559963) (lf 105016045559963)) (node (lf 1053968771944571042) (lf 8117206980551277395980) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3244301)) (node (node (lf 105014166282383) (lf 8265105198911463276568) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226783) (lf 9372063014101892137072) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639781) (lf 8781370833098833657870) (lf 139104127639781) (lf 139104127639781)) (lf 3342681))) (node (node (node (lf 729663413244969092) (lf 954855489308098600) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11342766245) (lf 7822194198753371848744) (lf 11342766245) (lf 11342766245)) (node (lf 16443416773) (lf 1112519960582537248) (lf 16443416773) (lf 16443416773)) (node (lf 2023639) (lf 9445615759235775758368) (lf 2023639) (lf 2023639))) (node (node (lf 1216014783430647814) (lf 117658213859356) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466531) (lf 8265096202707324796972) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 6936669400828223897608) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841377)) (node (node (lf 8043492070650799079562) (lf 15302459492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064438813) (lf 1026943873765376096) (lf 33539064438813) (lf 33539064438813)) (node (lf 1062975421309026468) (lf 7231844329804901122060) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3440927)) (node (node (lf 1318945) (lf 900812294920142876) (lf 1318945) (lf 1318945)) (node (lf 12953526433) (lf 990890333439754248) (lf 12953526433) (lf 12953526433)) (node (lf 110620845065368920025317422) (lf 8191237152325639897102) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3309929))) (node (node (node (lf 1613957) (lf 1135012668542779456) (lf 1613957) (lf 1613957)) (node (lf 3020201997) (lf 1008916278968844328) (lf 3020201997) (lf 3020201997)) (node (lf 8120967193) (lf 1153024867290284083) (lf 8120967193) (lf 8120967193)) (node (lf 17114816699) (lf 8191237164420267802660) (lf 17114816699) (lf 17114816699))) (node (node (lf 14295441555) (lf 98967321215016) (lf 14295441555) (lf 14295441555)) (node (lf 1515671) (lf 9371972904725949218860) (lf 1515671) (lf 1515671)) (node (lf 1144037465621479582) (lf 7231862342004387381256) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 116061638510497148659695712)) (node (node (lf 10805813403) (lf 136354743648356) (lf 10805813403) (lf 10805813403)) (node (lf 106115557187741) (lf 9150593983432754987092) (lf 106115557187741) (lf 106115557187741)) (node (lf 8120999977) (lf 8707709956493916209164) (lf 8120999977) (lf 8120999977)) (lf 3440943)) (node (node (lf 123708011454617) (lf 8855211860285916020764) (lf 123708011454617) (lf 123708011454617)) (node (lf 125358554259588) (lf 806234502648332300) (lf 125358554259588) (lf 125358554259588)) (node (lf 8657969261) (lf 7231844337501482516506) (lf 8657969261) (lf 8657969261)) (lf 3449251))) (node (node (node (lf 1188963496369373188) (lf 1117015862219309152) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 8855473075661373751336) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967070875) (lf 1112518865231642718) (lf 14967070875) (lf 14967070875)) (node (lf 141304224719069) (lf 9445615774628938547260) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 954862087519223940) (lf 125355869110316) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953526453) (lf 9298276001523035996206) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212065) (lf 9445615746041636225032) (lf 123710025212065) (lf 123710025212065)) (lf 9482770506747171700928)) (node (node (lf 14832607389) (lf 6862963498122637312024) (lf 14832607389) (lf 14832607389)) (node (lf 9298010295745849426076) (lf 9150666047623862812768) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16040943843) (lf 9445795892225754628108) (lf 16040943843) (lf 16040943843)) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 8265105201110486532124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 876611) (lf 806232303759261710) (lf 876611) (lf 876611)) (node (lf 2007219) (lf 8117450182627737239578) (lf 2007219) (lf 2007219)) (lf 10201686040)))) (node (node (node (node (lf 548883) (lf 109961632899100) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 8264916051025648255006) (lf 11342766215) (lf 11342766215)) (node (lf 14430134419) (lf 1112477079225761818) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 8781388857392947822624) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 136349643374616) (lf 1155085) (lf 1155085)) (node (lf 16174817453) (lf 9371783753541599313964) (lf 16174817453) (lf 16174817453)) (node (lf 139103053766813) (lf 5682236760618164142088) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358887647) (lf 8707863122861712195676) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004373065261234) (lf 9298276008120105762874) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7852564549) (lf 9445372553860781031436) (lf 7852564549) (lf 7852564549)) (lf 3162383)) (node (node (lf 122606218076311) (lf 9150611964845915668504) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738356260897) (lf 1112466082901360648) (lf 35738356260897) (lf 35738356260897)) (node (lf 1135039063399416036) (lf 8117306060842591354894) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277149))) (node (node (node (lf 4630585349) (lf 837764098019508268) (lf 4630585349) (lf 4630585349)) (node (lf 11342749833) (lf 9150359772062875484200) (lf 11342749833) (lf 11342749833)) (node (lf 14967038163) (lf 1112496871106445348) (lf 14967038163) (lf 14967038163)) (node (lf 1153058410315284664) (lf 9445723845626832846880) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86871016292486) (lf 131951865233436) (lf 86871016292486) (lf 86871016292486)) (node (lf 11363716797751741530148) (lf 8265105209906579554348) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 105784551419033653416149022) (lf 8707556831907562078216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808577)) (node (node (lf 1286173) (lf 17047289982) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 1035953272043389028) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 8781370831999322030092) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 10625756950164884652056) (lf 8486258964412544385052) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 565315) (lf 1062947927477813256) (lf 565315) (lf 565315)) (node (lf 132507192058031) (lf 8191345238716696985614) (lf 132507192058031) (lf 132507192058031)) (lf 3260781))) (node (node (node (lf 1543577607) (lf 136352864755832) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 1117002670025932840) (lf 7315234829) (lf 7315234829)) (node (lf 1549304248956272664) (lf 990899682174271556) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2072701) (lf 8191345250811324891172) (lf 2072701) (lf 2072701))) (node (node (lf 10537345157) (lf 123156577386536) (lf 10537345157) (lf 10537345157)) (node (lf 1466519) (lf 9372026947921477763116) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 8781388844198808289288) (lf 6510338141) (lf 6510338141)) (lf 141304359002337)) (node (node (lf 12684861595) (lf 136354877866086) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 8855473099850629562452) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361843396968488) (lf 8191237151226128269324) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3408183)) (node (node (lf 1008911880453079192) (lf 7084360458003596869660) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503908999) (lf 882803942651101196) (lf 15503908999) (lf 15503908999)) (node (lf 17248952559) (lf 8781370839695903424538) (lf 17248952559) (lf 17248952559)) (lf 3391869))) (node (node (node (lf 1188972293469052932) (lf 1144037459110920259) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7449468943) (lf 9150666016837537234984) (lf 7449468943) (lf 7449468943)) (node (lf 1810525) (lf 1071986465699643500) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 9445723861019995635772) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429659287) (lf 139649520484396) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 8265006135112823734324) (lf 12953526441) (lf 12953526441)) (node (lf 17248821469) (lf 9445723832432693313544) (lf 17248821469) (lf 17248821469)) (lf 9482761497348356702400)) (node (node (lf 18144022454287) (lf 8855247886883911794712) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341807) (lf 8855473108646722584676) (lf 4228341807) (lf 4228341807)) (node (lf 62129722712165) (lf 6936669404126758780942) (lf 62129722712165) (lf 62129722712165)) (lf 3293509)) (node (node (lf 99517413499043) (lf 8855446047466539712540) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794187) (lf 882783596854009870) (lf 1794187) (lf 1794187)) (node (lf 2023603) (lf 9445615755937240875034) (lf 2023603) (lf 2023603)) (lf 12483387450)))) (node (node (node (node (lf 1204357) (lf 1134992877333479452) (lf 1204357) (lf 1204357)) (node (lf 11745419399) (lf 8264979101420431556638) (lf 11745419399) (lf 11745419399)) (node (lf 6241820741) (lf 806234503990509600) (lf 6241820741) (lf 6241820741)) (node (lf 16443547829) (lf 8191201133424225517600) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206988891270258692) (lf 92369446043676) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 131953073684648) (lf 9371810775139363586092) (lf 131953073684648) (lf 131953073684648)) (node (lf 139103053717661) (lf 7231763262812585050120) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445881521099734106334) (lf 9445795936206219739228) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10404369013426501156891) (lf 126456722931776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 130307497681061) (lf 7231817308207136849932) (lf 130307497681061) (lf 130307497681061)) (lf 3293455)) (node (node (lf 122606218043535) (lf 9372062965723380514840) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575613) (lf 1112473779482869768) (lf 12953575613) (lf 12953575613)) (node (lf 1135039063399366828) (lf 9445471634152094990350) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3211615))) (node (node (node (lf 9463472261) (lf 1135001673426501676) (lf 9463472261) (lf 9463472261)) (node (lf 3959808045) (lf 8412499016312405999656) (lf 3959808045) (lf 3959808045)) (node (lf 8120885333) (lf 1071955128611618852) (lf 8120885333) (lf 8120885333)) (node (lf 8389615675) (lf 9445795903220870905888) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 13423067166) (lf 1204243) (lf 1204243)) (node (lf 12685058213) (lf 8486511174787770613804) (lf 12685058213) (lf 12685058213)) (node (lf 140202833862875) (lf 6936696422425988169736) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590897)) (node (node (lf 33537051025421) (lf 125359358771296) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 1117024662405972080) (lf 33538661785629) (lf 33538661785629)) (node (lf 7584145509) (lf 8117306059743079727116) (lf 7584145509) (lf 7584145509)) (lf 3309861)) (node (node (lf 88521357631641) (lf 6420241642551826022428) (lf 88521357631641) (lf 88521357631641)) (node (lf 1459212463387459588) (lf 1153019920025387016) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1144046262788374758) (lf 8707863079980758712334) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3211631))) (node (node (node (lf 11208302727) (lf 1008922874092453972) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 8265096200508301541416) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869851) (lf 1112518863486812228) (lf 6241869851) (lf 6241869851)) (node (lf 68727329366109) (lf 8707863092075386617892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14295441541) (lf 136350717116456) (lf 14295441541) (lf 14295441541)) (node (lf 1368215) (lf 8486313017503677579310) (lf 1368215) (lf 1368215)) (node (lf 6510338081) (lf 8191201120230085984264) (lf 6510338081) (lf 6510338081)) (lf 141304358772929)) (node (node (lf 10805813389) (lf 139654083887216) (lf 10805813389) (lf 10805813389)) (node (lf 139101174472861) (lf 8486529217773582450784) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449976939) (lf 8191345237617185357836) (lf 7449976939) (lf 7449976939)) (lf 3440955)) (node (node (lf 811043) (lf 9150422815860589019164) (lf 811043) (lf 811043)) (node (lf 15436791942) (lf 999897532962947084) (lf 15436791942) (lf 15436791942)) (node (lf 17248952557) (lf 8707601877799440515098) (lf 17248952557) (lf 17248952557)) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 1135039055815114819) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819226767) (lf 9372080988917983051816) (lf 12819226767) (lf 12819226767)) (node (lf 53332555767837) (lf 1153052358504087662) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104127525053) (lf 9445795918614033694780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429708439) (lf 102266661453876) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 9298185932829023305780) (lf 16711622825) (lf 16711622825)) (node (lf 1859683) (lf 8781713103371979554824) (lf 1859683) (lf 1859683)) (lf 3178761)) (node (node (lf 52228882882575) (lf 8855301930079440338968) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 9150666049822886068324) (lf 8523341871) (lf 8523341871)) (node (lf 68726792429613) (lf 8707556835206096961550) (lf 68726792429613) (lf 68726792429613)) (lf 3244363)) (node (node (lf 125906229502117) (lf 8855464061865049227292) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989263) (lf 990890333842407438) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 9445723842328297963546) (lf 1859795) (lf 1859795)) (lf 15301959780))))) (node (node (node (node (node (lf 155653) (lf 837753102903230488) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 9150666010240467468316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1966280) (lf 1062947927880466446) (lf 1966280) (lf 1966280)) (node (lf 8121131061) (lf 9445795899922336022554) (lf 8121131061) (lf 8121131061))) (node (node (lf 900812293645844612) (lf 1144052853146370172) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953444525) (lf 7084360466799689891884) (lf 12953444525) (lf 12953444525)) (node (lf 12839492374438441861148) (lf 6936606350433440595976) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9335178535360133824700) (lf 9445723865418042146884) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805780631) (lf 136351522422836) (lf 10805780631) (lf 10805780631)) (node (lf 4228341787) (lf 1035937877941076026) (lf 4228341787) (lf 4228341787)) (node (lf 15772475619) (lf 6051171644292049518604) (lf 15772475619) (lf 15772475619)) (lf 3326217)) (node (node (lf 122606352326811) (lf 8855392002071987912728) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 9150666050922397696102) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314358828) (lf 8117288046444081840142) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211609))) (node (node (node (lf 1204363) (lf 963857191004717086) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 9150666011339979096094) (lf 2751782921) (lf 2751782921)) (node (lf 134705007206597) (lf 990890335050367008) (lf 134705007206597) (lf 134705007206597)) (node (lf 2040055) (lf 8191237162221244547104) (lf 2040055) (lf 2040055))) (node (node (lf 1171471) (lf 105563585773596) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 1117002670294368300) (lf 483379) (lf 483379)) (node (lf 1135030266232471708) (lf 9445372551661757775880) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105473) (lf 9445804952201567518828) (lf 2105473) (lf 2105473))) (node (node (lf 120407194820755) (lf 14228717652) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064504365) (lf 9372081002112122585152) (lf 33539064504365) (lf 33539064504365)) (node (lf 134705543946405) (lf 9445426597056309575692) (lf 134705543946405) (lf 134705543946405)) (lf 3293467)) (node (node (lf 8191210140627843104910) (lf 8412426952121298173980) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953559201) (lf 1112492471180820488) (lf 12953559201) (lf 12953559201)) (node (lf 69826572574767) (lf 8781496933888400261134) (lf 69826572574767) (lf 69826572574767)) (lf 3342687))) (node (node (node (lf 11074117765) (lf 1008911878976176192) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966965370914) (lf 9150449844055423057960) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8120967253) (lf 999902483382517820) (lf 8120967253) (lf 8120967253)) (node (lf 16980598971) (lf 8707709969688055742500) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161240211) (lf 139648580960286) (lf 14161240211) (lf 14161240211)) (node (lf 1515699) (lf 8486529189186280128556) (lf 1515699) (lf 1515699)) (node (lf 122610245099679) (lf 8781370829800298774536) (lf 122610245099679) (lf 122610245099679)) (lf 70926621089889)) (node (node (lf 51131384602653) (lf 139653010145376) (lf 51131384602653) (lf 51131384602653)) (node (lf 95509714830349899919622172) (lf 8412724220483030745172) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8121016361) (lf 7231970430594467725324) (lf 8121016361) (lf 8121016361)) (lf 3260715)) (node (node (lf 106113677893785) (lf 8264916049926136627228) (lf 106113677893785) (lf 106113677893785)) (node (lf 116561655931012) (lf 1112473779751305228) (lf 116561655931012) (lf 116561655931012)) (node (lf 7584211053) (lf 9445804900524521013262) (lf 7584211053) (lf 7584211053)) (lf 3391859))) (node (node (node (lf 1237127) (lf 1117010364661170262) (lf 1237127) (lf 1237127)) (node (lf 15906349229) (lf 8486529186987256873000) (lf 15906349229) (lf 15906349229)) (node (lf 14832853147) (lf 999920075568562268) (lf 14832853147) (lf 14832853147)) (node (lf 141304224768189) (lf 8191237177614407335996) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 954848893111255172) (lf 13423181868) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8120705081) (lf 1117002670428586030) (lf 8120705081) (lf 8120705081)) (node (lf 8657838113) (lf 8191237149027105013768) (lf 8657838113) (lf 8657838113)) (lf 141303956250817)) (node (node (lf 121508719763613) (lf 8264898033328603856920) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401697964) (lf 8855473106447699329120) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040960235) (lf 8781650055176219508748) (lf 16040960235) (lf 16040960235)) (lf 3375425)) (node (node (lf 1351717) (lf 8412670146501176623132) (lf 1351717) (lf 1351717)) (node (lf 745551) (lf 1112519959240359948) (lf 745551) (lf 745551)) (node (lf 2056437) (lf 8707709964190497603610) (lf 2056437) (lf 2056437)) (lf 3277185)))) (node (node (node (node (lf 286727) (lf 756690508633669660) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 900814494077648926) (lf 3154452519) (lf 3154452519)) (node (lf 14430150867) (lf 1153019920428040206) (lf 14430150867) (lf 14430150867)) (node (lf 16712114405) (lf 8117306070738196004896) (lf 16712114405) (lf 16712114405))) (node (node (lf 1155211) (lf 123155503644696) (lf 1155211) (lf 1155211)) (node (lf 16174817455) (lf 7822257251347178405932) (lf 16174817455) (lf 16174817455)) (node (lf 139103322218715) (lf 8707493781512778776584) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138711704186634747966) (lf 8781713136357328388164) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12416393353) (lf 125356808634426) (lf 12416393353) (lf 12416393353)) (node (lf 138001528627387) (lf 9298185936127558189114) (lf 138001528627387) (lf 138001528627387)) (node (lf 1876069) (lf 8190993956846249820172) (lf 1876069) (lf 1876069)) (lf 3260685)) (node (node (lf 122606352326799) (lf 9150548914451132366872) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 9372081028500401651824) (lf 17114325167) (lf 17114325167)) (node (lf 139104127639725) (lf 9445453619753585475598) (lf 139104127639725) (lf 139104127639725)) (lf 3178845))) (node (node (node (lf 1089541) (lf 1008898684836642856) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 8264916056523206393896) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269653364932) (lf 1153057305031344160) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 8191345248612301635616) (lf 2039929) (lf 2039929))) (node (node (lf 1216014783430770703) (lf 123155772080156) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466515) (lf 8486457131592242069548) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 7231817306008113594376) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 8043618172539944263818) (lf 15436677222) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860077) (lf 1080987069293920352) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099004218327990436) (lf 8117288045344570212364) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178785)) (node (node (lf 35736342749213) (lf 7822176177757792567324) (lf 35736342749213) (lf 35736342749213)) (node (lf 17248559289) (lf 1112510063367127048) (lf 17248559289) (lf 17248559289)) (node (lf 110621361578709332567638062) (lf 8707745986390446866446) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3178861))) (node (node (node (lf 13221798021) (lf 1144019867797536832) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 1026930677478359080) (lf 7315234853) (lf 7315234853)) (node (lf 1549304248956272724) (lf 1153024870713393212) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846250171) (lf 8707745998485074772004) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990675) (lf 102265856147496) (lf 12147990675) (lf 12147990675)) (node (lf 2023609) (lf 9150620983040286703660) (lf 2023609) (lf 2023609)) (node (lf 1144037465621446814) (lf 8117306057544056471560) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 116061638510494949099438144)) (node (node (lf 103914654638235) (lf 138553766936676) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399665325) (lf 9298167936022699835476) (lf 103916399665325) (lf 103916399665325)) (node (lf 8121098281) (lf 8781496932788888633356) (lf 8121098281) (lf 8121098281)) (lf 3375413)) (node (node (lf 864779649745649816) (lf 9150359765465805717532) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15503909065) (lf 1112479277309526028) (lf 15503909065) (lf 15503909065)) (node (lf 141303419363565) (lf 8117288053041151606810) (lf 141303419363565) (lf 141303419363565)) (lf 3187075))) (node (node (node (lf 1188972292462395396) (lf 1135030260728823904) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884109) (lf 9150620980841263448104) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569883) (lf 1153043562411065438) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719037) (lf 8191345264005464424508) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 954862087519273092) (lf 131952938975276) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12416622761) (lf 7084387492795500675124) (lf 12416622761) (lf 12416622761)) (node (lf 17248821471) (lf 8191345235418162102280) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171569856)) (node (node (lf 121508719730829) (lf 7822194189957278826520) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 9298276029010826690656) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16846282987) (lf 9445804899425009385484) (lf 16846282987) (lf 16846282987)) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 9371909845535072895004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876635) (lf 720654013691068430) (lf 876635) (lf 876635)) (node (lf 2056439) (lf 8191237158922709663770) (lf 2056439) (lf 2056439)) (lf 10470121500)))) (node (node (node (node (lf 548899) (lf 954848892238331932) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 8855211861385427648542) (lf 15503532199) (lf 15503532199)) (node (lf 981902380739747986) (lf 882803943590625306) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980549845) (lf 9445471644047699640352) (lf 16980549845) (lf 16980549845))) (node (node (lf 147336437276676) (lf 138548666662936) (lf 147336437276676) (lf 147336437276676)) (node (lf 16174817449) (lf 8265006130714777223212) (lf 16174817449) (lf 16174817449)) (node (lf 139103322218709) (lf 5903597689503081414664) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358887615) (lf 8781650099156684619868) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50031738724379) (lf 13423345728) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 8855446067257749012544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6778560549) (lf 5903651734897633214476) (lf 6778560549) (lf 6778560549)) (lf 3211535)) (node (node (lf 105014032031887) (lf 9371972893730832941080) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222010401) (lf 806222407751811080) (lf 35738222010401) (lf 35738222010401)) (node (lf 1080994218402152620) (lf 8191093037137563779086) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3293533))) (node (node (node (lf 2483134469) (lf 864785695783780396) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 9297933724652820332584) (lf 101716168319113) (lf 101716168319113)) (node (lf 14967038103) (lf 990890335318802468) (lf 14967038103) (lf 14967038103)) (node (lf 136905708437688) (lf 8707863089876363362336) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 95667109314694) (lf 136349911810076) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447589) (lf 8855401020266358947884) (lf 103916265447589) (lf 103916265447589)) (node (lf 105785658228184424664121374) (lf 8781343808202534502408) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023743073)) (node (node (lf 18143888236557) (lf 123159530176596) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311925) (lf 1080989268317175908) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911075) (lf 9445453618654073847820) (lf 16040911075) (lf 16040911075)) (lf 3178789)) (node (node (lf 10625756967207516225564) (lf 8855193845887406506012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 811075) (lf 1112518859460280328) (lf 811075) (lf 811075)) (node (lf 140203907735727) (lf 8707854072781503954958) (lf 140203907735727) (lf 140203907735727)) (lf 3309933))) (node (node (node (lf 2617319431) (lf 138551888011388) (lf 2617319431) (lf 2617319431)) (node (lf 33538124849165) (lf 1135017068535447592) (lf 33538124849165) (lf 33538124849165)) (node (lf 1549304248956256280) (lf 999906881429028932) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 70926889492573) (lf 8707854084876131860516) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12147990681) (lf 125355600674856) (lf 12147990681) (lf 12147990681)) (node (lf 1564839) (lf 9298276000423524368428) (lf 1564839) (lf 1564839)) (node (lf 70925010329693) (lf 9445471630853560107016) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002305)) (node (node (lf 14832345243) (lf 138553901154406) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 9298194957620464107604) (lf 106115557138605) (lf 106115557138605)) (node (lf 1621361844068073512) (lf 8707745985290935238668) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3424567)) (node (node (lf 1008911880453062808) (lf 7084387479601361141788) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15436792008) (lf 1112496869495832588) (lf 15436792008) (lf 15436792008)) (node (lf 17248952559) (lf 9445453626350655242266) (lf 17248952559) (lf 17248952559)) (lf 3416479))) (node (node (node (lf 92919001325703) (lf 1080989262411497539) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567594819598) (lf 9372026945722454507560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057755) (lf 1112519965682810988) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 8707863105269526151228) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671546515) (lf 13423198254) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 8855301945472603127860) (lf 12953526425) (lf 12953526425)) (node (lf 15101304993) (lf 8707863076682223829000) (lf 15101304993) (lf 15101304993)) (lf 3252619)) (node (node (lf 52229017165851) (lf 8264979098121896673304) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341791) (lf 9150621013826612281444) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930667) (lf 7231817309306648477710) (lf 68727060930667) (lf 68727060930667)) (lf 3342661)) (node (node (lf 125906229436579) (lf 9150593952646429409308) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925259) (lf 882803942785318926) (lf 1925259) (lf 1925259)) (node (lf 2056419) (lf 8191345245313766752282) (lf 2056419) (lf 2056419)) (lf 12886040640)))) (node (node (node (node (lf 1335429) (lf 1144000075715338268) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 8412670147600688250910) (lf 15503581351) (lf 15503581351)) (node (lf 12544308438262509879364) (lf 1112479278651703328) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 8707709967489032486944) (lf 16443416757) (lf 16443416757))) (node (node (lf 774704907278172292) (lf 94568469331996) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131954281660588) (lf 963880282963492908) (lf 131954281660588) (lf 131954281660588)) (node (lf 1135030266232520916) (lf 8117206978352254140424) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445881521099734106302) (lf 9445804943405474496604) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10404369013426366930962) (lf 131954281152576) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 9150611986836148224064) (lf 35738222026805) (lf 35738222026805)) (node (lf 125909316706469) (lf 8117261023746805940236) (lf 125909316706469) (lf 125909316706469)) (lf 3326223)) (node (node (lf 122608365592719) (lf 6862900449926877265948) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575585) (lf 1112477078017802248) (lf 12953575585) (lf 12953575585)) (node (lf 1957999) (lf 7231970431693979353102) (lf 1957999) (lf 1957999)) (lf 3244383))) (node (node (node (lf 1122437) (lf 1144008872681259052) (lf 1122437) (lf 1122437)) (node (lf 1342104577880981538) (lf 9297942731852075089960) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5839167513) (lf 1153019921904435236) (lf 5839167513) (lf 5839167513)) (node (lf 8523833403) (lf 9445804910420125663264) (lf 8523833403) (lf 8523833403))) (node (node (lf 1237139) (lf 123155906297886) (lf 1237139) (lf 1237139)) (node (lf 16443220149) (lf 8855446056262632734764) (lf 16443220149) (lf 16443220149)) (node (lf 123710025195679) (lf 7231844327605877866504) (lf 123710025195679) (lf 123710025195679)) (lf 70926889590881)) (node (node (lf 51129237069837) (lf 126458870415456) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 1135043458961997944) (lf 68723570810925) (lf 68723570810925)) (node (lf 8121016421) (lf 8191093036038052151308) (lf 8121016421) (lf 8121016421)) (lf 3326245)) (node (node (lf 123705863954589) (lf 6641602571436743295004) (lf 123705863954589) (lf 123705863954589)) (node (lf 1459221259480481796) (lf 1153057303420731400) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1080995317913796782) (lf 8781650056275731136526) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3260783))) (node (node (node (lf 1122439) (lf 1080980468130512980) (lf 1122439) (lf 1122439)) (node (lf 12684992677) (lf 8265105207707556298792) (lf 12684992677) (lf 12684992677)) (node (lf 6376087579) (lf 1071964475467087940) (lf 6376087579) (lf 6376087579)) (node (lf 68727329235005) (lf 9445732855025110859812) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14295670937) (lf 138549740404776) (lf 14295670937) (lf 14295670937)) (node (lf 2023591) (lf 9297969756748374245422) (lf 2023591) (lf 2023591)) (node (lf 70925010329633) (lf 8707709954294892953608) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751841)) (node (node (lf 12684894365) (lf 138555109113976) (lf 12684894365) (lf 12684894365)) (node (lf 139100905971885) (lf 8855464099248444571744) (lf 139100905971885) (lf 139100905971885)) (node (lf 893035) (lf 8707854071681992327180) (lf 893035) (lf 893035)) (lf 3522875)) (node (node (lf 11208532131) (lf 9371783744745506291740) (lf 11208532131) (lf 11208532131)) (node (lf 1646789) (lf 1112511163147206668) (lf 1646789) (lf 1646789)) (node (lf 1974509) (lf 8781388854094412939290) (lf 1974509) (lf 1974509)) (lf 3408255))) (node (node (node (lf 110512261111941) (lf 1135043454868357240) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040583343) (lf 7084333445201925619756) (lf 16040583343) (lf 16040583343)) (node (lf 68725987057693) (lf 5239505895649074839560) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 9445804925813288452156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 105565196386356) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 9298239976024551850036) (lf 16711622809) (lf 16711622809)) (node (lf 106993846205060452603936802) (lf 9445795890026731372552) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3211529)) (node (node (lf 86441664369572064459407374) (lf 1117002668952191000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575611) (lf 9298240002412830916708) (lf 12953575611) (lf 12953575611)) (node (lf 13429788193594314408036) (lf 9445426598155821203470) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260747)) (node (node (lf 125906229436549) (lf 9150611967044938924060) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731087) (lf 1112510063769780238) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 8707863086577828479002) (lf 1859763) (lf 1859763)) (lf 16107044931))))) (node (node (node (node (node (lf 286725) (lf 1008889888743620632) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 9298275991627431346204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1966304) (lf 1062927585371848718) (lf 1966304) (lf 1966304)) (node (lf 8389566549) (lf 9445804907121590779930) (lf 8389566549) (lf 8389566549))) (node (node (lf 7379454317793297612932) (lf 92369177608216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174669997) (lf 8264952087519248678956) (lf 16174669997) (lf 16174669997)) (node (lf 12839492372788973043740) (lf 7231754255613330292744) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872510601273245884) (lf 8707863109667572662340) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10268893321) (lf 138550545711156) (lf 10268893321) (lf 10268893321)) (node (lf 8254873627) (lf 8412670162993851039802) (lf 8254873627) (lf 8254873627)) (node (lf 15504007331) (lf 6936615359831718608908) (lf 15504007331) (lf 15504007331)) (lf 3178765)) (node (node (lf 88521357582479) (lf 9150539907251877609496) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 9298276032309361573990) (lf 12819325087) (lf 12819325087)) (node (lf 132507057873125) (lf 8191075022739054264334) (lf 132507057873125) (lf 132507057873125)) (lf 3227993))) (node (node (node (lf 1335435) (lf 1008893187278503966) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 6862963506918730334248) (lf 2751766537) (lf 2751766537)) (node (lf 14832804037) (lf 1112510064977739808) (lf 14832804037) (lf 14832804037)) (node (lf 2089207) (lf 8707745996286051516448) (lf 2089207) (lf 2089207))) (node (node (lf 1215997190170861574) (lf 13423050780) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1482931) (lf 1144024268058640428) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 5903651732698609958920) (lf 1826911) (lf 1826911)) (lf 70927023841401)) (node (node (lf 120409073901723) (lf 14362935382) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504349) (lf 1026937276695609428) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008066820260036) (lf 6051252709085342334988) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3326235)) (node (node (lf 8191210140627843072142) (lf 9371657643955939688476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17248559293) (lf 882803942382665736) (lf 17248559293) (lf 17248559293)) (node (lf 69826438291503) (lf 9445579720543152078862) (lf 69826438291503) (lf 69826438291503)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 1080969473014235200) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9371810772940340330536) (lf 1417261) (lf 1417261)) (node (lf 6510256153) (lf 1112511166368432188) (lf 6510256153) (lf 6510256153)) (node (lf 17114816747) (lf 9445579732637779984420) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537345171) (lf 94569274638376) (lf 10537345171) (lf 10537345171)) (node (lf 1564857) (lf 9150611975841031946284) (lf 1564857) (lf 1564857)) (node (lf 1144037465621479638) (lf 9445453616455050592264) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926621089857)) (node (node (lf 51131384569869) (lf 126459138850916) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714816837451367415836) (lf 8486511196778003169364) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121098341) (lf 8117414146134136815628) (lf 8121098341) (lf 8121098341)) (lf 3309867)) (node (node (lf 123705863938201) (lf 8412490002516081475612) (lf 123705863938201) (lf 123705863938201)) (node (lf 125357748953220) (lf 806232303625043980) (lf 125357748953220) (lf 125357748953220)) (node (lf 70926084202605) (lf 6051252716781923729434) (lf 70926084202605) (lf 70926084202605)) (lf 3424627))) (node (node (node (lf 1368199) (lf 1144031962425442390) (lf 1368199) (lf 1368199)) (node (lf 15906218125) (lf 8855464068462118993960) (lf 15906218125) (lf 15906218125)) (node (lf 14967070931) (lf 1112511168515915868) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180221) (lf 8707746011679214305340) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 954862087519273106) (lf 116559775957036) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825541145) (lf 9150620984139798331438) (lf 3825541145) (lf 3825541145)) (node (lf 15101321437) (lf 8707745983091911983112) (lf 15101321437) (lf 15101321437)) (lf 141303419248833)) (node (node (lf 12684861581) (lf 8412471985918548705304) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401697948) (lf 9150621011627589025888) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906726115) (lf 9445732841830971326476) (lf 15906726115) (lf 15906726115)) (lf 3408193)) (node (node (lf 55528357437477) (lf 8486457122796149047324) (lf 55528357437477) (lf 55528357437477)) (node (lf 876623) (lf 1153019920293822476) (lf 876623) (lf 876623)) (node (lf 2007267) (lf 8781496940485470027802) (lf 2007267) (lf 2007267)) (lf 3309953)))) (node (node (node (node (lf 548871) (lf 774704907143184412) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 7822194193255813709854) (lf 11342766243) (lf 11342766243)) (node (lf 14698586323) (lf 1153057303823384590) (lf 14698586323) (lf 14698586323)) (node (lf 16712114389) (lf 8191093047033168429088) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171595) (lf 125354526933016) (lf 1171595) (lf 1171595)) (node (lf 12953428137) (lf 9150422824656682041388) (lf 12953428137) (lf 12953428137)) (node (lf 123709890977949) (lf 8781280757807751200776) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138711704186634616894) (lf 9445795923012080205892) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 828750302635278472) (lf 131953878499386) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001394393243) (lf 9298194943326812946490) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693637) (lf 8707502790911056789516) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 122608365609119) (lf 9150593950447406153752) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 9372081032898448162936) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091621) (lf 6936714440123032567822) (lf 139104396091621) (lf 139104396091621)) (lf 3195229))) (node (node (node (lf 872488965) (lf 1116985075893731368) (lf 872488965) (lf 872488965)) (node (lf 11342766217) (lf 8412490009113151242280) (lf 11342766217) (lf 11342766217)) (node (lf 1761367) (lf 846775147242684452) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 8707854082677108604960) (lf 1056889) (lf 1056889))) (node (node (lf 9961593105864873598982) (lf 125354795368476) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482805) (lf 9150539918246993887276) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 8117261021547782684680) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808625)) (node (node (lf 8043618171440365453450) (lf 16644636792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1117015866312949856) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074083391570215076) (lf 8191075021639542636556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211553)) (node (node (lf 35736342732825) (lf 8264898035527627112476) (lf 35736342732825) (lf 35736342732825)) (node (lf 17248559265) (lf 999897532694511624) (lf 17248559265) (lf 17248559265)) (node (lf 110621361574202983892762670) (lf 8781532962685419290638) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3195245))) (node (node (node (lf 1105927) (lf 123158725222496) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 1035937876733116456) (lf 4094009357) (lf 4094009357)) (node (lf 1549291054145634328) (lf 1153024867290767420) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846119099) (lf 8781532974780047196196) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295474323) (lf 105564391079976) (lf 14295474323) (lf 14295474323)) (node (lf 1564851) (lf 9371981911925203976236) (lf 1564851) (lf 1564851)) (node (lf 1144036915530088606) (lf 8191093033839028895752) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 116061638501487749844697152)) (node (node (lf 121506840682651) (lf 139653278580836) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021045) (lf 8855464092651374805076) (lf 139100906021045) (lf 139100906021045)) (node (lf 1621361844068073572) (lf 9445579719443640451084) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3391797)) (node (node (lf 1008894837821505688) (lf 9297933718055750565916) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14430052487) (lf 846775145632071692) (lf 14430052487) (lf 14430052487)) (node (lf 16175194349) (lf 8191075029336124031002) (lf 16175194349) (lf 16175194349)) (lf 3219847))) (node (node (node (lf 9740061028098481635332) (lf 1135030259721961539) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877763625100) (lf 9298194933431208296488) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16846119067) (lf 1153057309192093790) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653533) (lf 8707854098070271393852) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5838725143) (lf 136350985551916) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 8855274923874838855732) (lf 12416622745) (lf 12416622745)) (node (lf 15101321377) (lf 8707854069482969071624) (lf 15101321377) (lf 15101321377)) (lf 9482770506746634698944)) (node (node (lf 8117414157133615939724) (lf 8264916047727113371672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362592315) (lf 9372063005305799114848) (lf 4362592315) (lf 4362592315)) (node (lf 1126030764565946594) (lf 5903651735997144842254) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3227973)) (node (node (lf 99517145063587) (lf 8412724189696705167388) (lf 99517145063587) (lf 99517145063587)) (node (lf 1486246157188972610) (lf 1112477078420455438) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2023651) (lf 8707745992987516633114) (lf 2023651) (lf 2023651)) (lf 10604339230)))) (node (node (node (node (lf 1106053) (lf 1008892087766876188) (lf 1106053) (lf 1106053)) (node (lf 11745419427) (lf 9150359766565317345310) (lf 11745419427) (lf 11745419427)) (node (lf 1744981) (lf 1112496870435356698) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 7231970441589584003104) (lf 16980549813) (lf 16980549813))) (node (node (lf 147337511018500) (lf 139648178307096) (lf 147337511018500) (lf 147337511018500)) (node (lf 105564794618024) (lf 9150449846254446313516) (lf 105564794618024) (lf 105564794618024)) (node (lf 123709890928797) (lf 6051171642093026263048) (lf 123709890928797) (lf 123709890928797)) (node (lf 140204578824415) (lf 9445732885811436437596) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10404224882845128286226) (lf 123158187999296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 9150593972437638709312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 59930162274341) (lf 6051225687487578062860) (lf 59930162274341) (lf 59930162274341)) (lf 3244303)) (node (node (lf 122606218076303) (lf 9150666008041444212760) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567457) (lf 1112467182413004808) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135039063399415980) (lf 8707601871202370748430) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342685))) (node (node (node (lf 4630618117) (lf 1008900883859898412) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 9371720700947792756776) (lf 12416524425) (lf 12416524425)) (node (lf 1108007568553951382) (lf 1062947929356861476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477880) (lf 8781650066171335786528) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 95668115988618) (lf 138548935098396) (lf 95668115988618) (lf 95668115988618)) (node (lf 12685090997) (lf 9150548925446248644652) (lf 12685090997) (lf 12685090997)) (node (lf 105785658228184424395685918) (lf 9445426594857286320136) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023743041)) (node (node (lf 33537319477275) (lf 125358553464916) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221912093) (lf 1117018065336205412) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 6936714439023520940044) (lf 16040911015) (lf 16040911015)) (lf 3195173)) (node (node (lf 10625756967207516225560) (lf 9150341751067296202780) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1613893) (lf 1071955126732570632) (lf 1613893) (lf 1613893)) (node (lf 131407411994799) (lf 8781641049076476379150) (lf 131407411994799) (lf 131407411994799)) (lf 3342701))) (node (node (node (lf 9597689991) (lf 138551887888451) (lf 9597689991) (lf 9597689991)) (node (lf 59927477723173) (lf 1144024267790204968) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794139) (lf 1062957271447273523) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 8781641061171104284708) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14295474329) (lf 126455112319016) (lf 14295474329) (lf 14295474329)) (node (lf 1564823) (lf 9372062976718496792620) (lf 1564823) (lf 1564823)) (node (lf 53332690051105) (lf 7231970428395444469768) (lf 53332690051105) (lf 53332690051105)) (lf 141304358904033)) (node (node (lf 103914386186381) (lf 136355548954736) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138589) (lf 9298239993616737894484) (lf 106115557138589) (lf 106115557138589)) (node (lf 1621361844068057128) (lf 8781532961585907662860) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3359035)) (node (node (lf 1335331) (lf 8264979100320919928860) (lf 1335331) (lf 1335331)) (node (lf 14362935430) (lf 990890333708189708) (lf 14362935430) (lf 14362935430)) (node (lf 1974511) (lf 6936714446720102334490) (lf 1974511) (lf 1974511)) (lf 3539325))) (node (node (node (lf 110511187370119) (lf 1117024658312331376) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419407) (lf 9298275998224501112872) (lf 11745419407) (lf 11745419407)) (node (lf 68725718605853) (lf 1153051258992459884) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527037) (lf 9445732868219250393148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429642899) (lf 125356003328046) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 9298023803242437673012) (lf 16711688377) (lf 16711688377)) (node (lf 17248821409) (lf 8781650052977196253192) (lf 17248821409) (lf 17248821409)) (lf 3318163)) (node (node (lf 52229017165839) (lf 8855274908481676066840) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341883) (lf 9298194966416557129828) (lf 8523341883) (lf 8523341883)) (node (lf 68727060930661) (lf 8117261024846317568014) (lf 68727060930661) (lf 68727060930661)) (lf 3162443)) (node (node (lf 99517413531813) (lf 9371954881531346681884) (lf 99517413531813) (lf 99517413531813)) (node (lf 15705260170) (lf 882783600276701198) (lf 15705260170) (lf 15705260170)) (node (lf 2056403) (lf 8707854079378573721626) (lf 2056403) (lf 2056403)) (lf 1638539)))) (node (node (node (node (lf 1138823) (lf 774706006654812190) (lf 1138823) (lf 1138823)) (node (lf 15503515783) (lf 8855446048566051340318) (lf 15503515783) (lf 15503515783)) (node (lf 121510330785989) (lf 1112492472791433248) (lf 121510330785989) (lf 121510330785989)) (node (lf 991351) (lf 8781496943784004911136) (lf 991351) (lf 991351))) (node (node (lf 85771370446980) (lf 95667980976156) (lf 85771370446980) (lf 85771370446980)) (node (lf 131954281660584) (lf 1026930677746794540) (lf 131954281660584) (lf 131954281660584)) (node (lf 1008927827197329564) (lf 8190993954647226564616) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445881521099733975230) (lf 8781713150650979549278) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10404369013426501148690) (lf 136352327729216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 9150666030031676768320) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081079493) (lf 8191048000041778364428) (lf 134706081079493) (lf 134706081079493)) (lf 3162395)) (node (node (lf 7010483411371519295630) (lf 900806797361922076) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17248559295) (lf 806234502379896840) (lf 17248559295) (lf 17248559295)) (node (lf 62129856929895) (lf 8117414147233648443406) (lf 62129856929895) (lf 62129856929895)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 1116988374428614702) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966160048162) (lf 900822191330246696) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8120967255) (lf 882808893070671932) (lf 8120967255) (lf 8120967255)) (node (lf 17114833147) (lf 7231970443788607258660) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269907) (lf 131951999451166) (lf 1269907) (lf 1269907)) (node (lf 16443154597) (lf 9150593961442522431532) (lf 16443154597) (lf 16443154597)) (node (lf 140202833862871) (lf 8117288043145546956808) (lf 140202833862871) (lf 140202833862871)) (lf 70926889590849)) (node (node (lf 51131384569883) (lf 131956428636256) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570810909) (lf 1144050658216755320) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040425) (lf 8707601870102859120652) (lf 6913040425) (lf 6913040425)) (lf 3162411)) (node (node (lf 106113677910169) (lf 6862963500321660567580) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953940565910645915652) (lf 806222408020246540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1144046262788374702) (lf 9445732842930482954254) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 1117009265149542484) (lf 10134610055) (lf 10134610055)) (node (lf 11611185293) (lf 8412724196293774934056) (lf 11611185293) (lf 11611185293)) (node (lf 14967087323) (lf 1112519962998456388) (lf 14967087323) (lf 14967087323)) (node (lf 68726792364093) (lf 8781713118765142343716) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147990661) (lf 98967589650476) (lf 12147990661) (lf 12147990661)) (node (lf 2023575) (lf 7084387489496965791790) (lf 2023575) (lf 2023575)) (node (lf 8657838173) (lf 8781496930589865377800) (lf 8657838173) (lf 8657838173)) (lf 141304224751809)) (node (node (lf 14832378013) (lf 139654620758136) (lf 14832378013) (lf 14832378013)) (node (lf 139100905971869) (lf 9150612004428334268512) (lf 139100905971869) (lf 139100905971869)) (node (lf 909419) (lf 8781641047976964751372) (lf 909419) (lf 909419)) (lf 3277117)) (node (node (lf 15235063971) (lf 8265006121918684200988) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 1062947927746248716) (lf 13490495625) (lf 13490495625)) (node (lf 2105585) (lf 7231970438291049119770) (lf 2105585) (lf 2105585)) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 1135043453861691459) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452239) (lf 9150368781461153497132) (lf 16040452239) (lf 16040452239)) (node (lf 68725718556701) (lf 5682227753418909384712) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 8191345268403510935620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7895918115861830975622) (lf 123157382692916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 9372026952319524274228) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15504023779) (lf 9445804897225986129928) (lf 15504023779) (lf 15504023779)) (lf 3227913)) (node (node (lf 88521357615255) (lf 1135017067461705752) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575599) (lf 9372026978707803340900) (lf 12953575599) (lf 12953575599)) (node (lf 13429734148749317144620) (lf 6051252710184853962766) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293515)) (node (node (lf 6641602578041397330052) (lf 9298185919634883772444) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16175079625) (lf 999877190588547086) (lf 16175079625) (lf 16175079625)) (node (lf 1728691) (lf 8781650062872800903194) (lf 1728691) (lf 1728691)) (lf 16644137080))))) (node (node (node (node (node (lf 548869) (lf 1080947482781679640) (lf 548869) (lf 548869)) (node (lf 8412526040113757855876) (lf 9372062967922403770396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16107962568) (lf 1112518859862933518) (lf 16107962568) (lf 16107962568)) (node (lf 7852564533) (lf 6936714450018637217824) (lf 7852564533) (lf 7852564533))) (node (node (lf 900812294652502150) (lf 98966247473176) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953444521) (lf 9297969755648862617644) (lf 12953444521) (lf 12953444521)) (node (lf 12839492374438441811996) (lf 8117197971152999383048) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2089087) (lf 8781650085962545086532) (lf 2089087) (lf 2089087))) (node (node (lf 10805780617) (lf 105565599039546) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 8486511182484352008250) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442787) (lf 7231763265011608305676) (lf 15772442787) (lf 15772442787)) (lf 3195149)) (node (node (lf 122606352326807) (lf 9298113859841822457880) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325179) (lf 9298276037806919712880) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091627) (lf 8707583856803861233678) (lf 139104396091627) (lf 139104396091627)) (lf 3277145))) (node (node (node (lf 1335443) (lf 1144001176099864606) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 900814494748737576) (lf 3825541129) (lf 3825541129)) (node (lf 16443482325) (lf 1071955128343183392) (lf 16443482325) (lf 16443482325)) (node (lf 2023655) (lf 8781532972581023940640) (lf 2023655) (lf 2023655))) (node (node (lf 1216014782356905990) (lf 116558702215196) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1532083) (lf 7896161321232462676012) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 6051225685288554807304) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841393)) (node (node (lf 6862900449933387776138) (lf 15034024032) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860085) (lf 1117009269243183188) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008066820260004) (lf 6936696424625011425292) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440925)) (node (node (lf 8191210140077751713934) (lf 6862945485923151052828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728417) (lf 1112496869227397128) (lf 141300197728417) (lf 141300197728417)) (node (lf 110621361578709332567834702) (lf 8117450176030667472910) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3211625))) (node (node (node (lf 1351813) (lf 1116998270033264704) (lf 1351813) (lf 1351813)) (node (lf 4094009381) (lf 954873083440300072) (lf 4094009381) (lf 4094009381)) (node (lf 8120868889) (lf 1071960077420576828) (lf 8120868889) (lf 8120868889)) (node (lf 17114816731) (lf 8117450188125295378468) (lf 17114816731) (lf 17114816731))) (node (node (lf 12147957907) (lf 95668786282536) (lf 12147957907) (lf 12147957907)) (node (lf 1515687) (lf 9298185928430976794668) (lf 1515687) (lf 1515687)) (node (lf 1008928926708973726) (lf 6936714436824497684488) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926620958785)) (node (node (lf 10478020867438799962124) (lf 131956697071716) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 106115557187765) (lf 8855446078252865290324) (lf 106115557187765) (lf 106115557187765)) (node (lf 7584129065) (lf 8191201122429109239820) (lf 7584129065) (lf 7584129065)) (lf 3326251)) (node (node (lf 123708011454621) (lf 8486276978811053899804) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276696404100) (lf 1112477078286237708) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8657969263) (lf 6936696432321592819738) (lf 8657969263) (lf 8657969263)) (lf 3252619))) (node (node (node (lf 1122313) (lf 1080987063388209219) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 9150611973642008690728) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846151899) (lf 1071977669606621276) (lf 16846151899) (lf 16846151899)) (node (lf 139105067049149) (lf 8781532987974186729532) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 954862087250788484) (lf 123156845821996) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639529) (lf 9371981913024715604014) (lf 8120639529) (lf 8120639529)) (node (lf 141302345490653) (lf 8781532959386884407304) (lf 141302345490653) (lf 141302345490653)) (lf 9482770506747171700960)) (node (node (lf 14832345229) (lf 9150341748868272947224) (lf 14832345229) (lf 14832345229)) (node (lf 9298023808194401632412) (lf 9298194964217533874272) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16846266603) (lf 8781713105571002810380) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 55528894308389) (lf 9150539909450900865052) (lf 55528894308389) (lf 55528894308389)) (node (lf 745539) (lf 1153057303689166860) (lf 745539) (lf 745539)) (node (lf 2007251) (lf 9445579727140221845530) (lf 2007251) (lf 2007251)) (lf 13422911555)))) (node (node (node (node (lf 286739) (lf 837755301926486044) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 7895981169550786134046) (lf 11745435815) (lf 11745435815)) (node (lf 14698602707) (lf 806232304564568090) (lf 14698602707) (lf 14698602707)) (node (lf 16712114357) (lf 8707601881097975398432) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269899) (lf 131951596797976) (lf 1269899) (lf 1269899)) (node (lf 16174653609) (lf 9297996777246626889772) (lf 16174653609) (lf 16174653609)) (node (lf 139103053766869) (lf 9445363544462503018504) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304358985967) (lf 9445804930211334963268) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1269787) (lf 136351925076026) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 9298239979323086733370) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7315693605) (lf 8781289767206029213708) (lf 7315693605) (lf 7315693605)) (lf 3326221)) (node (node (lf 87421577519247) (lf 8486529178191163850776) (lf 87421577519247) (lf 87421577519247)) (node (lf 1581121) (lf 806221308240166920) (lf 1581121) (lf 1581121)) (node (lf 139104127590573) (lf 7231862345302922264590) (lf 139104127590573) (lf 139104127590573)) (lf 3244381))) (node (node (node (lf 2483101701) (lf 810742500255236140) (lf 2483101701) (lf 2483101701)) (node (lf 12416524453) (lf 8486276985408123666472) (lf 12416524453) (lf 12416524453)) (node (lf 6376054867) (lf 882803944261713956) (lf 6376054867) (lf 6376054867)) (node (lf 140754200477940) (lf 8781641058972081029152) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 96217938911367) (lf 126454307012636) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950966136882) (lf 9371900847131911159852) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 105785658228184424664186958) (lf 8191047997842755108872) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808609)) (node (node (lf 8043618172539877081226) (lf 16913072252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977645) (lf 1135030264822464608) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008066820014244) (lf 8707583855704349605900) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277089)) (node (node (lf 53330676293657) (lf 8412471988117571960860) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 1112511162878771208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203907735787) (lf 9445615749340171108366) (lf 140203907735787) (lf 140203907735787)) (lf 3244397))) (node (node (node (lf 1006706695) (lf 131954818244720) (lf 1006706695) (lf 1006706695)) (node (lf 7315365933) (lf 1080973873006903336) (lf 7315365933) (lf 7315365933)) (node (lf 1549304248285167640) (lf 1153057306910392380) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9372081034554964132026) (lf 9445615761434799013924) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14295670931) (lf 13423149096) (lf 14295670931) (lf 14295670931)) (node (lf 1466535) (lf 9150666019036560490540) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297)) (lf 141304359002353)) (node (node (lf 10537361549) (lf 131956831289446) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021037) (lf 9298185950421209350228) (lf 139100906021037) (lf 139100906021037)) (node (lf 1621357445350457384) (lf 8117450174931155845132) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3359031)) (node (node (lf 1008911880453079196) (lf 6862999529118679597084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503794311) (lf 1112492471449255948) (lf 15503794311) (lf 15503794311)) (node (lf 16175194349) (lf 8707583863400931000346) (lf 16175194349) (lf 16175194349)) (lf 3375485))) (node (node (node (lf 1188972293469052934) (lf 1144037459983581280) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433647) (lf 9371981909726180720680) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 1071986461069115443) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 8781641074365243818044) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671562903) (lf 138550008840236) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 9297996781644673400884) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490593) (lf 8781641045777941495816) (lf 141302345490593) (lf 141302345490593)) (lf 9482770504547611443392)) (node (node (lf 1302559) (lf 9150359763266782461976) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9372081019704308629600) (lf 4362592287) (lf 4362592287)) (node (lf 1941613) (lf 6051225688587089690638) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 125905424130211) (lf 8486511165991677591580) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925339) (lf 846775145766289422) (lf 1925339) (lf 1925339)) (node (lf 2023635) (lf 8781532969282489057306) (lf 2023635) (lf 2023635)) (lf 12080734260)))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 1138821) (lf 1138821)) (node (lf 15503515811) (lf 9371720695450234617886) (lf 15503515811) (lf 15503515811)) (node (lf 6241820755) (lf 1112518860668239898) (lf 6241820755) (lf 6241820755)) (node (lf 16443547861) (lf 8117414157129253093408) (lf 16443547861) (lf 16443547861))) (node (node (lf 147337511141389) (lf 86871887822876) (lf 147337511141389) (lf 147337511141389)) (node (lf 1080969475363537064) (lf 9298023798844391161900) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 139103322218653) (lf 6936615357632695353352) (lf 139103322218653) (lf 139103322218653)) (node (lf 140203773386943) (lf 8781713149551467921500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 9298167925027583557696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 130307497681093) (lf 6936669403027247153164) (lf 130307497681093) (lf 130307497681093)) (lf 3260687)) (node (node (lf 122608365592731) (lf 9372026936926361485336) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806492703664705601592) (lf 806229004821676040) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1135037413930598572) (lf 8781388847497343172622) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162463))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 828755251310133384) (lf 900815594260381736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510272597) (lf 1112518861339328548) (lf 6510272597) (lf 6510272597)) (node (lf 8523849851) (lf 8781713116566119088160) (lf 8523849851) (lf 8523849851))) (node (node (lf 783713206178758790) (lf 94568603549726) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416622757) (lf 9371909854331165917228) (lf 12416622757) (lf 12416622757)) (node (lf 123710025195735) (lf 6051252706886319079432) (lf 123710025195735) (lf 123710025195735)) (lf 70927023611969)) (node (node (lf 51129505521691) (lf 138552693194836) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311917) (lf 1117019164847833190) (lf 68723839311917) (lf 68723839311917)) (node (lf 1108016365720846502) (lf 7231862344203410636812) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227941)) (node (node (lf 10625756967207516209176) (lf 9297915703657241051164) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1459221260487139394) (lf 1112519958971924488) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 140203773452463) (lf 9445723835731228196878) (lf 140203773452463) (lf 140203773452463)) (lf 3162479))) (node (node (node (lf 10134560903) (lf 139651399532611) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 7896161319033439420456) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376104027) (lf 1062957276212330564) (lf 6376104027) (lf 6376104027)) (node (lf 70926889361469) (lf 9445723847825856102436) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12147957893) (lf 131952670539816) (lf 12147957893) (lf 12147957893)) (node (lf 2023615) (lf 9372080991117006307372) (lf 2023615) (lf 2023615)) (node (lf 8657838175) (lf 8117414143935113560072) (lf 8657838175) (lf 8657838175)) (lf 141304358904001)) (node (node (lf 121508719730843) (lf 138554572243056) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 9150593984532266614870) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925227) (lf 9445615748240659480588) (lf 1925227) (lf 1925227)) (lf 3391803)) (node (node (lf 303139) (lf 8412553052910864777244) (lf 303139) (lf 303139)) (node (lf 15436677254) (lf 1112510063635562508) (lf 15436677254) (lf 15436677254)) (node (lf 17248952557) (lf 7231862351899992031258) (lf 17248952557) (lf 17248952557)) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 1135039056821846128) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040452263) (lf 9372062974519473537064) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057749) (lf 1153057310131617900) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 8781713131959281877052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671546503) (lf 136351119769646) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 9298167918430513791028) (lf 12416524441) (lf 12416524441)) (node (lf 1153045214564941984) (lf 9445732839631948070920) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3383707)) (node (node (lf 52228882915343) (lf 7822284261949826400280) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 9371981942711529554020) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930605) (lf 8191048001141289992206) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 125906229469349) (lf 8486529180390187106332) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449862223) (lf 1112496869630050318) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 8781641055673546145818) (lf 2056371) (lf 2056371)) (lf 14362435670)))) (node (node (node (node (lf 1204359) (lf 837756401438113822) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 9150593953745941037086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832804051) (lf 882803943993278496) (lf 14832804051) (lf 14832804051)) (node (lf 1040503) (lf 9445579730438756728864) (lf 1040503) (lf 1040503))) (node (node (lf 94567463469188) (lf 98966515908636) (lf 94567463469188) (lf 94567463469188)) (node (lf 131954281644200) (lf 1035937877001551916) (lf 131954281644200) (lf 131954281644200)) (node (lf 1135030266232520860) (lf 8707502788712033533960) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445881518900173848766) (lf 9445795937305731367006) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026781) (lf 9298239982621621616704) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081079461) (lf 8707556834106585333772) (lf 134706081079461) (lf 134706081079461)) (lf 3195163)) (node (node (lf 8191075032088930599054) (lf 7895918118056491204636) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559225) (lf 1112479277041090568) (lf 12953559225) (lf 12953559225)) (node (lf 62129856929839) (lf 8191201123528620867598) (lf 62129856929839) (lf 62129856929839)) (lf 3293535))) (node (node (node (lf 13221568645) (lf 1116994971498381370) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965370924) (lf 9297996775047603634216) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6510272537) (lf 1112496872717058108) (lf 6510272537) (lf 6510272537)) (node (lf 16980599019) (lf 8117414159328276348964) (lf 16980599019) (lf 16980599019))) (node (node (lf 1728659) (lf 136350046027806) (lf 1728659) (lf 1728659)) (node (lf 9002857885867424759972) (lf 9298167914032467279916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162911) (lf 8191075019440519381000) (lf 123710025162911) (lf 123710025162911)) (lf 70926889525313)) (node (node (lf 33537319477261) (lf 136354475212896) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570745373) (lf 8265105231896812109908) (lf 68723570745373) (lf 68723570745373)) (node (lf 8121098343) (lf 8781388846397831544844) (lf 8121098343) (lf 8121098343)) (lf 3195179)) (node (node (lf 123705863954585) (lf 7084324429206577840156) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 1112467182681440268) (lf 125908377215173) (lf 125908377215173)) (node (lf 1144046262788341934) (lf 8781713106670514438158) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3309935))) (node (node (node (lf 11208351879) (lf 1135023663659057236) (lf 11208351879) (lf 11208351879)) (node (lf 15906218149) (lf 9150593959243499175976) (lf 15906218149) (lf 15906218149)) (node (lf 14832853203) (lf 1153029268759904324) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658288700) (lf 9445795905419894161444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14295670941) (lf 102266124582956) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361316282518) (lf 9297996778346138517550) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510321697) (lf 9445579717244617195528) (lf 6510321697) (lf 6510321697)) (lf 141304224686273)) (node (node (lf 103914654638221) (lf 139654889193596) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905906333) (lf 9298185957018279116896) (lf 139100905906333) (lf 139100905906333)) (node (lf 876643) (lf 9445723834631716569100) (lf 876643) (lf 876643)) (lf 3309885)) (node (node (lf 15235080355) (lf 1035937875927810076) (lf 15235080355) (lf 15235080355)) (node (lf 1646729) (lf 1112518859728715788) (lf 1646729) (lf 1646729)) (node (lf 111830139851395718072385586) (lf 8117414153830718210074) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3178881))) (node (node (node (lf 756688309476966532) (lf 1144050654123114616) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664227982) (lf 9371729710346070769708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861204) (lf 5903588682303826657288) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345000124) (lf 8707854102468317904964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 125356405981236) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8855301948771138011194) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 5682236762817187397644) (lf 15772459235) (lf 15772459235)) (lf 3260681)) (node (node (lf 88521357615247) (lf 7896161310237346398232) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575583) (lf 9298276031209849946212) (lf 12953575583) (lf 12953575583)) (node (lf 13429788193594314407980) (lf 6936696425724523053070) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342667)) (node (node (lf 8412526040113757855906) (lf 8855473069064303984668) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16107962568) (lf 1112511163281424398) (lf 16107962568) (lf 16107962568)) (node (lf 9224480056518695862450) (lf 9445732849527552720922) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16912572540))))))
set_option maxRecDepth 524288 in
private def p31640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x840fe4fdd801e09027d3c1351f4d3f6e3de86fe9fb300d428686f29faf137c2404fd5820201ba7e9c17309b21bf608081b080e31f1c37e806f80e200040374fd1828a3f3e20c8f589e1b022c7864f1581de3c527e6c70b1f4606da7e5ceb301313f2602483c89f8f1f2c3b44311854e0c4238ec71d0f961caa7e2c05501653dae22e8f6a8e631d843984fc387ea3f062b585690bfd3efe22e84e902ba127a7dec203056e0b7a7ddc4dd08fd3ee627984009f6f03fc0714fb58d2216f27d9c6090d053c7e2748f1e9f63190c1884faf89a6120a7d6c4f510913eae08380809ec30f847b04fa989d610123aec7bd0eb93e9e18083428e1f1d843874fa58272025a7d1c7bd0e5d3e863e6878c9f3f3b842414f9d88ba13227cdc45d0d22139c2644f998c2619f27cbc14309053e560478f93817a1a127c8c08d00aa02c27c7c0bd08d204a27c6c16101393e2e01680949f1318a431284cc9f0f18a431284c49f0b0b3c2fd85368a9f153c1dd4f8382c6074a7c0c02d00d51c863de87208cc7198c33585fe9eff3ddc04a4f7d8cba09640a2857f1d66025a7bdc7b30f253de615582a900513dde759857e9ec3012421283c2910706140c482de8f671e843d9487f85ee04323a7c3ef098d1b5632386250daa12e434c45af8b5e0fd234ec0f508690d2e31283870e9d0c3e312869c857f0a9c1a582bf061e011c0f8887b817a00a2425c08f054e3d82424c5d10809211e43f884710921a9442548478d621af44414845908a211c43d86bf10e93dd627a86f09ee7075c75846338c4618ca7b8c0a71edf01a4388c7110f961be27b6c08f011a0b2416281a69ed713a424f4f69809e3d9e04a87070f9a1bec034477f8efe0fb27b2c4f3093d3d861c2830e9e171f1c37e480f8c463c2a31ac6230c6920367b0880f065620327b0c32d067e20c23fbc3f109923d8426247ad8f9a1eb23f4c7fd0fee1fa27b1c74d055d3d86047808d06fe03e40ce47f788821fda183c2a302220c1a3ecc2a3060d1f5e3ec87d68c63188c17c86309ebf116c0bb81169ebb3d4c04a476b8f9a1daa7adceb90e093d661d88f55806a3d540494f57876202547aac3b91ea71c3c3b08772900320d441b844910013d267a487ec8eab1f643aa41ab8fd606ac3f64f51827632927a7c6230c611636308858d0cf53d36107827e9e8b17d433f4f03871616ea35dc6110d75210e78188431e893d1e1c38f46855f0a8415747f38c4a18f434c41ab83561fca7a5c301103d3cde047808b1e6d0d76047808b0046005c07180e706ba05b243bc58d0d01211643b86bd0d72211243bc8770d8a21227a4c08f011a13040cf4f47811e0a9c32483169e8b212c363886e9e87184433f48438d5e1ac442146bb8b1a19f20d1c8350d7620e20cfc19f05aa068a7a0c1b11e7f1c1c79ec7cd0e593cee308858d0a4a17cc33d4f398c2a19fa3b2c6230c1e0bbc318474d8eca1f4c3a6474f8c921a7237bc6f70e9e0b0279bc35902d93cd62fb82de9e670a9415f487f90f621fc35588469e6309442ad857e9e5f18f434d496f82ba074a4b5c96f088625aa796c1db043d1a1623181288d031a142f186809e570a9c32183149e5318a4078840b08693c9e311860b1315295e3088683148b17cc293482b854e0c3a414c82b105a110c4144a438c46295a297c627042e141429b45298a5217942974a41948a29043578a429e4b0bdc08682d9046d3c8e16282d3046d3c8658e8b870d562e2278fc15d084a127278ec6170a493c6e36c83810d3905660ac8f198116010404e4f17821a063416f4f1585e606f408647a987560e7416f454f8ee2153c37ac6f50f51027e04582690086027a789cee71e233ba4787c7af0edb1f1c3b64f0d8082059c04e4f0b85ea18d24b1ca5f0c46258a784c76b0f9a1e0a4b1c96314b2297a3a4c045078909ce13982c10e921f243a94f058c463c12783c08b008a027a782c2f90c693c0e43f88690d6e211a780c50d0b922de252dca5b05aa1a7a77fc5550f5a1f343d34efd8bc617d42154efb84ba027a77cc2f71def03c40864a5b8c4a10d42fa869893170be4319498987e200a24c2c989130a262c21b898c94b30bec31a4a5785f618ca21ec43d14b610e452c443d887a110c52b498992fe262421c898092ff10f4221897e816702340594ef5843613f429b4ef38c1618ba778c08d016202cc041808101f20e2417b8eac9ddf022c04f4eed8f961cf2775c3b10e0a1da41dc8415013204c42504ee98762143401883ba8de7025438486f30eda0eea773c50d0af93b9617483ae9dc71c2c770c7bd0f213b7e1d8851507753b761d88515006e0eea76dc6110bfd3b66017822500d51d1637a87449daf158c1fa4ed5820e0382769c5db08093b4601b83b1077607ac767c7710e731e8439c4ecd8b9a158c2c9473f8f9a1cfa765c0a91d6b3ad439f4ec98a4e173429b4ec788d20fd2758c0331d620252762c7d30f853b0e11880829d831cf43e587049d7f17342014ebd8e0a3aee3e587109d731f2c38e4eb78e3e3ad63e687129d671ecc3d0870c9d6307a4757c7090e6f1f1c39b40d1818a03440144ead8c4e084c16f4b83870e19241894a6b9d5a2e0c2a38a6a9d5b14e429e8a709d5714e459c4b63842614da5accb6316b214fc5ad4b638a8a14ec5b14ea981e210d2753c06307b13a96170831b072d) (ReplayFast.packedGroup 6 0x3aec87f510180ca0b7a87fc3f902ea029a87ec385062143ee0538ebd012543e63398427094143de2b190f5811e3b1a879c767094143c61c28766a1df148484450ed85da0432875c101207143a601a850d21cf437c04947c584a21f12182c4d308fd0c0e01c809c840f0c0c1828206a1cb099405050e3807602020f6c08f017a03840f680288c37038430d80e2a1c30bac79950df9ea60eea86ec56721b715942ff502b8c5a40aa86cc0e101c6435e30d8f32a1ab041c81b50d38c5a171c2aa50d18dea1552867c24920a315740eb9050a19b008c07150cb8e1e1dfa864d0090bfe159c1fa50c78eee1e62862c5f90869430e110806aa18301241e250bf804e0802075c5211ffd0396075801901c942f68008f80a177092404a50b980163ac285bc181205d42d6016822520fe40b47c050b38b120fd2858c46b0bfd42be339900907e942b60bf9054a157011c100802701c542a62ae8752a113158c12f9088a14f40047c550a58492428e7c5870521433aec77d509f845a01fa3e8c70d0e0a1d1475d87d0a13b0f7429086e2a137099478350998e0a026284bc04b0a420f2284ac6f10dde424e31e86a0a1230e1c32486a0a11f13f429b4efb87f63bea760cec104794236058805d05bd422e2058434a113173c2c95087a0761e2a842c4590235420e22b8480a0d3115c83450818e1e024a83fc513077541f60f283baa0530eec0ea9028a0f7184c33f507980621db482650778086097404d50758d221312829c0370a2a414a839c0f301ee00a2838cebb014d41be3908717014d41b60568eb5047941ae0eb823ca0d3134424050678c2e149a832c2ed1e65418e22687850f1d418600a80b0a0b7416c11e505f8f16120282ed01700fd416e3a3877ea0b31a8437450578a8e01aa82ac1492069414e20c83bca0a309c411e504f806a413620c83b8a097076c014504988b20462823c4210bfd1f763ad87dca08b0fac2414eab82923aaa821c51b0a4617fa820c4fd0a4d40be023902ea07f1efc2d4503b9d72116481d8116a07b3ae422c811b207700443a95037807a40da81cc04f00d140de118807ea06b02f4094501f8736407a7f8c02d01253f66024842507913ec613e80b29f2700d41dc4f858ab61d4a7afc04f014d3c5e081810905bd3bee0278ef184e202a2764c04f01513aae05e80e29d4b132452dc649070e0c424bfc1771ebe1f9600480a6845b08b411a82de8fc7018405847d3809e1c1475d80a88fa302a4005823c8f9b0a9c7f8454f8762153a3e5c0ef1e2d1f2602a8ef08f8f13f476447c587623f62379c3b10de51f0e3128a5a8f7b022c77d468d889225fa1dcc3b107710ef61d883bc876f0ec41db43bb87620eea30fc61f0d191a2e30f868a856314ec75542a185420ac21b6c36d1d491e060a48f928ecf0a9c7d8475b8ece1d6a2efc7c90bbd0b063e482c08ec31f243c047478ec21d1a39dc7610e751c963b087248e371d8438d47778f9a1dda39ac7cd0e691ede3e987c28f431f4c3e847578fa61d5a27dc7a109f51e963d087e48ebf1e843af47978f7a1f8a3c3c7bd0f0d1e163e387848ea71f2c3a9477d8f961eda3bdc7cb0f2d177e3e285de89f71e9427d43ed8ef60fb23bcc77907d91dde3bb83ec8eeb1df41f647538eea0fb2160c75305811d463a882c08dc700fc1e2469d8dc6203a208c4110d393cbe3128f2e9e37189478d4685811e1a1252cc62314b13bce3118ef29317188c4c54ef58c4e3bd2095c08f0255049e0478126825b023c096412f811e04ba05bc08d016d1a663128698862f0a9c18b4315854e0c52350c6250d411a6e312869a8253023c09440a18116028204dc08b013518be311862e8d3f189434f4b638c4e2d8a29bc6270a6d078615481e0816b023405a40b1811a02c204ec08b01393aa63148ea8886b18a421a45f18be23e12819c415093940c62d584b30f771eec3cec7bd0f3940be16f8109056e0382816c76b0df5108e02584230a460f22815c689171140262309008a053142c10050278c5a25527c9c08d1f25409613a82de8f7f1e843df50238d1216aa810c15d020e074a80fc3a9202d407602382008de700d412b85150de5406e37d871300d2029c07f816f0399405e02b9016a033094404a501780b20b7a7c6c08b1f1940562ac85aaa027094404c50119e1e15f2381c08b02c200e404e40898ec21c0a043c087002a0222807c6110cf9403627884049d8b197424142078582177c762875083ff081c00d81fea017063c16f500988be17fa803c00f023540163a287229f671bb47d986ee9fb7046438fc7cd0e3d1cbe7ed872e9e7b009c073478d9e7a1e327fac08d08d206547fa5003a006349c68b81371a89400e80181330282377a801ce170276371a800c6fb0e0f1f343834fff80960f127fece610ca639a27fdcfef01253e3e0478f8e97070a9c5c147918f221ef43b74ff988ba12727fbc44509093fd6094801f01613e4e0bf8f929f8f191c1874a798cba15fa53aca7514c21abc53c473d9f8e1cf27f9c055007601fa7f8cfb1093d3fbe38387cd0df63fb608080689a373fb409f81350286346a7f6cfed028a04f46894fed9a5604e46e5484989d621227f5c921122a1abc48e4fe989c2120a189c2a706253f9e32a865d1c613f96002823c9fc7102c2ff47c38f86177a7eecfdd02353f8601082009fbf)) (q (ReplayFast.packedGroup 6 0x1c1475d8eb922d633ec90a80e7008e397c9078885110e079c44652159c7239e400f80b9242a3704058816f0602045290ac1711ebe0f8c08b516b807645ac03f5211848a094c0ff8e5e80ef3c3433486130ce6185403b8d69242a33ec016921301261c247859210a42f0c7447d52158c26185403b803b01ce007c1ef8080a42704c407252118672483e072815d020238e2038c0710e1148360bb8f5e8673088403740778ce619a403b8cfb0c2219dc73c822101fe185403786fb0e0e3f6474680310bd217847868d69012604fc04a8131027238e419c833504a6380c08188fb1cbe02f4114839b205d482e129809880ef19dc33986691cf2184c308860900fa01dc1e38e8d020e38e47868d69006a04fc8e587090eda0ee449688a50886125c493416182c20282904c4930c2619ea838c4c1071a1a7a06cc0d91b1e14346ca40d98a26143c6d540c981b203240144a83886a10fa4dfd0431377012c1e44331866a0ce41948aea864b0cc418f89bb063626fa18fc331063e0c945414aa184be46da544c04f20e201aa540caa1153a151455149bd886a0f62198c9bd15020cc45444a8f99b604e46584a87a4122a5c543831b151d48269048a89064e2a0a904c32106662a02903c543125548160ae8425009203a2901c03501293dbe0278f6f01514806469854b128d25fe75c8ebb07f225fa2e5c5cb236d439e01a90e681eb03d401451ff8a660f628fec0f30051029602780a48f4318dc367865f0f421f6a8fdc3ef0b9616424ffc54313fd47e63aa87ce9eaf00d47ab4b578c4e18942dc4b49809e01aa5a0c06307ad2cfe02380e0930b02ec070468d8a1a143c617443f930a1a3459f843f08762d2259fcb41088a2d5a346c4470d1a110459f5179808e039407182a522f1292e52591f91666152459c51f98a8e152c59a4a4b949e29442a28a4aa3ef17441ff42a1868a0d0c17082a0a2bb457438551f58fca045a8f9cee30901451e8a38704a3e3106423f51d1828206c4396872b0e0e3aec8e88092a3df03dc0778080a3db00d48d051eb807245128f4c689096505ae0b591e784c202828f2c2f7046d3dde7bb8098a3c70e8c14d44858f2212128f0c3010efe1d1c11f51df82120ea40e951dd8832476e1dc879109014766083803b07360e8c1d490d9202e02ec84f51d782fe02c28eac10b23a70ad407051d18002029a8e7c55b0481473609d91cb806a024a8e4c081010603bc11651c78d3e1a6416285e31e9d16c62d891c5843614da8e1c46902553c6e25e8f1b0bea3aa210ac0291ef2085416f46418c7e19041fa468b86f21a2a8e0c015004208120c4c189016946fe37786ed0c12262a8c5c0330a1e462a8dec4f308091f6631d87d8a377181423e865ea373018405946cf8c6e1a2a2d9c6cf071616cc7974b378b5e1a6a526cb3714a2293429d8a4a966f2cdc2a4854316612cde59b853d166946de2b18594a36b18f41874faf88ae3eba8bdc17708b645ec05351b388ba0fd28d8c03304ae025285ec095001642f2758c2570a1e3ac28d7c38d0d4146b620990da8087010c3de474f8e9e13148d5c38d0d3545268a49034a3530fbc2c951a789ce41d28d2c04102ce026a823c429208d468e01691a18282024a838d0710df1467e09d8459090146761f68ee108fd466e0a481832069436e2cc85930c7e436a89fd06908ae44fa8ccc5f90ad9465e13780b4a32b0eb414f519382e2029a39dc73b0f693dce1248f72a32308941248eb0a31f19b424d51158a4244520f4c1d703d14636016918b8afa46267598094a30f11643bb518589fa0f5a8c1cebb0155460623481a4a2ff00c4826517d8ac616f28bdc71b0efd456630c9158a2973aec8a5517981760b7a81fd03f0ee945de01b8419229d0c4e3218312a2bf1d4c8af4ecf9d9e07a28bac031083245ce7eb8791077145c61108298a2df0224035516da04a06660cc80b0a2d7007c073516989fa17fa8a8d151022d459e23384650a2d459623383f4a2c700dc28a83bca2c311647eb515f8f163f5a7dbc03107723edc034515d9dc23f5a7dbc4151f6d456e7eb878b0f1e3ae43b6811700060ee28acc1f91e65441e0809106a2af156c3bb51558ab608f28a9c12d21e204a28a7d14f07711f2602d83d70f920f528a8c00f0479453e3c89082a29b194c27084868c93127c24e86130c7e17fa1c3c649070e1a6a8a5c16f1ebd45261c2812ca28f1dec258514584ca3bba8a1c16f036141b6138906ca28311b423585178a2e14742ff513f9dc20fb289ed08321fe1c6c3ca513b82e23d7a883c04f220d3f5e20c8fd68a0b085c28281e0a26f0154812822d226d44e60b79034a26f042c7f94f0987723c24226505f88b2446c26a8eb920bd44d628f90dca267116c898c3f70ea540960589025016544be86f8098a25b107c86e512b887606c2812c3892049420e26a9082a253054c893c0bd025944961fa812d0c960c42891c45d0935448637d87071fe1447e05f8431082507ce0f98028a23b0b140d0511b82e6116c08b51198aba08f288bc05f05bd402e0c9900aa1e702f48799034a22b097c0ff5113a1ba0fd2879c12d032643ca38ec45902e2045c38e81b0a223013c7f7506f88b205c48378116a21f042c80b510d8042080a885cfc121e93ad675a80aaa21305bc053510782ea136487f910583623e8c38b51038df2) (ReplayFast.packedGroup 6 0xd2c1c083668c0f18e432f42af8c0e0aba960c08f0116400e68d90029d5f3abc0f452bf8572081295ec2e92577185479952b99afe0c046b652b7849634ba95ac6090c5d4ace6b4824b1a814ac61c5869ea55f0d94956c383062d4aae6d281771ce94aa61c185bca13f009400b87651e0a080a0c3c187031a427a92ec60b1485401e7768eb9047e08ec1f590069d6b0fec75a90508b670fec2d94f5b88b249747ad80968c770b6413f461f8c76187a890c02d009e44840354aa18b9e2a82435c50b21cd183e30792a8822f21ac08b52a985de18ca953c2ef0c1e3cca3aec139060202641a2875d0e154a962ea91bc90d70f8c053485f84de0a7242cc85f10d611f442c52a38bb219bc2ca52a18baa16f294fc6790b294a7600680a890bf4a7423c847b10bd4a76409847710314a6e3b687789047129c2558822a3df0e24040808323de042c10782dea53318345215297925a4a5652c8f05010d49d693a84b08e371c6c3d152938282025a947c45d251d4a4603083d68def014437b528f89ca1322946c14f013548361fc920ca5173f048d94f1982ca3c628cbc14f1e31046e22c83010236003c8cb5289832602f489252878f9a04b2942cf0b1fa949ee0b780b4a4d313b4200503d8a7623627f0c55d03ae09242d487c1047916ce2d980a89f070c042ae903c927709f48dc48f5809e03fc0b78f7091a3041c04346d59aa60934732454d817a415423586850c3610ac07141ad8bba1754746927b19ca153446888f5035a36ac13c862d0daa13b47128919820224b452c88888dab3a347458e850d3e1a763448930835b49ec672804f0baa3a2c1fd88f505160a1413788d10a9a17747468f8312261fd446780a9044a1c4c38c87151c961c1c3df8f0b0086354c01680690d3a155c04983f5035a1b54712893109da1a24742469d919e17042d485430d3a24b247ac54d0baa3a2c8dc92691b5523462a684008d3b1d9477981fe8cef00547f045b38e321efc2d54553804214bc1eb454d8bba3a3431683fd24f633942ee8f830a9a0a141458e8d0aa616cc11287651de619da2d9c93f123a1adc360895d0b66256a2a6c5d51d163e0c8dc8dab0a9a0a5434e92868a9b1754745854d237236ac1fe85dd1d1a3e0c14885530a7a09c447a8ef311ed154e46c88d1119a18bc360860911b5153693d8ce50baa3a2c2e0854d1aa6010c72582250aa61e9c39f9271048a0a148dc90511b5515361fe927b19ca175474585dd1d1a170401692851b560fec027891904de0a141458ec90e261c6438a87070dea3c2c2a98069044a03fc0498e4b026215340e992831c4924669428dab07fa175474585dd1d1a4a1c40786350c5e0b1c2f286090a6e254c48c86c112754a1e13888f6a50b46e41fe927b19ca17542ee8f83050a09e494287651de618bc0ff85e51c9616c41128249145d4a167458e8d250638949188e850d3e1a2426b8b6ca507138c49f527b9f0649ec1ef8086a50316a43e0c7470f8149fe1ef927d80b60f5a93dc5dd1d1a296431681071c4a138c93cc92d24ef0ff449f52758f461c6c05352738d1218b459e527180823bba937c62d125949b622c817102313e0e14782890baa3e0a935c0391ddd3e0e8dc8dab1d163e0c67283df24d309c44794f839d1646e46d583fb0442013c7c18d531dde00ac03590a18df23bc675d8ef09f073a2c7c090a10df10fa61d18f8287cf0f9c00883e902360c0439192678e8a090208dc301027a046a932c0c102fa04a2931c2b903f949860a88ff4874f056c1d3836aa4bf08ac0ed81fca4bb04ec08b525b9dc6025a92cc231053d495e28f85190bfd153631587650aa61534110850b03fd40c605880b302de09bc818525583761f8a929c65d0ab23dda928c1db205d493e0ba8a88a49b158c8d98fc707e9492e2ad824f06020fb43ba87210e8a046c00791ce9dbf00dc76f87710e8a1ecc28a81d70496156c76891cf0b020ab417f865106d109ae13580a0a493116409b8116a32f3ae47768119047605bc8cb524780620ee285ac04f216949161f785870941490e2728400a06704c481952419dd2143491f447f87721e4423f523f8ee21ecc2bd523d81f210d291dc17f0fc548e61ed83c2a46f120c840d0810f2948d607f81d2a46713ac2eb83fea463062c3f1522f8f1e48b63b683b6a4573d6c0495229873e0a5a913c66f0b3148961cf9223845e0a7a8c7c45d09ce463a8f9d1f3012d44060319100a44303bc263521f827225fa37bc0530ded3cf6013801b01cd2aa60238f3d0409111e55e84471551487601890eaa437138c26b8e32a43304cc8e5521580c20f52908c2f3075d223616a82c50219221643f8ef91d4d19de0ff8e4a80ef01dc24b88850cee19cc3348e790c2618242f3888d1ad213cc2728e391d5204fc454c8b3114e10e4454488d892e3c6203bc6090cee19a430886130ce6185403b8885242a33ec73c85e5111a484490c8131027212742318e02a43303fc01680990e123c2c3b69219005a1004202806f00d2013405983db1d1a16c41dd85490a7a254290cd0391b813d9e027802d1ecd485601d807724270f7c02d8082a41f22cc22188aaa1fb04b487e8128a2d7011c073910d804e080a442c6730cd22214446cf0d1ad1221e886807e910b19a430986730c2a19dc90980770c2203947ec815d02a63a3470180350126))) (q (q (ReplayFast.packedGroup 6 0xae40ff4eb78aba090208eceb70239257e4ae89210d7a257a969c3a3053d4aae02d83df08814a5607781a4a4c713b4769520f87be100a8f7c463029a127a0f6c67903d9474622b84b0a2c30f7c624515d8c9615b282dc141206745748f64fc58492416a7d5c4d323d13e5618785bc9f231da48274f039e0616e2761c1810736073a73dc3df1f7139e601d8e71811e02f42a980289cd313f45b14e45884a387e02492389bcf11746d2c4e909393536023926299bf3e4c81991ca989f175c2ca4c4b808a026a492c1531f2916161f086e283df13c41ff41ed88c6055c250407782960c240c0812680e301c466f805b1c8a01dc6a6892503da39a40388cdf07c210042728e71099e49a470f84031896313c01f92c71b4a1b8c1e186170102020c07f91d102e2379c047846907ea161427f852703de0322722c1ed1cd201c466f83e11896313c01f92c71b4a0fec9658e7a924b01c466f81ed1cd20f84722892509ee1002722c07119be07b47b08e6883db01dc6a6807119be00d44928e1f1cf23e4472291ed012639c409881330076379c05e8463025204b41c287cd034a0b2407780f7010a07b486c47cd89ca1f32722c07119be3eac722803d1cf2016c7614fab8e121db403b8d4d006a41fa7c8c07119be015473c8c4b189e3e447e2803b23dd39e603883df19bd39d62728404924b01c466f892380b60f7c01d8faa8e0713b42024441807a3b0a03bc44100e2337c1f08e691e1a01dc738878f08321db41db850d0a261c0a03bc44100e2337c1f08e69060604c403b8de702b23c3470f91611ce11c0e73c809f1c89110603b8de700e2337c01c8c4f189611043818e71060649a49638e752556134445c81bb124d110670f80771bce01c466f8039189e312c1819295258e24b46d281711172067c20084bf124a10e4220892301aa222203bc14f00e20c0c66f407180ee387c03892d2a09b0fe41378ec886ef0fdc81f4147883241a2038c3771cd201dc70f803100e213cc2768e711cea3f3c826813b0ed2379c75d814724763692038ced300e11bce2ed91bc80e30ddc73480311cf21bcc722920f02624b9c9708e7125c6011c251849d08c219f4308861501ca03a407f8027040a080c122822100e20252970ce7906ee4b8473452e9809e406a973c3771cd201dc70f84f31ce24b8620c92e0a41f0ddc73480771c3e0ec47aa920f09e64b9a907c0771c3e0ddc734920f25cf1064738520f882a0574251849d08c219f4304920ea5c71054970c2511ead4a160638028a2f7122c1fa5079a0f21c228a1c42d08a13c1e02790fe80ef01dc7838e788f7b0e14892476780163fb2105c457090501de942914306ee39a43de8d4d0062464472287670a1601dc04a87051d763bec6d2825f0b32164c97188eb0c7e19fc2a2860911d901de3b3850b06ee39a43de8d4d232239148a1855d0ade4a140d483b1189e312c122859925ce369402792e107f6082c77d80771cea1c4c38a90db22f61dac7858047017e379c7dbc1531f6d4b9e12287bd1a9a0ddc73492e31ce24b960a08fcea5c74a143b3850b080a16641bb8e690f7a35348c88e450ade06a40338c4f189601dc24b849321b61f8c02380bf01c603a407782b702191d9e1bb8e69250a450c3de8d4d00620eec87387690ee604c40a081331d761c3c7388de71df6025423180bd206a3694122812d03261d9c18885670b2946460eb851323214a162ed83771cd239e494291430ab2170478952858f7a09446a651439cf6175473d83771cd21ef46a680311e0e39e42b191430ee61c3c04991a3026639c46f39171811e118c1fa51439e0e39e42b183771cd21ef46a680310776142c2c98591048a02543848f0b020241347f6806f1ce2013c03b8da50c5e02341fa91b3091639d42a4854709b22da2881d2850e113c1e3de8d4d06ee39a40188251012a1c243b68ee88f7b1ef47868e708f7b0ddc73487bd0082040426f8419013a222c06a89328f7b3c343de8e70918f013c8818fec8f7b04041bb8e69099e0104018904d0ede1dcc7d180891fda01340278da5013a02c4098914286ef0f6c8b88377008a1ef47228f0725ba39ec6268285237208946d28271118d45c61bb8f07051e3132758c3db0e911836306862e91e709bc8b843779a9a0f6c96e83db1d62391402583c31ffe146c47983d707a62d04030840b1b4a10d4934837691e7100c73d85b111e646e41388da4a5bb17542014eb19d9e39e41128eb0a5b3130418752d78a160f028cdc46923353b3e1ed8c48989b0f6c2014c498bb6100a393c03f07ba0f0a1bbd24325c1082e0d492e125ba1bec3b5870708ba139410542e587b60ffa105c02d012604c424e8415084a4b620bccecf0775051e7348031028e1bec3b5904c828f0fe402780a9014e05e41bb816f094a4b5c734803118923134035806905ca082c160872722fe1dbc3b98ee10e1e03fc6f38e1f1cd2052420c854d20d2011c0a390bb1c8949d60ba83f909aa115c93a52e19c3e39c48d187091e164b7296fc0bd025d4b7670f92db805a43aa96ccf931cd14b5e0518e7525564b561fc80a6a2df45bc3b952d382b23532968c4e507fd4b3e22b9130a59b15642e1857c9d63075c75852cb8baa0f8420152c980aa3ec2963c0551f2247bc7e252c5837a4842961c0bd024d412e032904a8cbf13d4202434b8d3e) (ReplayFast.packedGroup 6 0x4dae32a936a8567096c15954038a2a4e22a00c3f90ea5217e3a287390a2a217a9ffc65326d54ff612d8296a31346242c14ee78b923b9a9fdc2212799069e1d184f3039e0d9c99b8385034d4fe6880843307b1069e27993dd039e3dac0d353f7846219dc86a53f58ca23d9281bd01f206d3f7e023810704623f7c81b53f38ab217142bd53f18ab2170c2bd40a5809e40e47c080ff0442072c05282949ee3013c7b8538585724e1200dc027003603a29f7c1c10a994fb615282a706c14fae22b8cd8a05f02f481753e9839210129c2d3851a99217e9a1885f03d14d8628a93611db94dae2e2936a8303118c9328180a7cf1ecc798418182ba011c047846320aa02f40c053cd87464f329f2c05b08814f8e31186250ddd4b8612d92e0a7c319447bb53df84a23e2a9eed3dd03a5497632893df24ba1bc29efc65108fa11ec378929916854f7607781cea7a317749e853db8ab2170c78953d98bba197a9ebc25b26414f561fd93d384e21f463e88094a7a313d420353cf883205147a953cd84b60a7a927c145249d02960b7826f0149401e1808139200e42629e5c5310b594f26383876b19bd4f1e02786fb0e263e04764885f8442217a9e2c21904294f0e27891f69fd3194c7f453c1806a126c24f93bf882a04c47a9533788c6055c24f52c780764b1a1d9c2b9266d07660ec83b2a1e7054c23190f2a677054c99d512389ca448a9dec0990a16437a9cfd39f1fd944ae21b912aa77704cc0d8420b89aa082a9dcc4e91f394ede09c81331c354ed62ac85c31dcd4dd605d9374a7670574251522b8ca63dda88dc1332456446a9d8c1dd00514ebe2a489f8a75b118c097511b8266446a9d5c50b15514ea617482de86ef116c1bb53a7a2661da29d2c419090a45fa9d1c76922fd4e863c88146a73f002c8aa539d817e10aa9cdc559207d4e660b787e2a72f0adc0725395856e0bf29c9c6290c4a132a854d0a90ed14e463698f2ea71f1854251538d8ce21bc29c5c55b0b014e261dd8f0f0b014e1e2058ea901c14e160138b3ea70704dc22c9174a7030ec41dc91310ed14c46034806b01fe08848b5528b8ab64c42334c6692515046e09e811aa6ff0fd49bec64b06294dee0b9845b09654de629a83d8a6ef04d4986c30126194dd605e81a0a6e71dcc0448fd4a6e345fc7294ef7882203a407182ed1ded4dbe0ee8508a6bb04049ae536da2fe39b29b5c5590afd4da6074802704094d9e20c8ceca6cb053c893536380063ae492451738832116409b9172a6c31dc43d98582a6bf14540bc535d88323c229adc73f22a94d6615282a904054d5e15582a501cd4d560019248a6a7000c82f5351854a0aa42f485fb0a4a080a119c9251a3d08ae119822b05bd4d3e17f8242a69b109c2ff534b82a204b29a4c0ef05bd4d1e0b4849ca68b3b743b887452687156c125906aa2b7106422c813722b54d0622c813d24951a1622c8684a67f156c0f4873b0b014cf615c83628d0b04dc24040c181de0304342533b88c6128299cc7b30b0112c60b9845b09611d463ab8750a66f02f40a88b3ea5bf11a496f5335829e4b0a999c301239d44a62319128a66313841ca81b2a65f09e405a837f053507ce0fd81f2a17f006485f532d854a0aa4102532b845e0adc0ff50c3809a430c33b5329928a251c29f8948a64f4b7c0b653259dc602620ccc05d03314c8e22c813b09054c8615c815b263f0e8c1b5531d87de165298dc05f20494c6613c80b4a62f01843f1818520494bf6313862925db01841ec4de59bca04e40a28df69bcb379409d8e6ea48b16649228596a59338740a28e2ea3fb102c2154f5381323d4c1dc513788b2115c6574ff384c619e42cc47c98cf24bf498a410b8a2601ee0eb817880ab01ec8dc827904ea1f8c02a808d00764bb47f98f79021644dc97a82358c4e0f6203dd1b904f21f8c9648055046a1f2403d83d707aa17c407c8eac8f9308d48dc827904ea1f8c9648055011a3de43e492f507b2189c29791fca62b098c94f531383ae4462841c14121054c4622d875295530ae455481ff01fe0ce2987c1ff23820a24059513188ae157489842b3845e0aca986c45b02e60462985c2a5054e0da2984c2ab054e04b2079c0f301de2cfa983ce0b02763712923c04703fe08141108027167e03a407f841500de40b4923528789e6118c05e8ec3250d4c1620c8f56a60705bc34384b2a6030c5c1c180b2a513118c944513982a244e297fc0bd02a2011c15c80e8a16311b485852fd87de127a944c08d124a054c94441818302412c81752fb8c5a114a159c2b303fd4be630c8f32a5ef178c2f9852aa11b220c84652f58c5203e416f52f386c6047c1b552f18cde46d2977c29905360bc411b502387ee408a8fec055011a08b403d91fca5db04147f952538b8e1a244ac4179806e05e22a6c1490a991d76126875c9f0704f47c1524f84b2494a837c13720dd1c7609b871c86971fcc1a54eb584e23ad27adc13b1eb50cc61fc924e863f0cc418f518b84ae462a82fc13720bd4bae0188fec8f8f189c3e3526d826e49b242cc13110b1427e779909e87cf004c1f34fa584b23e928eac03b23a94b9e2ee900ca0ff00dc83f44fb805e41fa1d9c3b309f54576283915ca58b0dfc962525f807a497a30fc3750c3d1f661ba87d8a02340441dd52bd86ae4af2208c62908214b8e2ed8594a5c3)) (q (ReplayFast.packedGroup 6 0x22ba060c8f5014a0304198824501e61f14a43803501261c2478587c5049a407e0278fed1c350cc612280c1014a23d407987c50f9a0cc466fccdf027e05147164cdf9c36050473647cd998204fc66d43318f8a23d49db8131014a03041228035049a013c70d8de32252118c49283850f9a39cc0d2833121fe03bc11090ab0e2503ce3e28035076203cc66f90e701263d542858709082a3c2ca11936699bf0ae402387c5006a04c466f94250df61dac7efc3bb0772142c20a936899bf33040a08cec81e70ae43e28035076a05a4a1a94210ee60884117870f01122d240498cc1026632c449280f3076523d60528047048a0ed447a810704624fdc7ef9439010e142c15e90e70a4a04c42f6901f206e516a47ac2450182029433388f519be091433387c5049a3fee7e78e6c99bf1f1466f8ced028a336a66fc0470f8a09340278035076a39b49b6813b0ed21dcc6f18ebb0112466c81c8e7301fe0fe4884854c91eb030405282450cce1f14a43815d048a199c3e28035009e23d428583bb0ed613cc952901b07f6093473b48f5848a4cac27991bd254a177431a824d0b8239dc038855d0c5a09c447b85b305165032333c3b502b60e8c99082b90cce50849f683610452190c47a8047076a3fec01380bf040a1844292867b085617b427a940519be03927fdc0e101d2184c215867b0bde13d4a028cdf9e2e0e240e748f582b60e8c15c836127da1f1401a94350ee60224a128bb309e6073c1f483851e2d0296052824911e930de01a90ea814b09243e280c1014a337c1d88c371eaa3fec20c8e529ff705a43f59444986f1f1461a8c37014a383c0608cdf007604c40a081331ca6376405e9129124a47541c2901707be472266fc249006a333c707804f1ff605040998e5319be3762554d3a1209d029606080a512461f1447a90b504a6336a47ac7c5049a390a052c92301821f1447a944b0746056c122803522fe1da43b98ebb0112029247ac0c10f8a23d467690b51ca523d60ad80c10f8a512c3e28035216a069e1d192a509e639741f481cf07f623d2060c7c5018236cc0d38d87288e0504873850b1552327c11892e129092aa63e280c11b660ec40d38d8702823d5420a90e70a1647b43848f0b288e09145549484834f1f140608db3048a51240d38c9f27ee3f7c28582b921ce05146d041a7a8921f140608db3048a52143e283b502b60ae4a108221248e00d41dd90e70ee604ec0448d79281e01ba060c2450f8a0ed4a2380c1290a05a433340c18f8a03048de87c5034e4aaca234667846250820d3c7c50baa17740d380c1a90a1f141da83b10182439c7aa8415286103060b48d87048a04cca238d79018250820d3c245290a05742798dc1034e0e8ca3c8667039e2964a06862d23562572a18c50b286203621a4c349025d523602d83df07a9522e10a821905bd460e382817123055136126944ca8a30934a285489852e520e163948290d7166498e886b093d244e47182911225521e1268cdaa90b09346d050658046005c074906501c5520e162827e8fcb0c040b8947f0fca04528d6d0db017e46b2a40c10702ba13cc81b81d2a8ff0f8c1f28fdca8fb098c2cc867521b5369622e815d1b4951ee0a081451afd4c9601a8145264a51daa3cc15b0746074aa3bc6571f5d51d62c583f4a8e71394769522784c6489aa38c3ef094151be1ef921311c60a3c2015037820e40dc8ec53d58aba4f523dec08f017a44a40a984630f7951b620c8db2a03f00ec083901ea8d700d4a34d11101251ef63de8924a8cf0feca32c10104e23dbaa31c3f91ee121ae098886aa8c33c541b54cdf924a118c0b78249009e00d40808fed1ee21bec1fc87070ed639642728cde9ff313947fc545f826637d2855c76b2155517621580e4a8b70ff40e954599c5a04ec6e751ada35246b2924c1712491515e1248e52a8ab0924707501f80fe407c14f40c18766030443f52f39e2a4bcaa29c77301123fb2a28c249198d513e1248e42a89b09246c652478a16491aa12c035284a08845a445978cf2165aa25c249199d3d467a88cbca8931f14a23c2491b2947a61fd845b02ee47a2922c6792489511601d805b07be49fc04092dd114a14bc068510f8076020c8878086a88750e414c829f06fa1ea4908544185be09dc14e9437870216f2855c3bb0772142c20a90aa84ef09dca1b53bd8462096c01a83b528424b8409893bc9dcf156c773543f82a240d2a1ec62d1e01101e2758406a7ab00d49ea543b874a0a7aa1cc2a5055207f2a1bc27b05bd03ce079810ca86b0eec1dc850b082a50c2a19c415224550c6023825b057205a49b44345855a0d12a17c419197950b611b8298a85708940f4541f84b6507aa14c2211fa9509e28183f49f7b011c9ac802100ba3ef2878c925225243c499d4fb7817a3eda9d4c2a52751509601a92e105723534285802707762cfc3b980ff011240e2a11c25b15511d9e3b3823ca843011c15c92e11a9a009c0ee8f1d01d1507e1d2836aa83b04c4096541b83ae473aa0cc10109c604cca0bc1b1282b3cfc04954138602473c0078114a8230e9414b540f81fe0ecaa06c6871fd61ac435b893ea12b052c0e5498ba12a46fc4c585e30d41502e2ac850d0b864042a04c46f07e94266898814521314e8e96793a2a80f44c49d1473d8e7a4c4aa02c3ad0bba0a6a817c149205d) (ReplayFast.packedGroup 6 0x273e2e68404862b0c54326937e8b03025c386870b0f663b848228580864b18bc31a85e5058e14da18fc325063e274c4e7831d13a1274e197832313a54afe02392bea92b2f542688bd8a92750344a145098aca14229add35b0e2540b6816907ea92302cc1c480b0a5ab19b42e54fdd8276024a3a3c04f25a91c9639287471fb94f961ee93e4a40b48146334ed580763b52a47c15b054e0a941d1826306c1520623482a705565202a24c2a9054a011c101414d829a5122a43c56323651d8e15382a50746096c1b046f78dee1d8aa36c2a7054a098ca3654858a7e152c46a5481830604baa3dc6a10dcd51be15381450272308c8948c0ea8970b0c16882a50556512a9d6c2a7054a23ee47d8907064e247a576c33306422bb279ac2571e694c2e15382ab27594c260b4930aa3030b3416882a70556049c8c09308a8db19bc1b1545f849a4f52a2dc16f25bd413e118904ea61719e49854c2d84920934616544f85c23d8e18d8f6306d924560ab944892130b0c168810c91fb1254a2448a3921223f418d8914913f0a9c15288a1113e0c6c451544b821a0382a24c4632611511e07182ed01d142661269098a88b436c3398598a87704049f5c22500dd4d2e9f58cd695872b0c69d5337817a0c349a5511b82864cda865c5c31ef90046099845b22360fdc0498011219550d612c8f7ea67b096c99e536b84b24daa8a1c5310a86450c1ec5431886a17d48cc54258a1615eaa11d08b0941504e2818536a81f14bc10053f7817a05b29f9c24720d54fb60998de8a2bb45741fa53cf8f520a7a9e3c24f1a4d4ef62ec93bca71b0e949c653bd8cda16629b6c2ff025d49c6123936c84cb099493853b7832a4b7a9d5c24926254e8605e934aa6e307ac1938eb6a6db0c0475b536988b204dc7f453678ca64fca0aac00f04850286130815501414cde32e8486a64343742cb5311a872097c9a8520b8066482a7e2c55d03ae3f12986c52f03c243141ec530789fe15b42f18526a50f18b45b447a38e4a1e8a940c55d25024c4a923c24b04a234da54ec50f153947b62878a2ca39309bc9894eb783ae3ada8d5c25904ae38f2884c24b03d143661279412a17b401408a50ab89ca068284ac68909ae40c283cc24b2815153e2e1854e97872f0c5e082dea09f00f4a1c501f848e2f32561c6891a8128b65618a2d0a862b1280dc5950b3215942954ffb8282517a7efc141260d3f460998df698e703bc86c4c7198e231cc16f4fb782fe42527a2c5e71e8926f62fe85f113793d4634489429e6b092461a47c982d21f22603c263180d3aae07c83d89cbb03bc0d04cdf825e04a40a58310986f17e429b4c078bb250ea39ec73d20fd301633c9336980312fc21a4a8f8bd63cd24f3c5e50ad9279612889e48fcb13ac76947cd82b61d7615c83608e97093465c4511a8f6360c09f8d9c88bf107c05f80e286830ae41a043459ea205040998cac8683011c7ef42ad8c2e10ac2fc852a814b02944f380f28543045408c800f07d609020d3c39509c606ca079c1a701e602947ab87c5068a0a849b387c519be00d47b481011f9e38b2150c34505423d5c3e29367008e00d404a87090eda0eec2858f0b1eae10543e2804f1ed24c4407f82ad1d560e4422f83411f9e37d21a0c0351ed203fc02780950e0a3ae475d870d0ebe1d1438387c512fe4f54180834128fe0e3c05393c702de17540e884ed1d39117e7fd8391872204e40a28df48723378c09d8e6c868b0a840238035012a1c343af8f57082a1f141c8845f19b633043e685111962054c05e9129267603a417f86510689144604a87051d723aec38687450fc9117e0238035012a1c243b683bb0a163c2c3828f57082a1f140278f6926223edc1568393203e117c0808dce88bf10544bf81011c661d74328912287274edc6f1813f1b9d0e467ab84150f8a00d48de815d09e636942ee849d0946118c22f84610cfa182430a80e501fe3aa47b48a8f11510a8601a80950e121db483f8f0b0e0e1f147218ccf186e383c1508fd11ca50a86027815d09e64a9480d83fb1cb9069e07980a50f8a00d46d081a7279e36ca0d3c1a70f8a03cc6d08c071806029401a94811b0e04fc04c870d0e0a1c243af8eb90eda0ee420a8da1180e300ca408d87027e0e4498683011b72448c97386511b820e541a141a78f8a02947ab946d0f8a069c0798da11b0e04fc8738511076a0364289850b014a00d404a87091e161c1475c870d0ebe3d5c20a8c9f05420e468788d78854304fc6008c05261a0c046dc91230ca21d741508343055a1d2c1c983910dee4c420d3c7c5193e03cc6d080a5006a069c6d981450ccf41e404c41a78f8a03cc6d080a5006a0ec49528dbf0aba069c6bc813901321c1438491330eda36e41dc84151b49069e0ae9286830305740c040f3814a069c9de904f034e096c079904f034e096c333504f834e02949de87c5014a069c12d8c9f006a02547ab8709082a3c2c3b693ab0775069e05289e7034d04b68c0812c93cf00eca3741a7814a1f1401a89e7034e02543848f0b0eda41fc6678c371c1d069e4f380a50f8a00d404a87090eda41fc667815b034e4dc24f3c0a50f8a00d41da8c9f1b2a036411290bd02f12796126944e9357137497d48f5935627942a189e6915f4bd4209489987f63dc2060c22f04520b7a052c0a525560302198c8990a7a)))) (q (q (q (ReplayFast.packedGroup 6 0x4896112810aa33f04c47ac5149844a44822c4c45d1fb210949a3912307ea184432085890cf93f4e09b8fd2a24b012428b83c4a127067c45c4aef82662bba72ec88d1cb92bbe4bf870524312bae0b981331e82486255bc24b20a12ac69e486fa942f2d2437d876b09f528463d9938a85d70bac95d486f8602374a432c2a505d60b7a430c37f03820692413c38b2125209619d832b15d5208e411886f10c212b44124823904621942548826941f283c5588a11095a2b02507cab7141e129c50b4ab7895212ac55b431d863a0cdc1978aeea23f03cc4f2824b1a69445e16382d90219021601f83dd00b60212888c687295d43fe35894aca03f092480f50f384b6489284ad2fd262d142628c8508a0e302f48a4506f827e51ba82bc3a528d940ee232911ea063176491341d98abe076273bc0f9297539b61fb90309ccb023c89242078546081a324c3ef0c91390e785876d20ae0eea70dc64507e9378e83892b101691c0637a87009b43137c8f94d4982e2336e26f841908b23f5c8ed93630f1528e631692968e6304c48ed40f3a0de43fc73692e700e21cc470d92a5237a39dc2e080f300c21e049188de30072157422d83f7212903ce9528e771cca336c6d080f31a92010c0b08e430a520a141478513044a09c451c47319cda41bc73290ff0e6203cc81d4731a0de399487f8cdb1cda4b9c03887e302de1cc43b987892076138c08081a91f26105431690f308a20e4c8958f3f9e7e472a398d0ff19b61f8c0b78e6d25ce01c4271810103521cc48888d4903624a241c951119e1a39b68378e6521fe336c01883b11cda45fc20c87690ede1dcc3c3870f011244446a480431c86056470d810109be3c24229842d2072368403091b91f620f6413a85371cee3bd428985f90bca44c4316842b007201c42758b42a2230ec405291a300c2386c7d892311cee44c401c50ffa556390c1ef927f20de399496e84030bba0c94294851300e218b459a50c58baa39d2837d06f1c360f6c626949d0bba01c4316891919b600fc0418584a0fb44448d1506f87b64f4403890538c5a4b1c496425d84ba461281dcf0d1a913fa61fc8ebb0ea6003487f4f5582760fec0b8903b0e0a4684000800320dd39ce8cd8ddc8a13077429985089cd700c4785876d20fa2d22731c5f90a4d38663298e189c83255478288d69c3313744a04de18b723c0c7e34d9f8ca624ba6a3c015297a0f0a621c4f523ed22be1ed80ea84cb3bf483d4039807239cc45782651a8d22be6218e63115e39ac7aa92e51c3133663868c458e8a433a01cc0391cc6310e7aa88af07570f6c62684010bba13da01cc0391c82010c3e28d46807322bc7358f551c3200e46a3814104ae00cc04c87090eda0eac8298e62875737842ee8c4c807337842ee8039189a398a01cc3ab19b200e412581d726be217e1109212875700dc6f085dd04963d5470c8c4518864d1476e826f0ee2217c7f483ab073a367c05a80b301ee445a7f4c8af293639aa6f0c8af1cd601c4329856f0d02078c2ad824b218a22bc73586531eaa38648cb8de1026e11647f487930f6617242bf50c584da23ba7aacf5502b2351a7aacf5500aa33644578e6b218a398c3e2841922fe39cc3b78ed31dc2133c3f1817f233e3782862d0c51ea94b1e779860d1f91473632985c912ad3d567aa8e63009222bc73583db247231249e8860d1ce601c434086530c5a256a7aacd9f115e39ac1da80350f8a106473985db1da6133c27a80711f2618b43b787730f0e1c3c044845301fe248c66c90b51f162d248e68e41048a08846f0804727de0a7a457c8af1c3205646a392c71eaa398a963c8af1c3243a627990c387b610027aac8af1c3213cc3e28ed31ce522be78688af1a8d26762ed80a4915f22bc6cf87bd1bc205c40d4819f026639147318035239643a43848e7321ce3c2c2898e41008e43ac66c805b07be20844ce83d5082200a42a98ed70b9a12341ff48af915e391473148af988a310c4578cd907be4b1a457c7bd1bc204cc8e587090eda3c2c01a83b1188a310c87484fb21ce3d547398e410a1610542ed825f2656430c8dc91a9288a4cbc0588275017e22baa61c3e10801530601682511ed14f4e12893d2a97f18b403854bd87a62d0484554bb897e422a441c2a505d6220aa5cc8eb11de15d447454b7820e056c0e554b58c5a172459c54b3828a482a790c4490aa92e3678e86170bf210aa5c5cb8b171a3c824afd4af12bd2e365c58b8ca95f52cc7908b8b295d52ce35686b50d4e2c82a58c5f91d512e3635f8b8c97171b143588b8aa95f1ab43528b1e97171af45c554ad8d4a1abc58b54ab85a217f421a54a9a94a06b4a53c50f1a6d529628685131a79528e0b2826aa18b0f6c2d8d21500c20f5c20187e3016603e486285b0a92f118c0a9849c8b6b16d410d9412a27b420c0a0913d0f2a000499bc70f23414c9e2369336a30b16141ee805b230a525a8e1c53320cd1b8e01f86e30786185c27f8526a34b4c9c8e14f1f811e0fd24e8c45d1e3d059e272808b234a059c4e8408380b60f5c7348082a68f13949a354a1802a019484783c48eff1c943bf549f874a1bb2264c195099152762ea8c4ca93745fca29c031009e514aa4cc50b1f91172e33785caa92f16148338726a6ff1f8c20084bf24294116272845d0cf205a424f49d38cf2448a4e8d475093d) (ReplayFast.packedGroup 6 0x24dc4558477114d24de45a893708f22502108c9c3139a11dc4e0420d85da0a9416f8211041a2b7606b92848c8b08443224a69a38a0f62528c62d14a1299626b8f5094c713b48614a5787b6490a522c02d20f9254e2e3862d1711252e99b8794923f15cc1054919882a387a48bc4591fee4c8a464c4dd0ca64c8a3dbc6531f5d1d362b583f48e8310a44df47378a2608940bc4721809e49d2345c17528c5196e01890df1f1518263178ef30c121642175d1a302823f320fac1f505d5191610680288ac3191434c442f82d249121d5c55b24cd097626e91da84771174336918f093e10548cf41af876244c204ec0351f964ed2045c1590082451478c8f0d1dde465c04e8245026206bc12e87210476195432e83ab01161d34777824500860c040eb91cf0e821cdc3b6842f0ac2177414792130a1e236c67845619f52100c1ed865a885f0c040eb91cf0e821db421785610bba3134345474d8086395c6c885dd1f5231347288e470e47116c1fc83b124951a2e76e8e7c8cb73b7474145619d2a10bc72b408b80823bbc2af8405232e3c34020804302b2022c36e874c8abf0a148dc442f86024ddc0eb9005239d0eae12e81af0476197432a81590082451478c8f0d232e3bbc122809d02621c84021808b1bf217747d48df307561d346ba43ab8806441c1ef8cac8477056402091451e323c348cb8eef048a027409881af04ba1c8411d8df50cae380c2ee84031f5237ec1d58d79220e0f7c65843ab88ae01546589175189a37b211dc041228a3c348cb809d026206bc12e81591e323bbc1228721075608ea1f2c55d20d908ee1f28245011610bc11d816f02e2157c32b87e31b7223346e0455f8fc636ca217c1d7060209141f5845508b209043a083f50eda4df421785dd0baa0a141488e991d2e46e41ca8db304e22b72217cc4d20fe39fa11dc3e503ae0c0404581190e463ae43a2878b1d6e08ec120826f0aae10bc7488e9707ea17542de84b9080910be32b855f080a10bc2678e9d0902527420c8e848abf17742ea8ea2885f3ea466d8c4d1d190f960218e531cb2195c4668e5e8757097402091451e1a465c04e8131035e056478c8eef048a1c8402184a526ee3ae43c583e51ca6051c1d58e4a87cb13649bb871f0f323ae43c587230e8a116c0b9830103ae3adc11d824104de0f942ab855f0ac212c42598621085e1a1c32d92a11d2d196e32b865b028e1a2c3ed87b718de527462a472180861c847078dcf119238b432b8e390bba3ea4719891720921c8c75c87450f163adc0a38e37293a389248bc16f02ee1f8c6c34721808619747f38e0b1b9617747d4855b03ae0c04715824108b61d0c390811902de05dc3f18d8284bb06bc020809d0262465c7868f19228a010c0ac80f304ba381c70b8dc708b2194c03885dd1c2e10142678c4d1c2a00dc8ee425d8082451478c80f3035e027409891971e1a010c12e8ddf0ca601c42ee8fa9007231346ea91771bb9097612e89170082451478c80f3035e02740988eef048a465c786804302b2022c48c865300e217747d4840300720f7c0b98cdb19aa441c6cd874d80c21d3405849199cc238fc0eb8179044208949098cd684bb01048a28f1901e606bc7778f0d189a0f6c12e85dd00e2194c316891919ad245e02091451e3203cc021850b0a1a143c7588e3c921b143c703474d80c246e4a4882750e99240e2f18a44920314040f048ff8bf217cc23748db805e50aa466c5dd1f51232e1808dc8919303cc1808dce9127106491784868e9b4dd418a80288dbb46e413a80610fc609f4305c4bf09760f64a0983f48c073b7429c876f07d63e7a29cc03728050db622c93a4862b07842fc85f30a0e5022171c5f90bca10aa170c54114cd0abe15782e114ca14ec53442e18a92150c5b842af8a9614fc2a28a628427084c70785131c49084e286850f1c1106be8cb80411e1a3c648a2808b035e1a0479586a304260b8c18a86110c120db4487894905c20aba1b6c6090c2a240a157c36d06361d3415742e384263c3478c8041228a1a042ee86a3232e3cac04585390c16180c171854b1195180e795860b0c06152c464460b8d021a8c48682e31202180e30a83158c821a0a171c2e3062914e610982e31e1a3c6402091450d02177435191971e56010c1758539121a0c54480453980863c64175821305c63c3402091450d021a8c8cb8f2b0a8a295c48588ff062b180c7b142139e1a3c6402091450d021774777804304260a3448d8315123a151452b891684273c3478c8041228a1a042ee804304261a0446688d70dba23642a28a5711a5084e7868f190082451434085dd0426246c18a854b12390f4620883d100510c5634086db0809084e7868f190082451434085dd0dc210120d7c21312b601048a28043125e06bc4ab854512960f6c29441af8426256c8cb8f19011606bc18a8910842724bc02180411dde451430588db051e255c10989531e4e14e44a5421385f2084c1ef82368c17182c4a585470a7a255c4a985dd0baa0c92305c5290c16410496389530bba15044ab486f8bba18d20d7c0411dde0a4448f85dd013a465c78c8159125e0ff44a086c700e221bc18d81af120a034c449511390560c4405e846d1cc91cbe8b391128e4b1c943ca471d826e1c740b8800303621cbc8755297884210a486d5289a2ce46a2913c7ad0b05)) (q (ReplayFast.packedGroup 6 0x1a1c0f986450d461b7c1bc41f380e6036c2d284ab043a110417680c701a607ec21b829103e212a40f9464f8b4a01cc25580d305da031c0fd84a9086e0a440f881f701b6193c10e844103e704341d681f307e20f0c24e862d1e7601c44068852843b189c10e93a90736016c446464f92621b5c322c64f0cee19144d4854313bd19de58185431479193e5138543153d191619494be8b4b0bb421b85a50392016c08644138826193c2ff45a583920bb4039810d07fa1102255c4a900e610dc14881f103ee02dc06d82a50cee035c069820120ee076c265894d09560724372921107fa110444644ab9272242c35784ab0886278a255c291095601c419488e889570eb43d486df094612aa265c62507024ea221bc2b100e607dc14c80b703f248040f842b183e207dc14583dd0562152c2a1894e8563521446b41f183ee07c414583dd05620aba1eec37d0c4e086c9d442b183e20a2c0fb82ed054a0ac446c89550a822542158c62704ee3bd20f8c4a9121e07c415888ec866304b40ce42bd86fe0e6c9619002856308e447b4235839204320f8c1f7016e01cc0f881f905221fe411a8a4a83ef01cc11890ed00e607dc14980b705da0a941cd8ead265102de03984a901b60bb4152850b016e0a4c1468229056207241cd81bd03860eb47568865151e4e4c18786290bc20af429d854516b2110c5a842bda58641dc84a91bd189a3b4c33f85a5057a275c19f832916210ac605b8073046243b205bc50b00e6036c4dd80b684230f7408640b7856208442858073016e07c41488235855e0f3c56e40b780e6011c2858073056208d405b83fd0402076c1578627288502de039850b0402076c1588235042212a421b92c524220b5c1c0837d2886034c2858677016e42fc9d8820101b60a9483b812709960cc49c78644899714bc1e585cf0996169437086a9141e202c28680f31053347c09a8d2e901706b43f5c24f1a851b8626580a507261b841288a0e8dc300e409f8e228b4b132c25380390d52029474485a51bd51aa66a8850d1ac11916198900909390cc680183308b4b0c044db4437846a142c03984a901b60a943d48627055e034c2ec86df20ee128c2558645134e2f3c61f82e18f8a03ca15ec0f30a1a39846ee813b1a8508d6039839b0a164fa41488234856324b42a488ce846b19dc06b820103b64ea431482348423142c0398017004a034c108820104be0a44157862701a60fcc1f8807301b60bb415282bd27d24b0424e84a10dc2484433e82d30be6510429b407381b60bb415292f91e664a9c95e80d30bc201cc00e802507e21fe425082b105c2084415792c105160e6c10f8f1685c3036c95e807301a60fc4250829327d24b043f542b181b64af403980d307e2128417692f90ff20fcc79985e5254e0a941588293050e3ab4a1b8b628563034c06d821125820724414854910d2217442884370796218a108c8170a92202a039c2ed1e6617942f080d301ae4af495392f90952036c152821127521ea41c085a5048a01cc15885370a0a2b741e78a4b078e173c04d911f13ca52a417042b185621aa458489f716e62dd45bb83290d4a01c2354c9c312910ac64d38071056214f481e42b192a2152453686a514dd01ce17692a725f20a4c11b807300fa0ac459a8b310a7e2cca158c2b11255169617692a725f21694149828d046e01f4540407385da08dc039890c8b4b034c063837f024e0bb406b92bd254e4be42d286a914960f3c486c50515b91aa6148850515ba0f3c47145a587360abc148809b145a169432285db01e6143c4868d3502663752322c9cb0a76271a108c2ed1e66178406980c701ae4af495392f909520a941698645042e0abc148809b0422405c02f89a1134a1aa451649a5a23e269c17049a18bb60aba354c2af052203fc2d289a08423035c06982ed25f24a9c06382a501b612a495e8f330bc2191410b82af0522026c16985e3134a1aa410885a593ae14ec2a485a493af2b4c4e5832d1519084614580ff042206f48ec80b7134326842ed80f293ab28ac2a48abc9343143c69a8cc71ece3632108c29124221b942ec84a301e6143c4868e3f1a6a050410846a9934e447c2e786a90bb24842354c0ff03924ecc1d680710d3627543548a750a9214f45c246a980e2268431689630d5229da4d0c53d03ca268471f49d58c5a280429e89b4936f27544ec86af13b5269e4db832b067e269c2a489d8936f275c19489b70a9228124ebcb0d0a7a28fa4d2c2af052226940e483ad145a275c170c2e1067e0ca458549d7945a0abc038911f0b9e1a6c4e689c3128927365c08b7f0d522d724e1c54311a52696157829124221b942ec84a3021a015409689a5223e23a2096c12d024d269668d82e193fa275c19589c4842f085c4d242af855e29ac5bc82e116e5269610e8adc8c07050c12a865d0c0524ce23e847b1265268623e847b168916964d88a2f067e29b21bcc9a51256150c4f08ae3167a2c9c5968aa3167611ec1bc85a50c0a26824d2c8d911aa28dc52489a914a629545138a4706f2169423c860113430cfc3d044a981a612a24cfc4ab00722f6c6328c69095b096432e8580895712ac5e38bd702862f3a255c4ab188204fc61244ab8282051460e44a986f6444a253c4a7095227a425689f4895312ac25489ea894f26844cf84a71349270620c8cd4914f) (ReplayFast.packedGroup 6 0x3c6c10482c101da2acc1fe8a9a83cb01cc1a98ad107fa2a920dec60508fa01cc1a98319037a0aec0f288f085771d6c3ea832d0d4a23c20dec4a900e60d4c0de88b683cb18e435291bb0f9e1f5c1bc8a1307fa282a03ac4a90392036c307807306a60d1c18c8a29155a2a2c173863903ca2abc352807508e20aec3ec813702763c6469942bb8eae1f6c30f84a509ed079606d8073068e0d4c54582a30c1e2ab430e84a90632132c78d81bd04122a9c5068373060e03b43a840758392036c039834706a62a2c31c860f155a18041aa831905da0cb43e78755060e043450680c7057612849308074825b036c307807306a611e40398319068e0d4c30780db095212ac2538605025a3c6c0de82d30d72152c51281e514110b4e302860f00f201cc1a9834706322a3455a82a30c7218842048a15060e1d643ad87610bbe1f5427c86610ade186415c841b076a14b20dec38109820c3c99381bc825b1814307807306a60d1c18c82d3151a2b5435383750f42168c2d0812c85a71ae416987cf0eaa1f5c2a58a35144a18dc1bc8307141112ae307807306a60d5c519854b15a5129e23e84799452152c556444186ea16843ec87dd0d9d0f1e1ee80b6872701f411a43798fb2187c08784a503790b4e30284a684230f0c29541df84923f7a088c4411a9d026e1c0830e80f3036c06b807306a60d5404d81df00f20f1c15c82d308f20d5c0888211072607241bc43939a5e34a428a8d2484230bb4039835506a611e403c82d30572035c1e3809b02220e4c0d482a5073208421c9cbdf179614545e9411180e60d5c1aa81df0726072406b8353013601e41e380c705a60d1c176810d00aa01d496184ab1a52344c20c89e31436044458244ab926a106468c8d07026e05c44d141df80f2077c4944215a58601d410a900a83bf01e406b83c700e60ae416981df08f20d4c1aa809b1ab6353c28a8d38894f0cb48dd86371521110e7fd9458886f0944a2a42d385da10dc0e4810d00f201cc1ab835506a60b4c22184370392077c23c8347018e0ae402a8075258622940a08fdf04ae5162221c8ef113611f447242d380f224a4039835706a601e4471844300f201cc1a982d311c510de307807306a6129c039835506ae0de421b44438af224ba21bc60f00f201cc1ab8927125e0b4c2bc844312910b4e0ef847900e60ae4a2b41e58c720c1c8fc832c80f3183c03c412d94fa0f74565407980e60d4c17681e500f208d4253407983ca01cc1a9835506ae01f425581e500f20b4c0ef847900e60d4c1aa834707460e6402a80c7057204b402a80a50b0a16947238e7f0a1e2712169c07306a60d5404d81df08f2356c15c8d391dbe16146a741e58952077c23c807306a60d541ab8541086e181c03e807905a6026c3228d5f1ab60e8c2bc8d2b0572138c69c81e514c119160ef847900e60ae4322825728ad19161288e528c0f01cc17683a302190b4e039835508f2150403e83a30732031c15c834700aa01d4096835705a624e4221c4431269169605284408a8301cc1a982ed046a01f41fe829907ba0aba21bc07306aa0d5c1bc4393872610da255c37907fa23ac476854b118912a61d28072894f239c476844311c912861bf80550339104e95b8d2485a7256c46c894905a615e40f28dd883bf031c0ef42bb80aa21820efc4a700e60d541ab81df09ca3aa4207942283bf12a425381df0c46189c15d807d07fa0aba15dc6230c4e100c1498a4c83bf129c06d807306aa0d5c0ef83810db213947e384a083bf01cc15d807306ae0d5406d84ab095251c41a382ed054a104c06b8399054a4ea480b81df005112ae1f884a08953129c0e490ec8827402420944a780e60d541ab80db094511ee16d931a88f301cc1a9835708ef176c2cc4441a7da388210ac05f04290de61bc88a685a722cc4878111117d085616982db042910f67158d59026637ca10ac08d042a02ca21bc9fd13c611dc4f6430786e60c1a196c32d0c0d0e7651a85491591087610e80f287270e4c23c847b169d0e4e5a1847d16bd0de60988933126d0cfe6568c870272335a198c24d200d06f60de837f034108661be8219275101d60de80748653093444d42b18562205a15ec06526f10ac64098443102908b62ee8404841b0bb49d4820d278a0a62100c13f027237220edc1db040108761c98828842f0fec2ac93d284230434116910e83f715747aa41f783ee3ff407941f78cae195473f40738c1e01ca0f9d2c1102107c615782011d9a14ba05bc0b703e226c429f89b283e3152c4ff40b7936a280c2a08a0080eb0dfc1984073886e176c06d84370956034c2d281f300ea08740f880b700e641dc17684a905620a440fb82a5042e1a0431681fb00e20af410893a90a8618a421e421d89461aec230849c842f0b6c16991011e590846108844315560cfc5a9421196ce0cb458341fb91ea110c4f78543135902de30c80d305da0a4425480db0c4e02dc1cd93a9042e0fc424e862d00e221dc406883910820ca440c40b789fa484416985370b9e02da03ac1f30956186421b82ed075a176403a84fd016f0844292407581a6169406d84370dbe128c36b85d9075a0e740f9807320ee0bb406382b103e207dc05b84a9021a015403a812d1e5a400c0ce93a911ea18a49c984a70886267a0f9c5a501a612a41588437052207c40fb80db0c9e))) (q (q (ReplayFast.packedGroup 6 0x17742ed85f70bd205ac33d816b0116176c06b8245042a0984149820901ae091415382a502d20d820b5c08b0bb6035c12282a7054a087c130829306c609440b542618bf617a415482a503fa07fc0258524843f022c06b821584a22f22106c2570f8a30ba0b5c24f179904b60188efb0e261c543b58f0b04d60eea06bc12d01ae17542fd85f70bd20b3416185db0bba17c463a869b1e9e46e41518289050a1494106816b0a7628b2106ca9f159a2b2c1fe86af157108262fb85e90bb6177433e41e58a624a02096c0d70abe035c2ea85f10ade17ec2f4812d05461492096c2c30bd217747a780d70baa17c402a82cf054a4c3c11b816b025a47b461d416b958a28c429e8aca825b035c02a82cf05860a949878237059a17dc2ea85dd0d360e7406b8055059e0b0c152930f046e17a42ee8f4f0baa17c4357812d149a0ff44ea412d858617a47a78a2c81af175410a80d681db1f4c7c540d782d6035c2ea85f70bd20b3416182a7054a176c2ee869b1e9e03b40f2804b041204b4285821f041a2e4c5dc8261050a0a4412d8ba10cfa19541388ae115b60c6c56f426184c2035a10fc2c30bd23d3c16685f70baa1a6c2f880d7177a2f9410f8261a8720a24149827114f629fc3588a7c843f035c1fd8be5059a17dc2ea869b0b8217a4142828f04b619f45e682710caa087c57485431475083607681e5025a142c06b82090ab217048c6420983ca0b0c2f485dd1e9e0b342fb85d50d36176c63a83db122624b4358893083cb176c0b581e5035a02945ee41e582d6035c2ac85c103ca3c4c5e890a317e507962ed816b174a02945c740ed8bb605ac10480ed035a079461a8c03216a2f72076c2c30baa17c42f485dd1e9e176c2fd852701da08262ed80490bd217ec293820587b60f120b5c5fb0bd205ac02183db0e92176c293416b8baa17ec2fb85e9059e0b3416185f102d62e942ed85dd0086149462b869b1e9e317c11b8c2f23da2934112829104c20ff433e82ba82d717ec2f4816b03c614ac2ed82cf058605ac0f18237006e17a42ee8f4f059a17dc2ea869b0be2035c2898a4d145a502c1fe829104c2079463a867d044a0aea0b5c5db02d6010c61a41e58bb62ec20b5c0d70b8215647898043173904b602581e5051e4cb206bc5d50b8217dc2f482cd0586176c2ee869b1e9e31e4096816b040a035c01e94c32621035e16682d1059e0b0c63885fb0bd2149c61c85850a1e035c62d42058baa04b402a85db0bf617a4147823124d6149c5f08585014a316a0b5c12d058617a416682d1059e17542ed8c710bf60ff40b5828f0462149c54e8c3882d717542ed85dd07fa04b463c82c30bd23d3c2f885fb0bee2934293904f0412096c1488c27188e19f4106412d8baa177463c82c30bd23d3c16685f70d360b4416785db18e217c42e085fb05520a945da816b07fa04b452685270a4a010c0258be103fa0f0c016825b05224824623856d0ab6211c32a83f51eee12240a28c66825b17542ed85dd02d60ff45da82cd0bee0b4416782c318e2170415382a505260a3c11b855b1e26316c096920906c62a1c623416b8baa2ed416182cd05a20b3c2ed8c710b820aa4152816b051e08dc021855b17c23c4c62d804b040a142c8c6416b8baa177463c82cd05a20b3c16185db18e2170415482a5055605ac1128c3900862f8401687c518b6012c0fe825b188e156c32a8f77028a4814837416b8baa177463c82c30bd23d3c16685f70d36176c0b58291145628d43578a3082d731e416685f70d360b4416782c318e217a452082bb0ca219f433d816b17c200b4169825b1872143c99f42d394561b1c51842bb948229d435586bd0d822db2158c4d523a10a8e1ed929084d714f45a4421f8ab216a45738ae50f721a9491342158be249fa0b2c1650605084615282ab1da903b6346894511d22524147854301d908361ca93ac841300f49a883e111a10796025935881db236446a853b11a5035e9b0862d0ca22732063c3fd131901f6482831b122101d628e872e80e7181c0838073057201d203cc0351eba0ef203ac0790c32036c06b80750a560f84108407580e60d1c1a9807905da0794145835501da031c06b80db00fa0a942f685f909fa140410a84a104120e0402d807306aa0d5c03a84a30c1e00a415888590fee3aa4411843c84130a949d49017043d079603a840480fb01f4149820880eb0bb403a82930726100a03ac20d07fa01cc06d80d7057201e40f280750c320f0c29584fd240d08e623493a083cb0794106c0790c3201cc1a9835705da0ae41048235041a0f84294420d8b2a0f8427f852a8413035c06d83c300e60ae403c861906a60d5c80d852883cb0ff446741bda8e24a7a076cc4b294614a203ac0ed00ea183c039834711ee08e4487412d80960f0a076c60f00e60d5c4ad81e5095207241ee80ed00ea183c0398355068e06f40968577063218946158c7704d62f9c099895d12a2110448741e58516183c4aa41bd8c1e1a9c096862512b904b61be828b0c1e01cc1a980d7018e1ff410640ed80e60d5430780ed05160f1a076c07306aa227403a807306aa0d1c11c88a080eb01cc1a98355113601cc1a9835711de183c039835311da01cc1a9834711be01d4096807306a6231431c82a30c3a181423e807306a60c6417381bd06e60c1c3ac875b0faa0cb435281e50996) (ReplayFast.packedGroup 6 0x77c6b682a71b9207c62909297212d077e0218d13005a097c1948dd10bb63bec38a8f0b169208840ef8dc9222a012c29081f083bf344c77d87130ed61c1c016832d1f16472c1dd81df06b3142c7f941f18c1e07c2196d45f1b8d0ca62ed832d127635b41948dc5293a372485a83558116344a194c0431a2643bc6e482a706aa0ca46e543558086344c8448519154218442b1825f0baa3044607931525aa40246e38dd3049a0fd484f862d106d0ca62ea8329065b483c652432988e235b401a80911822303c20c87c51f9e45fc7ab8dcf0262400c3b990b5048a02246e28aa11d9a40e415c866501fe495c05f8b3e854f097c2ed80911822303c02a8ca5265e0a9c13a827d1ba20cb46e583511b9a066416f90f31b8e400c0b6832886a30ec4a03432d981e097c2ed8c11054e09f46e8855d04de3b4c02a803528e640346e68dd3065a142c1dd87710b8e1efc811432d9822303ca2285990bce124c24b80471dee46b20efc2451a2600d48018dcb02620d040ef4313806a04ec22c91da85cf01241e4903b00e90b0e32e923685530bdc3e542a78166017414c932f01810a969bf85b081f70e249a440f581f603d2151c351062508562b087f30b29083607180e7057205b2104c3eb09a247c20c5c07b043e0d5406b91bd043e05ac03d8ba5005a082462b8c51031630f412c865d028a02643858ee1041a314ca408c13122e3da49188bf2841b087c03d8c51031630f40a2816b174a00b41048c5704b202643858ee10cba115c268848283170e8c10f807b02d62e94016820918ae085462984ed28f2056c07f8763039e08340c58f6917e508561d180d7094a085420242618ca248da10ac21f00f631441048c5701ae17dc2f482cd058613d47a78c5f061e19ec10a4209a91e01ec10f80d7041246f4628420980f6087c1048c1301162f4461e824d02d62e94016926318a6035c2fb82cd07ce42648038c5b04de158c7d68f94841301ec10f8c3d01162f4415382ab029a05246288127028a227c0e08ed280f70aa4045820900f62f7415192630062087c06b948f179a09848de8bd900620ec415382ab17aa525420c845722fe476c3b48131027a44c45e08be1024e06fc4e7426197b217a42fe82a504c210ac5ea949501ca106422b87308547082403d816b043e0b3c16682c305a20a9c08682a90062022c5ee8bc502020cb41518bd906b244a45e182e706022f34131930886b317a42fe82a508562f540728131229d0a8e10482d102d60b0c086808b00f62f741548bc502020cb410f85e90bfa0a941ac842b17aa03948bf84df0ede26043c384eb08a60a8c5f2435981ae39d2196c2cf059a0b0c16882a7054a0aac20a841901ce03945ea8017008e05a48948bc9179a407c5e1830112d20b9c22e947522450b9e16182cd05a20b3c5e18bc5054e06845ec817312c10aa6104816b01162e3a151c0d7130617dc2f486b90d8a261c4bb83590cfd082615480a5011a0a8c10442a981ae0aa400a804705ce0cb41c9839d237a0de21cec2a9002a0b9c1c98047002e05ac16182d1054a043407280d7080a17f410f85e908561054244839c875709142858078873b05ac06b82cf059a0b0c1fa85631eae09fc122942c872705ac10f85e9059a0b0c2fe82d1054a3b4c0588393021a039421588fd21550e4e06b85e90bfa0a948de81bf28b90cb617382a9008e00540b5821f0bd20b0c2fe82d1054a11c421580e501fe0434a47832d1da606fc058432d985a498c01a832d072605147b48bee872700d4333432d985a05ac5c98bad1742134420c83f9264a05141968fad17710de60b58ba917f242d461942e78552011c769801705ce0a8e36e82a285cf133c098803502d6087c06b85fb0bee17a416782c30c6608dc29582af0be2158c76b8ecd0b22115424682630ca219fc3f28fad246e0b9a154c16b01ae0b0c16882a9048a0de41c99357021a07142024393806a4efa1bcc16b043e035c2f482c30bfa0b4415282ab06f10aa60b5821f01ae17a416185fd05a20a9415582a906f30384074810d237a10aa154c16b05860b441549357021a071476942a9843e035c2f485fd0856125424c886a80f7022c3e285e9043e15bc2fd852500f605ac06b8b8f00623ba4286877301120aa41bc8bbd072639d41514393979a15bc2fb85e9054e0a945ea86830cba2b1c57c832316150de60278ed916922f241109448855317a410f856f0bf6149403d80d705860a9c15282a906c60e947a7943d17c90aa60b58b8f0a1a00c403d82a90ca2156c9c4824b257e2f2203dc245043e0de434683930f8a2f24112807a86f305ac1bc87c50062096c1228bcd0ab63c4c28685c927122f9432e92e717a90e4e0b583798f8a2e3a1bac24f03ae14542ad8edd0a723b443b8832707550dce13882490e79042e124810a86ab022c5e8435387be3afa1a3c76b20fd0cb622b84810f161e543878099000e00cc3a9855d18710c1e75e874685cf2fe46118ba9220e318a10ac65304290b4e0278249214e3b6215dc02d27a50a8e16880611f6226f2135c62d02022242130c0d72379087e06b8c4c842b44445c58b228413035c202416ba41e035e06b85db011605ac104824b17b9082606b85db02d6078c79a416b811617a42ee85f70bb6035c12282a7054a05ac61a8bdd04c20a4c12680f306c60d840b4867a82d7)) (q (ReplayFast.packedGroup 6 0x6600c910c925f159c8b2492b8ab615ea494c62d10a1244e18088309223093401c48cf919e333a487ccd100aa365a486d1bf2329242e28584c2920b052469048fd9b22015466548f7a3aa405a47ac26323c523c683981a491df466c68a48e584a24a4a471c55707e9235617f91ce91a30514a3b48cf80aa36521bcc03106f12316664850f19c9046e08d878a916714a459942a182e20c0409a82a0914f4e5c8bc48538a1a214a1bacd911b3a0dd46d348a5a4ca40ba10cce811caa0dd473741f78cba01c202bc1f71d0500860108057043207f20eac1d5269d140632e850111210b5e16e82d7033a3e22450c3951f4d227e38f873f054122763e09022912319747cb4877882a446a431c14f10c302f48388e648b9f173c1318665236d2176320846e90b304ec0ef44a185fe0c0489481de80e70b64039925e869311a41a484a0820b041482e485388320eda423c24720a1210628982530c4920e624283b690530bfc11c48258f5a5092411c3e726811cce3998eed0481206612288da8da70e0436991b48afb156c127857c902f11748d348158a421662409c6530d91204601680311a51203622c8644901705147624105820a01ca1adc35b257505de0bb83f9027643ea3fbc56507e91fae047846d1f850afe30b8fe2810b523493f85850e4e39a4794808481ef02f40209365025241c40d2855f01de03dc30d82bf01c11f762af8c7303491f6e0f690f08fb33f1c70d830e8a93251c2a4895487ab0f6c1ea94a107a51b860a086e08faf056c9534625806a44ba311c6230c4a1ba23eac6190a551f4e6a1865d1a9d1f3e695865d1a4d1d3e1f7874e8423084481b475b85a21d6a007c133001d0bce13192a2846b0bcc11a47a1866e20923acc38f0eb11e5622e9346898700d41dd440f881e130a3b1c3812721046e75c811a8ec300d4775405f80be3ef23adc2c927f11d668888b8a830304dc6a4414d829a06023abc14326611d560bb81de8ea312fc0d04615871a4b621a6c6150c860d3433e435786ae3b923a4d2470e911d361be94368d7718f435d47499aa6092472546d58daa09443f547318c1a2964073472f871a3cba372c13b1bb91b860ba90fa8dbf1c7c39f90d88dbb0c0415046d9805a3dba36bc02f1ee11b3e2ac850d2021045e20c8312801f003c0058eb91d76045a360c4670e991af6125933e8d73023c2318ed6878f158c1e342ab855643f2354c25f25c5126e24d80df093d1a96072939d01c1197e2eb865e822f05c408b42ab8556030c92b469ba1ea10d2346c45709a611fa33bc45708fd199e23392568a4b122c24b915285ef14ac12f8524841f0bdc1074661831601ec10f8c1e888b25ac22284491559132623484c88c9f09447f290188c8b48b43bc442b877e185c244840d881a10aa078c0f101de133231cc0f918010a8e86384b2823f047c1c282a283eb0d6c0fa463788ba127a313d10107b1187e70d8b368c3b008c00b80e0843716e410d85bc8c0300cc12980948bf7107c2138fc28bef175c2c945419cfe143c7234539806e132a21ec5410a710816098843d0bf632b40a28ca9040a32ac01a87c50bee0e8c65882631da6106414d84cf0c0219442ca83670ace4ab2303c41908fd1806381913708fd120633782b904ce0e9a107c20f01f510de1338598840b31342ed8049026210f42fd8cad028a32a41028ca7247210dc24045fd8c8219ea240c48107b63ffa240c3bf080110de2fd84f50901081665885c1087a17ec65682050ca632d42e88437196508160198cb104a201241028cb10b82142c8c445fb8bf6391465545fba37a17de2ed87c5196110f609881df068a04fc21e45df84ce4c8221ecca91c8a10f46554079882a01e221ecb99172e1f1465885db04c606f698a843d037912066588b99172e0e8c3e2825b27ae32ac3e684810c8610a433d45b18e8a506a2d2c6290c4e0f4a2d1cb6d16de1af458c45798b9e46da2bbc53326dd157e16482c5034915062a08a970d4a2a522a0c6b10d562b4a29ccad715321af456a41bd8cf206f2296c46b24ad020e1ef80828a4f156c125857c8a030fac2bd430588ae194c18244f98c823e6226ac2491d69132e28981e88987130c91e44ab88ae0fdc8ce44a9862e0d92253c5630b9a1822251c457280105867c691bd02c2005414280b2894311a409442a587b60a9224cc41525ad0cb62ac832c825b3bec38c87bf0e2a00b4027855d04e20fec0968e430b5112560a98463124a41c40d244378ab2462a01fc03f0105104e21b841289030ae4024801b01d24afc6a680bf0176410c060839906160d8208ec177241a116c08e4479817e11e223ed2fd17d911e602381690572107c07444418882281c35b89f288831ac436389f4887b0fbc87c912c8477139c11d441b8ba24032204d49103410f762e68c4c80cb019429a83d6878f17342de439d8ab6093c53c4393874a1ba21bcc225142d0d562b185cf26290ca612b8f8a83bf077c1aa42a78c5a43443b841df83be373c19485d51ba215641538dc50b82462a196c5c323150ca662681df1b9e37243e28354854f077c6e780431a260a9c6e885d50f8a31346e442a783be373c2ac80431a26170c9558ca50f8a37241ed8fff0a1609448c641df86aa458465281df1b8a09240eb8ecf0e6e37220efc1df255632920efc0431a26097c2ed8c11181e) (q (ReplayFast.packedGroup 6 0x25d60b18de692e325c44bc831b12e928ae9ad80a894531b045058576944f04d40b891930dbe1c4a512c171220a44ea14bc0c1052d1d9e3a28f0b0ecd286e3a48f8a942f073c3e581d2918f00bc463434ba1220d2c3378366937f1d543a34725826e116412787248aef26fc82184290aee411a1f3c13b08b20f9a3bfc7070e3e4d548d043e78aba093418083e70efd247e48f8a02873b0e7464549af935e06c250ad4832915275e3aa89d694273aec138929d2261283e2d287f093f7192c4fd4981820234ba3fbc36105da074a3f8c51d13010c46188864b0fe1038e0719447222e1f2a173c92f05ce1fdc8234a0d884210d213ac06123721f8c13a818f2619282e210903a94133c8c7a641f78ca607da4c0d0dd1301281e831911a90170964405401b80364afa392c7251121218e2348862940b0ea49114a0388ae3fa2392c3010e4928061d2875c9047093c41149ff8066336485d49fd88ae3e124fdc64d07e927564ea943e890b197428a9163090a1dc41f59338890b12148b1422b88d2469203fc03d045601fa4fbcf0f0a4d103630d840d01c527d615e8411209527ce3328594910f29643b28f051de6221a4f8c62d0a1e2de24f7c681264e19ea190c6ed0de22e0c30783208307116441c414b8306052c0e749eb8832168a4f4cf9313c706bc3b446e58dca398409c8de88dcb05143724381870251ea4f0c031118d277e2e1924e840334a41008e1493bb36046cd81351ae523c6478892493b7487c3828fa493b304c41a049d7992605cc648415788c6055c49289d5a0e24a541d948f188c6023c023815320e223c2373c4192279152e93290710a950e0637883810dcd27361fc86e1805a1b82452d0711149271e3c987b307392716208938701d1202e0a2925b101525b62f38e6292bb04047b3495187ea16d41ec481588ae1b422bbcfc10aed14862878e488847097c40a441d843e097c2118521083a436a01fc585007e1c9a49bce111caa050469f4921859e423236ec24d0db924760a889f08d334ddc80292708c8f1da426145618ac21a6432383f49237142c24b8598920f04fc7f848fb848a06f247cc26303792276285865a8f8306bc7c8471b8aba09c444e884683cf3bcc57e8a7303ce2df2183c3071f151b1634485c70aba09c486787c10b55180632b86c4895f180477188d0888f483438d91e888731b2421c84ae888b111422348d3a4ae16423ffc24d0cb51fc64708f1f10551ac63f886b112aa1abc4ac47f1928624fc356893c8b7b4df42de46b5812225422bec9150af906f698481bc8c5324dc964447b9de61ad215fc629057d0b3e167847a841b011c10641bd82d206f2327c55b0c9d00fe1df803e88f70b6423d43e587f60f923f7c08f21620fd200cc0cb00311b160a292368d572b0454986ab157d111e223896c8d871b0c6d48e2302e237aa361c7551b0205cc6b9411789ba045a34bc433244113361c486970999199e23286668d6b1d9478281fe8d673faca0694930d8e2572358c6c30d662572193c7f10fde0c9c3ff438d871a1ac436286b512b91ac64aa86b112b11cce03e807086470c8c399432186422bfc5798327163d16f652d92a910550cbe2a4832e8b4700d47a94027804e49422a5c047011e02f4825902e8a93168c87f8b6b0d562c52197c33700e10c8e1978323242d0cbe47c832f120d0e3648d891d0d5a2482199c8d30a92152c2a3894886432bb457d831b161d01f647d807d06420ccc47c4389871a0e242de454580e227142a28d5e938b051409c8df88f4300b44e14545827a348a19dc5450676152c9d7433b9406151c4fd431d863a2a1c3d08af506462c0219bc9c5066e2bdc1978b16866f0cec19b8af0938b2a1455f833315250c761c7831d150d20e620c88389387013c1fc8b490e231c4405448e18c9a0c4246fca5b25520c4246ec04125191d5e1c691b48e67237446f831b11c1132e01b81d709960c0439943438cae1d5c1ca816f26da0d0a4ded103234126de3bd842d095d26d613192288dc3013c37049b3809e3b62204c409016126c601b9172934f1c2c7708fa30e0a1dec0a0817507f2269c84149af8e5a1cac38f8ebb23e926a601d89a8862b009418a49ad980e3c9c37449a98a0a21ea4d3d12b05610e7e131839f0535261602382b902b6040c4c249a584f60e6c14d49a3828a482c7719068934300d4198499f8a2618924c3d14701311d560ba8754922f04ec48b4983805a05da4b4cfdd2342077a368c1411b411a5697b88ff08de179c295468f8d2a1a3c27b467f811e07ce0b681f28c7b18f4368867e90f7023c43d426984d225a24c0c08f22820fd246cc62d1579017e0ee8047011a017c9d8820315ba032c06788a691af011c07393f7114d15164d989af0a8a26d2469c8d711a6151446c49778c26190433f492d8c5a24b493b895492d700c48b783ba92d31484766495b811e02f410f804b04b60ae44a293b10a36470221bc521086d2546102813b067d253e09d8204929b073c0e9820f0535109621290f0928f096ca104945a64e411c97f4937828204fc73744418882277249ac145027639cc01c44378cf210da499c427225915f623c92ff264e4d321bdc16f02e2249468e423382de05c4119436b8a1a15f21b4c67902d2099c15c836906d60dec18b430da0aa3472095c14b061a04aa20ec41d212d) (ReplayFast.packedGroup 6 0x280241ec59b046616cc95581a9191629ec6448c8502ea13641d887c9033e31f441e8c8f0bba13c450e47c9811e118c478915d225116ce1ed8fff00960f5491c851b08160f9621a82d90a6e2d02119ce4507f61f24027810107ca00c49758f710df60edc11943e58202013c1fd8d530ab2170c13885b301521a1c38a928f1e1605bc7f6806f000a088452183e4900f01ec5e847c9a556391427283fb191629ec642855904e20edc38987b9015616ac0b7889e876f14343d6876b076e4fc2367c75b05bd14e64af831d00e1132e0ba8898876f0edc328943286f701ac53a837b0d9e340c63d81010bb606a429c8e451a0e201c27887c91a0a1ef42ae84cb19fd201e6858d0318f608942cd8d110b8e18b434488071e4a2964538453998f608940178e451a0e01bc28986fb0e6a1dac29c83bd048e10544e98d0494db1a2c7b8889982e234721bdc89902021b3c1fd85db14da2a34017868b06f63dc2546cd3b13c2391469b4a6d8202013c1fd92d107b62a3401790eb1ee21be40b781711d7629b40544a8d809e0fec69b8997a1424baa44cc6cf1902226464481751722176c75a8245048e06f4641489987f6176c272855d0f921ef46418c7d048e090609a82408d9f1b3c6818d0d18f600bc72290791a0d201e4038561132d07be2ee81ee8d9f391454586cf151600bc08090eb11321bec0b781710ed608cc76e89251a311b3e6458a7b0d9e3212545cc811a6e34f4543d4531dd129f66458edd190929ee2e18c8a94eb166c4944a1789ca18da494c03b291a49fc02d83df2426438c921872fa9622d8a367c0370d9d07961fd8d370e92354c93f82710b86079208ac1150155160e01790a121d50d1e53a84c6864313cc7b2872f0ec6073a035c06b0642022c695432180d6248c0ac8c870b3624a41a383211ab63b4c2ed825f09ea357c250c47b0527171c813406b85263c34680858318fe013c1fd8bc71c8a34a44088a170bb629ec692804704e2097c05481bd0e261c54693855d0e7e1dac78584a100d6090c110902894f7013c1fd8a86942f34a402783fb1a5e3ba44a4cef10ed1227e3438f9c8b073d8469483df2556312453e429382b2057427991df052639147698fb9237a4b9c6838d0d0b8221bc688850d0ab218b42c18a8b24ed13e62868a1685270fec73d815d09e6477c7228ed31f7246f4973886f113e252427c803125d21dac7748d690c5a1ff493b84d71ac20a4c6d291b309fe3c724a4c3fb09e652a4294894914f618b450b8d68913f46f42e08e451916323c642862d0a1a227c29489489517135c6854a87a1423b62190c1591a9e00c45ea85c30a1a3ba4a058771048a1ecc9f8865127ae351432a8d5f0bba0eb427a894d02920c821a3c1591a9e34e41128513150e356c76984f51abe171c3168555068e1e9a543cd391a9e00bc83c46cf84961b3a494c159189a0f5402483db0bba48e493485531abe4b1ca5e892907a12a1623d8a818b8e40aa53ecf0d1a4a00dc69785c308261b3a41ec3fb10790a4e7868bdf237a057427991df10de4b9c06b8ff905263daa50bc3b10ab229f4774489f87620fec0ae89231722322c647814d0ab2143463e8583191220f626b889e8b073fe47b584150ca248fc1db44f9a37a057427991df10de4b9c06b8f0d190a2f4c6ab804f0c5a2a047fc8f6b0b06142c149c271107a13e41148293142d13e647b901d004a13e241ec25b050a20f427c4a819aae166c6a8868909ae29e65b688690ac1160e9738f0d1aae354c5e991bd01ae1704279815d1ed619441388a790f5a160c12286d5074623dc3e681cf27ba0e140604a7f89ae47a253ec7710ed21ecc3a993f108aa4fd253dd4a90b82321469b8d531aae013c01782250c5a299c38082932469282614f8a09053529e62ac87b914f2408c6a84a7987f61c4c3dc80ad202a05bc34393b894ef4f948c24a758e5e1312108c15d042127de2e1850d13ee3b72380c2250a1e01b4380855494df3c8c4c5421184224082536c925148129ae0f08028929b0eb48ca93e31299041e60a810694c305444a34a5b828e358244fc45b113d29564298d588f6f1edc038410782d600ec0834a3591ee28d2521c6d511ef05a44a3463b85aa18ea0c3c13120e2400a083c3a3296e056c083818d11ee061a277c26d09dd19ae3358a42949b05c49dd490da82a06da2e9c5d3232923de00f88f68d9b1e94366473b8e76149a277c5d3075a1a44277890c8fa34a4c52687d094a74afc7348d4c949b00147604a4184e233fa4d6c04901aa0f0a46bc41511ad16fe3488fb50b7e0fbc1e59074934324d473045d986e6332a0cac1950fc50d2e131834b0cde17644d69030913f156486391e88cd3056c08482b523be39dc07244e798fe26840ef437f9dda2902120c30102e2227c38991930016002485e824085af117416b84e7102e3e6c2e98691086610c40ce866906fd0b8665c8ca91906325c577803882ab0b8464141158e261c7c39f81550229292e64487c519e5292609c8204948f321c3e28cec867f0cfc09d813d190529063d5852686ff0dfc3764a3f834203e490a418984f2062251ec301049e51fa19ccf0b067128ee22d91e08997089412384ca946f063418b4a35849e3412519d02d27d51c962ad8724946303e42044a2f844a4dca0edc22903b528b6018935c92f309240eb8ec12405)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b466647978bb6166c724865f12aa393a28ac80d014a209c26889230a2a1e5c0d68e8d19ca171c31682251c811e5e268855904ae143c2e192cd231a1ec467487970c5a1a2440945158a520fec2cd84f5075a177428a8a6f048a0a7413780ed19ca23142e18b5a904f3a142ac82570a1e170c8c6892319c520361fd80a51c96248c66492470eb309c407646cb901a268441385db0b36144c85a84c30ee21bd43d289f70cbe215c2e3862d0d12135c2aa86c90d960884328838f053a4ac4a4186350eb127de4918cea904f197c41349a18bb6166c728865f1cae25562e387118c5a1a244aa91c712b1041e93184ed101a1c4405292630e0600cc8cd84a50b8206b4927855904ae143c966918d0f6a1c3c04c813b1342041c4a749578bba1c0a388c3fb014a392c2ac85c3124633243888f7d02b638f2439c65313e2143c95a8b7a90af42d49078cf0904f0fec73e86c51d05203638d832d0f4f029473f471b9ca61f1472346459ef64d9a28ec51d08523f222cfc62d24ed167637788270de112ae5318ecf0955145627a83ad14de4652255c049054f0f6c5009238850f255495a8956839b198408a84ab039a176c931828712463b4c27a82a708920d442cd8d570b8e18b434482250a2a08545c48f0514e51456131871b1a85112664289e320fd0a9e6a88c891aca45fc2898225054d0cf61d884190a26157432242879d9e073608a84ab143a248c28a83fb0a521e9c6b08c8b1aa6115c268804f005e08941d8841922fe529432291db08fe1dc43b981310dea022403680ff101a073427a8d69113e171c3168b78839b322c1128d53294a45fc3b886f5101a00bc0278773011201b407f8131083214a4224947914ba2d0c0e68ec323be074c5ad80f321ae05f475682870b3a167c19e8ad8901b17042ee85550c5a35a23d3c3fb0ab2143c2e18551044a274c4fb8d511aae134427a85dd16b515466428c890762106442b4515a33613b4224c52907f614546458d531a3e013c017822507621064a5284591482191437d87a700da03fca3c80f3027a476c22485550b3a154228ac3fb0ab2143c2e18515009e00bc11289d3101a17744398b5b146a1bec3d38f2100d920366ab8d230762106440649d38b8618b44e94515990a0ec428a4a6d8ab20ec49d14a418ed628d453e917f1aa528d63b583fb0ab214548c3917f1a3114566428c7d083214544064a1d80920f6c91c926914030f1483384fd0d39274e77f9366854f171c153485788ae1912255c4ab24c634ec2ed920f190231341a88d36895734f442b855907f612ac69b88ef87621064286864490af116422b88ee895701242558415247112ae2ac859b189a0f6c1ea85dd24d210043e18d411a762b0c26788570ca612aa477c8ef1a750dee1fd837a932f00b410b48f184da4652108c21108e201ac4788e45214a04b470448f188e201ac4788e450b3624a41b98cba91e3166c4948cb6907b42d41968e24842313cc0ae847100d60fec72286f304221c448de802d014a4ba441e81ac8e2300b405292e91c961c1c04a91ab074651e40e780ff02de231a108c9231c8a08440528710842313cc108899d237908466648c310421231e0168f70916705bc4928754913f1d9430680e491331a2444a483d8e0e0ca238cd0a50e323302388cce5118a095c388471984ae143c388d2cd0f563bb48674701988a1dc22a1c2590131113e07a8434822b04546848233089e01ac13883fb115e353c9558c87009e1c44975444f822a356c22781151ab634240358d4f0a861bfe5438c868a874aac119444f822a170c2ac82331a120fec035859b00964aac643804f02020f5491c842d082a09c405487190e2a1efc78587850b5201bc2a1844e8467045469c8233022a176c684806b0dfe356490788c7190d1bfe1fd86ff1a9e00dc8b09465190d1bfe2ed859b0dae321c080804f1db21bfc1ed83d50f0e48cc1ff842d1abe133c228c62d08a11b5e1f08c4884670454684823300d51a766a383d686f709c47658ab6846734e41fd837b1ab205d41198c8702021b5a1bdcd5b0b8634e41198c87009e04040178ed90e021bec316876b1abe3b742ee84eb05ca353a119cd391ab6143c2e1823307be461445942339a72356c287859b0bba357c316927f07be4614192852916690456035837b0466097c2ed81150b361a7468582f51a220854542469d822a08cc2ed825f09ca1a74688847b09c6171c943469d977e2ef4336918f1266313a1c0c5d72019045608a82332556166c17a825f0bb60fec2cd85b30df2013c4cb8bd30d390bd612f85db09e219b49de8c4f0a3e159c1c08f270c660bd4a4446f99912166c10a847b098f2a0464741158466176c95584e508ba3e1c20e880704be0fec08a804f02021a7401892eb1ee21be40b781711d76131c054843308622904a2291350d351a7602783fb04e202a42ae87130e2a1cfc78590eb000a090c0de87bd1a860c0468c411588ba3e1c1fd855d04e206f43de8c8318fa05c4180813502290ede2b0869c846708cc1db8d0b1a1a15649558c7b0352166c2d98d0707623ba43b491330f9233fa1dbc2331a1a15649558c7b0202170c7228d07076e3c4c37d806f044228d2223c4e325f508ce11983fb0352166c2d9883d02021f2453680030062354468c84d9220e111c08e8131026a355c17f8d4304b6) (ReplayFast.packedGroup 6 0x2b422a845902de0c321f4cd511502355a1b4c081006e028c2cd85db06a2010c12f80590cbe1be21a8c1a901460564053403d807a028c0d4806b06a202440838081006e0da409686f30bb6097c2cd865f08f608545408cf086d302040d480a300d600f41a880370de604b4675405984be176c118925905320e6c86a805904fd0d4601b80810352028c0358091067a041c1a8825f0de6176c2cd865f101a3a0a1a8c1a9014601ac048833d010200dc3798e7c829b17ac1b4403d8352028c0358091007902060ac814d0906053435e808107d200dc64583511ac11af60a681a9014601ac241c0a301490fa605181a9029a1f1403584710ab2041c01b83fb11de115c52a850d0b861dc43d993670af6359432e83e9007105360ac814c82bf057c8f3414d8352028c19e814d006e3a146a9892319ca0cd473f802d009e05dc6f680bd011e0524083804718ae31640d6859b209607f420684050206042478b823509ea18d403b8e8d0d0215844af4335835a46f20a6c14d08e206a40518107066a0e8c12d83e902b64f5c15c87cd0037190c33d86130c22006a1f4c25b07d10cd619a814d0352028c19e8923006e120c26886bd132e33a466a88d11ef64daa35ec4f50bba170c49e44838ab2432c01c4335829a15640d480a3020e0cf401b83fb0b36354422b84d10b860cd412d83e91aae11ec32986890c5a1b243f0877710fa1fcc44043e98316056c10843358b8606a4051833d006e3544268845708e215641fd87d31a860cd46ab86810d1218b436487e10eee21b442a83fd10f10cd622b855909ea0eb42ee8b1310ce4b3c3d5878b0afe0cd4241414d8d7a028c0d4806b020e0cf4491814d04b61b1423d83e91d06170c26b892c87d30e8c01b83fb0b3613cc0b183e9039e03fc0b788c70e3233a2362d2e70bba50148ca8ce104de08843d0414d8d7a028c0d4806b0ab20cf4491872f029a33847308057005a170ca1a414d8352028c19e80370b3613cc0ae86d5029a1b1403887198d12135c3168a78829b05740d480a3020e0cf41fd87990e322e9c0a68ce914fe32aa397d2e7132e338238cc02d25d11b163d6870704b24dac7c58ce88d7b028c0d4806b067a248c01b899719c502060d480a3007b041c01e80370b360f7c02d948d24fe484c3978080806f056401b40db8a1e00bc11286bc806f028c0d486c5067a248c0c580db006d1c060a889d4890b0e843fb433f87f6284a07bc14f01ed043e087833e84ab095424246eb807a221a36ec1390db906362fa818c8dab296444f469d87b61a722f4c3ef1bc1153e2f4854e859f0b1c16742d585aa1d6a1a3c50b055d0d0e0a18342865f1bac19740f7811e03da02fc5ed00bd008600a802083fb0524452418d8bd61faa06dc71901b6466c93184ed031a07f415dd19b04b60e8c9eb815b0f9a190c51b81ce83fb0fec36a8758831b0fec6728cab129e170c13882511046335412d815b128e26e414489c881b70fec2cd87010ab2009c15d8ce0804f011c27691bd08ba490c973815d1b4a3e1c7b291df06420d1c947843307960f340c682df0182009c796828b050a074c06d81fc8e33498c0524701a4c61e9c0d68e748d8b0cf405386610bc21b12365c94922fd1b168cd86c4873b29ec1ce8c828d8b498c08a83fb0d8a0ec43658c8b1a3e45fc22c90a88d9704541fd855911de116463e850d0b86214c01890110ee2093c3d98d1727e219449eb46c5a4c613b408a8bd31aa634644118d430746056ca3c8947039e477c11487ca8bc30f7c934454f8bc2179c2f18740877b183477989ba86f309c436c433d814e166c53185b2842313d42ee894c825711b409540a7806e041c108833d014e0de41de8e09025a32da1bcd16106f114561ef805b1cf1029e1bc89ff0b36382c60c8e0d014e32dc027802d02ee077c024844f87b60f5491c83c50816283a1bcc379089e1454365444f86f2461438c43798b36382c2a78e0d010a0f6c1ea8cb70aa6013c016817703be0124047844f24710cf601b8107022a3494696845707f60de419e8d2886f334b40538c7f005e089413889c2814f166c0424037820e084401b8379014e1b141dec0330f2e1ec420c85130e020ef23d8d0a519751e5e71090b519791b2e41e80a519751b161088107006e0de405391610a2b084c28a80330b3602947128257259a1ed4387809902760f7c02d803b1ce2077a28ac0a51c41029e1fd8e0b1c1200d420c83b90ed21dcc75d870f0a9e458465b804f1f9e029c4b481310a29153e0528e0886f300dc08389ff06f114560b78f8e86f3306c60c804906f2176c1ed8a0b078a48cc03a8e130b8e213a1bcc03f196e012470785590b860f6c1e2850b0826463201bc107022a349428a8d29006e0de463f40379a52144c01b927f0a620f7c6948c490076484c69782210a9d1456692803f18fe089428a8d2f0bb61b1469985c70c5a0f6c5278f0516711b161ed92328a2b089428789d31a660f6c203c5dd080d00fe2cd803e895703d4506444f8816113a21cc439060907361ff884d165e19042c6867b0c260f02083c211039a12ac08386cb0a2a1b141b987968d8b1e5c01985db0b361ec4491865f0d8a26cc11291490df6270c0a2870704de3e2c47a824500e2203610a92528d8b0fec3628ce88f631e5c49190a519c51e5e3cb803508320ee43b481af1246)) (q (ReplayFast.packedGroup 6 0x12dc200406b99920cb4672402180b2008404880a3014e01ac01b807f04be176c09680a8820f439c8908221015b142ca0781fe815300b41fd8c211df609c438986d90e0e03fc0548e15076606f44b48e2080ff008402c802d014601ac01b80a5042e3892010c0590122028c053806b006e0fec2cd80ad04be176c01083b1006a4aac2ae827100fe32f420c83b90ed23aec3a9845508b2077c13883fb28be02ac89c8cb8820b0a6414f837d142901fe5cd81bd19721ef42734073808e08c408240218cc2308465d823105320a7c31d837d004209fc039807e81db093411e40ad80d6016404880a3014e00dc05292ab197501ae02c80910146029c4578e4500b2024405180a700d600b4330803707f60f6c2d28fff0a36265c7168efb04e21c4c0768707049a25a44a280f281530934076406b80b2024405180a70cc200dc035909d04be176c5cd81f080d7016404880a3014e00dc0358cc104e209441ed8fff0a164b343d587b51dda1c3c327406b80b2024405192ab014d016604580ad0526201c02c80a3022a176c035949b17a60fec08084df020e34641858d3704be0cdc027827101521c5478587130e7e023c8758005017a0fd42ab824305fe5074155433788d611b492b91a88557040488382ab28b63542185c05900d600bca3342938526426c0564293815a22bc05683fb00b2028c08a806b0202137c083821f009e01242c1859b089e3452035c08b0526028c0358059009e00dc1fd86cb1a510a4e056909b015a028c45780a6815b022c02c803707f6028c08a8293015a26046978bdf17ba137ca4d81071aa6347c047895b01e6050c88382ab1ac205bc2348a0b25be0fd41ed864b20863ffa056c05901460454185949b015a0fec08084df020e346401b8293009e019c2e18081111a09c419b80a914c20ce438a4337a936040426f81071a32350c0a19107055635440b7831125bd0c2e01b805901460454056855907f634a41d8917f08321dc43b487b30ea64b3c6968d2908e2170c28693f126ce11cc69985dd09d62d6c5c68b46815b0a4c051811500b2019c01b859b015a040426f830b04b6170c1ed83d50102154c77c8d4c861b256c1d982dd05960432185c059052602b41fd80a3022a040426f8107043e012c2cd83db247216cc1ea8fff082a146c15f830d017a43d4185864b25bd0c3668b85c3138e446a185c46902de065c15581311cc90b6e2348ea525bd02b610f8293009600dc2cd8bc7015a096c1ed92390b660f542a98fff08663534529851b057e03041eb839906160074320933c815b0a4c01b821f0096028c08a855908e2016402783fb0b361f3c69383db247216cc1ea8fff0a16146c15f93f108ce1eac75d8eed1f0609c412780ad03be08fc0b780bd26d90aae8828f5e85270fec02c80a3022a029c08084df020e526c2cd82930456354a149c3fb00b2028c08a80a70202137c083804f00ce166c115837b151508ae080804907b648e41ea83c5082a10842169067089a13f427f87891682022434d90eb005e3452083c13714490206447888907fa222a02cc081020e097c2ed8047061a0a4c02c80a30086045423883b5006e0fec2cd818118fa023c05e855d04e2412c11583b325fe2234171827f0a6e22140ff93fd0aa23c541a4422b811e02f4023904b0086097c5c884df083211c403d83b11906050c89f8c8921ea504c16a82ab1126121c28587930f1e4cac3a2876d0d9e0ee40cb8005269e08aa155c08f125e11a40218c83017a011c825825f0bb62e4432886570b32323c92b82ab09d61ea481d80df066d041e0408043061a0fec05181150526137c02c8419191615640838c7d076a29ec477850d10a615443b8876f0f663b849b385010af6323c64184750bba13ac48e4105853e0a641be948304fe0b6c082925e861b4aac04042938102010c01b92ab18fd07fe28583470c1e07fa119cd1d09d6348a040c08b00b20ed405180a704660204640907f03021dc463e87450892322487a855704e2075c42382431052320a040d161294a0ed4294803b014608cc20c84710b360f7c93f9213164a0b8c5b1405980b2010c04092ab1909020602c8043043e4aac5c880810bb6079612f81f08103016402192ab0aba028c08a803718fe137c5c8804707f6322c91c8415020e31f44ad8c8301020e7202cc08b00b232148b081e480b3028c04580a70092087c01f8c81172201642ed851d07b648e41e284210fe2449486e8c7d02e23ad412282470b2a19946414059991629ec2878058820f04dc0b890870d0902067bd911a80b30dfc55b403d89d6338a01bc1a901460c340488107007a02041fd825f00b2013c2ed803722fe1da43b98ebb01123b244798f80806f02042cd85db006e06a4051830d0122041c12f833d0cbe085423d8047031600f4238829307464f5c15c815b11ea4f343e6838d0cea1a94114838318c23c5a149c081007a06a4051830d01220cf408380590cbe00b401b85db04be11ec149859b042a0da4049833f0e090da60a28a8100e10d46840906885270a4c7444059810206a4051830d0122041c12f833d007a00dc2cd85db00b2197c23d821506a210644f4829319ed0d466748a8119c50c3601e8081006e06a4051859b06d2013c2ed83510086097c19e865f08f608541f483b122fe1da43b68ebb035e0fec2ae82710ef2) (ReplayFast.packedGroup 6 0x281a08fc0211ac63234390842d07a9025e44588ab12820b6c069811f1e2a228a007c0a3014a003c010809707be29dc96e8e8a812f04a404b800f1c8a08e46724129812e003c0108e4518ae31647458ded19ca0404016868b1d0a03de27280b988c6023c2fd9496812f003c07b800f0172003ca4e809681ef00f40108e8b1d2e1c9c1f084df082a44f474e892709d628e475140b98556339204bc02119f2291474b400f8f8a003a043c69109d6527a007c087001e00f62ea920e801f00f404381eb01ee04cc2ea8129017208e412880970e1a1c143a28eb9001e25fc150915519c6335413792d109ca096c2df8ce909c6172455d40b981ee05c40998091047202e46704129810e00f40f580f70266028c094823903f633248d8870d0e0a1ecc4bf8ce30a5223143fc82d70a4e1724674412982e204cc11c8cc919c200cc12b91b109be11643bf9237118a1c34382872d025103de07b8caa848310042e884f68173137c22c812d01fe09447ad80b923e503d602483db01e904a632986590e7204a207ac3c5078625b407a41eba93a021a0a6ca45195d03d630b85d507fe087c2d290671f8213f42dc869d097a0f4a043c03d0042021c6f780210472339c07a84df025a03fc1ef805b21c5021e0a692ab029a3d84393841507c2008405186e303d605c484981710802100c267824101fe438c043801d051e0fd425d8251116d09060b88133025a05ac12b8e5483d700846ed8df704ae1b443fa845507e905367228021029a07ac6fb8cef047304cc106c02d28d107ae47284df01221c14384870b1d723c2c77081b3025a492434280ff017302e420a820c8367008496d8cb2829b00840a6870b1dc21c2478581b309be07ac48c868483d7008465989b31bb506f60108cf51d2637f408084df025906ce0108e55136633ba0b5cf41012d00f601e92ab036600f40b592cb007602f404780a30baa06f40f58151047244a449284631cea0c2494a81a507ea186c22f82dd1f8108e6723854110be3dca0f5c529012246ac13688e90f7a15020dec0910a52175426f8141037a0544923889b116222b494985710aea1c1450188b50a420d3c11c41bd828202442ea91ab25261c143858ee104da11c429494b911ce23ac4748681123e13ac29041b38a2a00f207ac9291d0100f6047803d01ea06cc0de80f719c22e9c23187bd0afa15a41fa41bd807a03d40d98047017a023c048847109be050452281fb174e09442ad92930e1a1c14385875f14063e8c7708ce3037a05bc0cb8191036203fc1d9904b19aa0b7c88d82b711ad06f623480bd287e0b6c66a84eb068633a20d9c21f031b153c1ed8e1f031a1694210857681eb008407a80f719cd03d6010830d01ea03dc2128cee81eb008426f8141148a337412c84ad2526142c38589bb1dc221da01ec0f5007a06f40d98ce1199244a412b91b105fe16c4386403d81ea175426f8141037a14a45228cc9118a095c8d884ad0b021c143858cd50ca63b840a88ce913f227b448f803c837b087c02483db1c3e16941e284290842442c8e1869c8367013c0168fef0122286a07ac02101ee023c67383d500920f6c70f83c50aa6108498380f50d3505368d88cd123463952096c1710efe1cb4526412982823ae4019817124da003c0d9944f03d503de08094c081d70ca480089b2816f028c01bc8dd029e3c34a51830300d602f40a7804101ee10344469295006d01d61d8915e80d7528c431405980920f6c91c83d5189a154c2d283c5084203d406b8075211500de0a780bd0252238499a4021816e0a4c17580eb00d601640108037014604b4052899d04be51cc0518241037a055c0a642418f7a0244051945f05c104b61fd8ba70aba04b4672825f0bb606f466a87bd049a090465542318bb60d620ffc1570f7903ae72280b785d601ac1498059004200dc1fd859b014603ac0fd81ff016e2eac6708ced133a09c4a2f8cd704620d146569183239508c6023825f011e0cdc05e943f27420ecc380904b070a064443f810d04fe26d205bc1ff05260bac07581fb014600dc02c802100d60fec2cd814125ca2e9c672825f0bb615741388f550fa232ac126808f066e33541fa8565011e011c05e8701287e4bfc1d981512096064494c887f0a6e02da0fdc07b174903ae175806b05260164010803703fe03ac4578ced03f632c2075c30d07f6166c2d983db21ea03ac2ab8ced01e609c411842eb80b20bac010406b80b2008403582eb82020fec1bc42e78202137c17542d98122050408842ab814629143d3429380ce4aac03542439d664b32039c16b04be176c0394231849a1f4210bc13f1e82150a0ffc059025b0fec138821704a200140008a2a80d70164010806b025a07fc8b0823125ca1762118c9ff199107fe096806b00b200842ed916103fe0dcc5cf945f27aa23ec66341ff999213540b78171124a32aa0f8c597126610ba096c06b00b2024401b859b043e176c1ed83d50b4a3914024851d24720f1421090dd224a029c054869d086a0b6484740a980920f142d291670cfe0b9a053c26313e501fe271862d143d01ae02c8021006e0fec051859b014a01fc035803b1252016c1ef855321c621ec07f80a70f4e37b422184df02e211644d740a78ab20cb47238f551bad01fe2cd804907b60f5491c83c50842419c27e84ff07ae2d0400e843507ea))) (q (q (ReplayFast.packedGroup 6 0x5b444b42dd800e273c00382dd06aa13da16ec0a30002067c15080070b9a158c278866f0b9605342c882670d2a1fb41fa42d184ce4e12119cdf904664b946f842cd8b9a158c766835f0b210aae0108df71bde526c65942938bb63fca106c61109fa14aa0bac85d07e905360b88175099605346f941a585360a7c13d80c0816f52341e8927e80d7173404d828322f900de4af87328003001c0008037016e01ac0d240b7816e00de000808f000e016401b41a580920f6c70f85a507aa0f1421094ab0fe1047e010811f1ab9054e16882cd034a4c2a01bc001004200dc0a9820d1d0235545228ce6841b00840aa803504d248744ae86fb041a0914124876b026218a41a0893684d34b94677415580423574a4d8c8c808b008402281551d023a1c4e68ce682ab00840aa949b13c23a4a0aac02119ea1b9c6774153800e054c2728c050f79054e05181532302001c24a82dd029f118c04783f512661f6a022c021191a35544f08d62806f1454000c007014600dc18c800102aa01141348563011e0fd423690f70b9a02f40a788df0555055600080b7816e001a055c50b1d99000600083dd000d000601b80070ac6023c1fa845521ee02ac0a1800105ae0b8481981548083142c84440018286137c0ba910700020d4c1498c84800305d426f913d134e01048d0872b000244ac93a42939fae01043c540ab806e001c2b1808f07ea118c22a90f705ae02ac6758d591cfa04fca3540ab89b205d40208705015604fc88391cb19c102ae64389e11a9d01061fc85cd1d761dec05584b304de1a1c8be4037800e158c04783f508da43dc2e680a3017a0a4ca5180370082053c46f826905574cd41c487dc8527001c1ee8293000e158c04783f508c643dc15082ab0072273c27b85cb048a0b84982815485c33224a4d8d5085570a8414982ab07f20b8489e86e113810b86641949b1a850aae0038563011e0fd4235846d21ee028c17042a186a6001a149c00707ba001c2b1808f07ea118c87b82d7055633ac01c8d591cfa0a8414942ab800e158c04783f508c60b5c235846d21ee028c15582e182a2460416dc5630b9a2d5c179826328fa17a48db861122d10b5e8b080068557335c4f08e608543172c3378245113a47ea149c4f7139d04b626f812d07f244f421d84b084ff09fc09b81411a4109fe7e88d5c849738147508aef1d1d09060b881751bf907fe722807e82ab2914671400f88c6245405c800f01ed01fe62683db0481003e2728f86800f022c03f8007001e00840aa81ff0042359c27292e71ad61434271862d05250556010815503ff39146aa41558042358c4f08929191901fe0458007218a00f4003807f00f6003c05180b9033e0a8426585d502aa06d415541558542092c26581ff04fe0552155cc8f13c235920dac62d036907fe2ea84f103fd0a8664589e11ac109fe09a827f1912013c97586df0df509fe09a872282ab05544f08038849731f44f08d1c83ff05a41d28671271a127c376860f08c21a4c25440b9811e118c0a98925225241c40d2929505ba17ec05c80e5267613c41a641b58a1a17245118ef31441067640b8f9b01f206741c483f305ad04761278655271101fe045803d000e003c03f8e451aa501fe003800f014639144038c85009e040403f8d5109b205d41fc91071e0e1a2c0988717000600bc7d18d37036a0e3c0ff8d19144e04746a182ff04b61d7203fce45190a04045e980a309ca117407b8d1902e2092c4468697033a04347cd82fb00fe355a125ce4517a603dc68c84e50baa092c2de8d430602200c4b982d709c6355a125c45d09ca39145e981690f2a18dc213841f0ce23f0c6ab84e31009086628781818496236a003c00700f60ed4007802104fe06041508e971aba010c0b282188303022c007800700f609fc01082ab0302145469042ab800e003c03d82a085530fe44fe42a1807a09fe13f808b0dfe356a13fc08b2936322c13f8c8907f2115c2ad88ee84ff526c5c88c8b0832137c1da818110a631f43b7846905423b84640911b04fe0552150cc8b22c6180c12581d70ee205543a288d5274104a67bd914c800f003c00381290042022c6ae92cb1a9d04a6003800f004204a40458d532596359a094c007001e04a2149c93f1de624e2094c08b004204a401e8d5484e334dc29480971aad04a601092cb0b0a0f8420185dd1de635ac07ac6530c5a2cec42886410b19001e007800701ea022c6ad40f58116001c0078d53001e322c0808bdd0042359c26f871d1a3e04a46b09107028603d40794129811e2f7c5ee86c11d8e15a48238e1e800f003c09480070116353a003c08b000d025e2e48872800f04a40078807190a040404b8d5107f23c1c22b871322ae001c3454097990a04040278bd309be1c7468c827104fe350c3e981430526223415084eb012d0a866a18d570d02484452c862d072a2c82149c0810b92355c275888a84ff11a41d9943f14c2445c15442719a6e529c0178ed9044a07aa115cb8710ea17f2094c00f293a04a207ac0f50a9e096c02485d507b6387c2d283ff078a108427b851b0aee198c1d2868f07264cf4793864d1a9a00947e141eb8df61cd488441298042022c6ae8021191a04a401084df020201245f1923907aa1054216844d0f063e843428d2112b608aa094c049004232340808d4b09be48e41ea8415085a) (ReplayFast.packedGroup 6 0x1a406b807f0fea28a2034cc4d0075011628988188077022c0008045007601a46948cbb05a63822034c08700d200ec022800f000202ac20c8f930ee61c3c05b84191f261dcc3878563000242d4a598cb905e6098c03586510af102de01a85630baa32dc7c58969048a093404790f71d9a15e470383f5041a0bcc2f440ab8f2e382a043c06900760114000800f1a5631fc69281d70e6e158c12282470af2349c32882f3010d01a601d80450002028c05580691a5232ec0758e0880d301140008413014600ec05587c5000231fc9128d248077458400080a30156011403480010baa14a410987f907be49fc59985050b9238a4424803b016d01a600082130826028c0528d2503ae05e4110803b2425011600086610baa003c05192ab008a01a405585631542097c8448b570ca2142c05481df08b2035442482f32006038c41c8cbb1c46013c4c140e39a524e9463f40d588b20004043813b01aa32ec714802d09ba48da06ad3a500d502a60478337216501ae01a8419198a1374346831300d632fa043cd2918fe34cc20c881109ba1a3423f8d2d08b201ae87b81de80d30114955800f000238846958e2d197a00d45509089009e011c308850b0986196c8738773049a04c40448e1700d20ae407f86a4808b4aac05480010146003c2b780450baa0354694806b19763d9c7c580ff0e0a1c2c1d98ebb1dc2077c4df89171192388c32880871c51035612d80010146003c2b78045014a214c2868c7f0ee6013c408896b0112088403482b925c2353407f81dd1e3a3cf2054c0010146003c2b78045015234a40358e151976156c0a2865d005a3e2c8908f770e1a151c99c40a98ade02a205cc6530b9215ea055cd2f014a3892054c0a5278e15bc05288530a1a1f3c508877080d7094469440459c420294695400f9e1a3914000800f004201146618e271a6200b403584e508ba4f2437d8b490442028c85a8e11014a267412f8047208a02b43ff8e1c80d7003c00080211c6a0004007802100d63914713406b87f20084000800f1a620114661802d014622cc3a3830715121c4c38a824504421dac73584c31c22267402380ac808b003c4944041a2c2029201bc5d50809003e72290c5007a003c0008037008a077c1aa806b0152388c01c90b50272383402090e68153077c3aa845b137e1c4c38f876b0152080470a88cb023102a618384c3048a02aa035c66106aa17342b18b570146067c65d8cbf19721d545248841196e2a8412f85090e96207485740458002077c05180a51976388c3618e25005a0fe44ed8a891c2a088411288f71c1100de05181530d7202e2007ce45006e173473a8001007a31fc00781df006e34b43aa83f90146067c2b18811178a2f1c1aa8d27151208946928aa10a123cac7a590ae806f0004007803d18fe43140008d291a5e3ba43b48ebb137e34b2007c0a3000f023c23183f50ac6003c3de4001800e011484d8001006e0b5c06a8007008a012403580e901c6147401085db043e08e45db83db14160f1486e8517014e02a2074c0211bee2914659406b80423484646806b1ab9038e010827f0482047c0de9107196633bc3bf879902590356722804581160112035c10109be1c72022c001006e0b5c02282ab0042035401b80450002008413f82d702aa51ac1344045808a001c22e81670002011401b82d7000e4114010806b1bde03566aa823919cd01ae272802108ba01ac0b880d5279208e411d81330e5a33740d38cfc81ab05c40108c8d1a960404018921d1ee20c0409a86fb07c63f6a035c0211a422ac40d940458116001c000803700420904051819f008a01ac2eb80d480d71014022c001006e008412080a3033e01141fe88b8808b000401b80210482028c0cf80e300d60112071c021006e0004051819f048200ec1ef948d24fe154c41083d080d713c403587ed117a038c2b088c281c71ab435388bf256a230206ac06b09c622ea035c24b1ad500de00389cf000e0f740458037000e13ac2e6856300d6119c25b84a701c63b342c88263006e13ac272800120f60352071c007006e13ac2b185cd00d612e42dc84a70a6612dc233846507e213945ab80011d7e10ac1e780d501c619d410685ff008e3de2071c5cd04c646da06ac16d200622a2035c037000e139415085cd0ac6000476b806b1d9a164406a84eb09ca158c2e68b5701c63bf4131907a81ab0b340b6406b800e3b5c03586110b1e00dc27584a709ca0a842b185cd16ae0004074816d1e6e173c14f80f123fa03543f440f1a0760d7448492571e4903a60038ed700d6184401b84eb094e005c27284a50542158c2e68b570002512c0718efd23fa0ab483d84cd057a43cc15c82df0d4a03c43fe8f4902e218b411940e3802e512c011835d01d2038c4468357035501ae0038037054200042e691b709d6005c01184e50ac62d5c5508263055a05b4a2582e101c606aa01bc08b03fe001c4e782dd00020a84003814d09ee17342b180370b2242243398497092641948bd4037894e13dc051819f0b9a00dc24684971dae46dc55085bd003a4bdc035884500e20c9c174c61922b20bdc16485f9086a47fa01bc5cd0ac600dc0d582e18e9a0ebc90882e90c3900de25384f70b9a158c1fa917b08c212242f491b711be01ac29982f70c320394446830f006d05360518001033e0a84278814d2006)) (q (ReplayFast.packedGroup 6 0x1c243858f0b1dc2245c81c406d80460084000802d07f2134422b880b246e399c09883a32982406407f87052296072a031c3b10155015e01d80570042008c013848319ce00b47458651012e1704071403b8002248c03680230042018c6b38027000200ec6ae8d550bba35ac95a8f3b0c5a13742868b5c80db008401180011aaa018c6ae84191ace009c3288923191a013c018917f0ee21dbc3b987b30f0e022401d850d00da03fca3c86811a960eb408f890503a501b603689ab044235ac8ca8245271500ee27684f50075018e01180211ace009c3288021004600046aa80971cf61704646850d1dd21dc43d9892a804f018c07a80fd025a06b4010802301ae009c74085dd1c323a3a013c0210046000473d8ce723de37bc0758e4d004e4f5c74389db1ccd04b624180fd804600846b38d5501ea018c01180210bba35ac31680fd1aba106432984dd169618345b540fd8046008400083b10b8247bc73d8d21191a3ba43b887690f6603f46b1863702c60dac6a540fd87f24a2a07ac40500c70004276800100c60ff427a84f30046000401080a3124600ec0528e81035a367c74740e7976a32cc66881490a95018e00084f309da13d401180210146483c01d80a51d023a2c8e68e8e807735746aa8c8d1ace358c6b58419006203d2011c03b0b9a313401d80010046273c2e6856309ea1822011c03b0b9a0004381803b139e00ec2e68563000213cc27a812d0292056c0e280631d9a16447a2826502ea008c00b80e703ea0cca05dc5131a71018e000812d038e06ec0e2815b029200ec00ec4f509e617340c5806325ee0ab434a8f431dae46dc011801d002e0ba407340639d7e17342b18b570a3e097c550863d034a16e41e580bb00c603f2096c03b0002053404dc5cd0ac6026c766859105061b4c1e3409b839213d4279813d025a4bdc04d414d8076040c000413d8b9a011c28f86a5057207e48db8f431dfa4334320410389ea13cc2e685631246040c0e5813d1d9a16448448263029a18744bb80e4829b3ce41ad8f6d0c8104f627a812d0c2a1d5c55092f68207062c2e6856316ae040c08482770b760a6c14e853504be4792096c18b09ea13cc2e6856316ae0f1c10d85b904f63c5c299812d1dfa185c15685ff154203547a2412d914e1f5407241278b9a158c2dc8f0325e100ee00081590075047e22c813d2749046620c867681eb194c346408787d6021a078c62d09ae24fa074d3e70f2502de05b8b3a81c7156c1288f7e816f240c2c6403ba93a00ea04bd1bd0001015e73d80008077000403f80e3007602dc03285d5080a000427a84cf0baa015c0c58c5919ca3a1473f8e8d005a115c30080f301aa0b4c72540578baa000427a84cf01e218b42e4809701d603a4328865300ae4f5c38d409799c203d43068ef31e0a2964307809722d6332207acce10ca62e9c2e4862d031621d45c386810c8219ec06a861113e23322078c00103163a0c6308e8919d2115c075880b1c9e035403840e989ea0a1a071c0010baa1c0c01d8001254a353c2ea8d5301c63eb413840e39aa20fe400092a51a9e17545e98bd1008e03546a188231a32023c0a480bd13ea07f41f7846d081a101446f81bf024d03561d1825b130a069201dc0a3014a038c06a8d3d007600c402780010baa4a946ad94a50a5210648bf82250ee21da43b787730dea1dec770808900da03fc07484ed233651e468f80f309de116409e825d1ad103a620c80011ac2296c1fc84d108ae04c423f865101d235a436a862d0cae155407986bf07462c6a06ac00100fe038c01d8031294a14a41dd8773011203c42ea803107761da41d880d5055234ec04b8d6481ab000420c803107761dcc044804f09ea0eb406a8d3b044a01b407f81d328f204c412a803881ab10641dd876907620352078c001009e4a9476c8d3881c700ec07180010baa4a946ad870322fe1dbc77087690ef60ec40008d6114b60fe4268845709460824098865101d235a432b93d701e503a627a83ad0dda4c0c0e740e38076000403f80b70002062c018804f07621754774850d01c61dc43b48773048a1ecc37a808901d203c46af824f0b9218b46a293fb0aa903a62ea89a509ea0eb42e9940527c608841178229237e16dc036862701fe4bd40e840e387623ba428687710ed21ecc07180e901e30aa46b2855b017103a67738d5e81c73eb400040d589a2115c251847f0ae62d6a05bd2a5000100ee241803a81570824251403b80ca00ec64540878ca63eea03fc5d50e05019649180008077156c00092a5148e17541d888530ed2128c3818a4a801f056c8e940018042000401d8065001e01fc84d8d3080ff000401d802100fe330c0078065184e30a42ed81e505a63842007c021000200ec713800f011634c2007c001001e008401d8e2f00fe330c8bf8773011200c4027841900ca3e047ac9039044204c431480ff05a242d4708407fa2c201960458001004200ec71b8d310906389c0108001007634c40328cc300760004010804901d638441ed85b3078a142c2ad8251231a17042e483ff09d638ea032c021000200ec0078e2f0b0a0f8420185dd1de603d471d403b80ca0f7401d406b9232268a034d2771675019601d83db218200ec1ed85a500ca003c035896d00d2035c03f84011c3e10a43e383d307ae12dc00e8fc280d700ec1ed85a5001e) (ReplayFast.packedGroup 6 0x134422b84a508e20ed40e482c3008e03bc18480ff206a0fbc236846b081a3aa4a4682d10062181c32886570cba0b3415585d711a503fe0778309017a011c047904b08ae12940e482c301fe0d642af814322ea0b44a46840f20e24bd207fc0bd02fa42da077c0bd008e023c825841909a2115c25281c905860ecc15c80ff138a5234168803122fe181c3b786510f0e114c16d8f1501de0d941c2902f25290b6e993917f0ed2129481a846b035e0b4c31682cd05b608fc15c941e85b745fc3b887390392086416d82aa800704dc82f800323b507c68fb82cc825304a49ff41a784ce069c0f884790a3e43221bec08d23650dee019901280030004a264379800227721bac001119d0dce000890e86d7000423e436980024ae21aec0010a21036600080d884e70004139435b80022fda1acc0011a010d5e0008d7a86a7000464f434f800232821a6c0011b650d2e0008d74869300045fe417b800205ea1a3c0011b550d160008d8686870004684434180022fd219fc00117e50cf60008da2867300046b84329800235ca193c00119fd0c3e0008c90861b00046b7430b800235da184c0011a090c1e0008d9c8607000464d42ff8002325a17bc00117290bae0008d8e85d300046c642e18002325216ec00119250b660008d8a85af00046c042d38002343a168c00118f50b360008d10858700045df42bd800236da156c0011a0d0aae0008d0c8553000468542a7800236ea150c0011b850a6e0008d88853300046da42878002366a141c0011afd09ee0008d8284ef00046d74271800236b2134c001193109960008d8484c3000464e425d800236a212ac0011b61092e0008db8848700046de4241800236fa11fc0011a0508ee0008d94847300046be423380023662114c0011b21086e0008dc084270004651420d8002369a104c0011b2508060008b9283ff00045fd41fd80022faa0fcc001181107d60008bfe83bb00045f641d5800230320e7c00117f1072e0008bf0839300045de41bd8002302a0d9c00117d103f68d1870b1f4603f2070c01f002a03820b2c5910756165204ec2510139010624683f4807f00040028055007e369c0b280411a1101ce02a807282cb000402a804323d605941ba8db2800b000464d82cf011a166c03087e3000a33b4769808b190e06cc3058cea836700042528c9b000a33b42ed8ed300c252443f182cf17522eac2cd81b3049a092466b88fd21e6423497a84f707b2423c81841b38002326c0028ced18920f6c670803507ee12941d885db1da615748dc826f0fc601845d48bab0e7a23f412f8113195a44cc51d87050ed2335c4ec809882270b3c8eb900b031e13dc11793ce800b000464d855d237209bc0de8ceb07ee06cc3dc87bf0e0e1cfc9a188fd0086321c128823d047e001400982ff20261dd4098811308aa449c65641bd8002326c9bf83db19c21f140458c868367000464d91b904de053467885dd189a33843e29345190e010c47e41ab800236448c58d0882f305e41fa41a78bf2179428c85de834b19148a641798e9e13142338e1a804f1384329802682ef3c440b3416d8ea61ddc3ef87b902d9032e1b1836701ba032c01441758f161eac9b38499060905c62e28710829b15640a6416d8b4e14ec36441678a1a4fc2071c3db0092038c892415588ae3eaa0a9c2630bb64b4c7a6812c829b1714811413d8f6e00e2096c5db11e9047e2859366822300cc088411d828a0b0a088c2570a1e090c04c41079a9a075499e410588aa098498e410387624a6c8bf40fd89be1bf207ac55d227d03ae030923123721f8c47f840f14d1039e20c89a281c710841e140a39da6026e04d8102813f024408882d910b1025e0a088588113050c19d4065947a208a031c4e10b922caa02bc61113dd013e766820d0af1011612f8336804300841dc402796523cec59740238ab60472010c791229900060138ecf004600840318c5b18ba01940228057005a013c01380010146498c74381771bde023c0a480891c9a498c74385db0cbe3a3c36a8561095e0e341d18e66811302f40a4808f0bb6097c023833703fa4994114810480c7015c022802d00ca45fc3b98089169208843b48ebb260a09147e78145004e00042ed926325a600e48268298808b008c0008021012e019402b917f0ede3b843b487710e720ec40138023000200842ed9263013e05646b18d3f08ae500403185570ca201142ca409f804e000493183b10046008404f8d6308ae500403185570ca21aa2032c0270046000401080650de63a02032c0e300ca015c01380230002008485a86f31ca9038e000802724c6176c02b80650046008412f86f31d02197c74d821508f60e343588047039207041d181070a9a379204bc1591aa901960138023000200840ac86f31ab9015e011802100ae01946738cd1012e33bc20c8023000205640108c8d006a009c2ed926319ea134422b89a319ba098c1d1815b25a60d2c10a8f0519fa181c055c65112bd025e00086f3004d015e011800102b200840328c8d19ce2edc5da81e3004e176c931825f0de633d467784d108320c4c659833701cd009e000805714c6009a036c04907b6387c1ea85530955015e0118027007701242d982a6804f009c0ac8000804f00ec03280210046009c02b848319ce3a047458651005a008c000802100da3a1c8cd8def1fba)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c32985c90c5a18bc115408792760b72034c2dd00d23b4c2678ecf19761064189819503bd01a623882dd198203dc66286530172171404d8087022232dc3e28cbb077a137431680c50a4601a207fc94312620ff44ac407381ee33042eb87c100e503de46680b9997e115c2ac82dd017233142e2868909a603be0308e6c81731774043409b82623fd404b40878f8a01ce20183db197501be2ea829c80c709c406c92cc80b743a41434057a1d209c2025d1af0d420e2c05a402f807e33ba013c4d909c6090a001c00305a601bc1558027055a170c1ed802f06b24f44043402f80ae0c9c01382ad005e0f6c7ff804b2472000c2d982d300de0aac285841500b60d0c09b81a5080e0b3202bc02f0006009c15683d50392012c91c83db1ffe146c15f85b308ce016c03782ab06860b0c047894523361454320830910c20d64168865d135a04044be402780de0aac00182d30ab2016c1a1802f0a1a106442987710ede1ecc77080b902ce4ed416686510cba0914184802705520ae41d3835909be1a1419384690a2a05441d994612069009e03782ab00b60d0c00182d30043278c429400380060ab4965807306b2009c01082d1005e000c15684eb0552133c02d83430392246402b818d064d015e342878d1fa5000e02d8343004e008420c84eb0552115c267807306b201bc155802f10a61dbc0018ee1064e051c09880ee8043008403182ad00de0aac02d8343059a194c01384cf00e60d64286862d112604c409b86d5064e2cd402b8b3a8043018c15682cd004e01bc155805b005e0ff404d82e300421bac78e943c8043009c037809b00c6016c1568efd24120d0c20c807309ee133c15582cd0ca60d641fe802f05a200c4080917f08fe00843b7845508b204c43c38327206a218422984c103220ecc315823512bd026e02d834300c60ab420c802700de0aac166865307fa026c5aa80f70c2214345a640f790b617f45aa409b80de0aac2e482cc80c701bc155805b06860b343298027099e00bc02585c9077a18b4062852300c60f0c1fe822a80c70b34013805b005e01bc15585c90686194c26783bd0c5a175404d402780de009c156806323ee0aac02d8343059a194c039835909c20732031c02f004e0ab4039835900b60d0c26f84050ba20b341de859e804f018c16883df00de0aac28683b5004d018e018807306b2016c1a1806f05563ba43b787871dc2137c20c81012236114c4d583090c560b342e883a50de21bbc328869101ed009e039835900de0aac02d834303e2018c351802681ef0464154408780b60d0c03782ab059a03dc156850d10a610643b8876f0f663b8404380b881ef0b34316805b0686137403782ab0ca600bc1de80c50a4608ac034c0690bfa21441fe8868818b26ec7ff809b07fa21a40628b6a813721d45b48b870c824822039c06f0556016c1a1802f0baa01cc7d682cd0ca61724316809b055a0ef44dd8875170e031630985fc813718b42e4850d08323c043068b4c80e7175403782ab00b60d0c7d682cd1de6194c2e4862d10ea2e1c30885fc80df00bc0e482c300de0b4c2e68aa104be422487780a900e6498c76980d50136071c0e281bb003901ce017807325560b42039c35900de0b4c2e6802f21120b0c0e48aa104be02a4193805b068604dc22c90ef055a19449d2406f9da60724161802f0bb601bc0f282ac80df166c017805b00e60b441a18419006201bc1ac84ed27020aa2037c59b005e016c03982d1068645fc3b787870ed210640808447059a13ac0d782a880b711c407f81c90586016c07b92a50baa0d640ce82cd0c5a138c03780b78c1a4ad4891406f89ca2da443485c9290e0aaa02dc2a9005e011c95285d525560d6400382d1064e067c0b9810109b2016c18485bd060204d440f89611432266c44680c509e2125c06987d9059a1cc4908895e80b7175401792ab05a24a9472282ad06aa0aac47b822100de06d4166402f80b60b4405b8359020208fc02d82d1005e28cc15640b7805e0ab405b834300b60b4411f82250a2613ec3b887b30dea045416981430556170c9b381770aaa0b3432883ad0c5617747ba4143822a0b4c02d82d1047e00bc15684fb0ee21bd428982250cbe434c166411580b60b4411f802f055a02dc1a184fb0ede3b8408a82ad1da6498c15481470262026a08ac05b05a208fc01782ad09f61dc439c851303020aaa05bc0b7254a11c407f40b7847e00bc156851300b60b441128471022a0b4c1ac81010baa01bc16680b70c5a138c7828f231e4a2644404898d0a52521c76b87d909164c744cc828d222101be238811505a617541ac8101055a01bc37d871f0ed63ba415585630d724c54424832706124ddc15440b788e2045416985d5047e00bc156851300b60b44112835902020b0c166862d09c6258c05b896714ce20b444685291dae23e492692110916257a05bca591de62592017c3db005e050c16993c3016e43a40174143805e11c408a40ff822a0b4a017cecf005d02de02d82d106b2040411f822507b64b1c16680ff0c5a3c944bd402f80b60b441a183db047e0aac287802f258e0b34a5a862d0ca602dc59a402f8a1e08941ed802f27a20d6408081eb00dd03fe1ed92c714a20b3202dc05b07be49f407f89a9064d03fe4918359047e03fc4d882ad0dae461207fc3df022a4b7416940ef817a) (ReplayFast.packedGroup 6 0xb9c0808fd51fda0dbc110822704460894026800900a20b0417591430e52097c0bd80470d0a4c8c84280ad0c0a105c0ec820681a7022c238821f014f0f6c1ea84310b4a005c024851d01c60f1486e80a7125e283c0f940c99092084a00bc4ed08020f6c00b92632462178402d807f8116000a032c0a5068d016e1a980258f8a004a00bd231004a13b4861923124c60294016801700b61294143893500ca466c1944065a4c648c41a385430e0a3ae4386874500ca005a02dd2632462057c0018a63014a48c40af8003002e13b41d1814b065204ec931834700fe09c408882eb09da0aea00bc95709da3b4c02d9231002e0d3453187c50419016e9188024802f48c400b802582b2000a00bc1f101921f1400b825100b5005e274807f016e07c43e291bd01920734048845d24620a3c14881a31f7e005c190884321d209da00bc025002e058c0dc80d304da4a3c35d8202834746f414884e912dd016e27480b7100213a441a807f248648c402d860d106e070c36386af034620cc3b1883a83870f6c13b405b89d21174918849d12ea034c0e181c9105e20cc418831b00b5032622e83f5019215a427481a90456057433081ea8457117406484e9098a16bc38140c989d20734934845d02f20fd4115856d0bca141c7df867d12ea0f340649478845719047df4205806a00b400941eb88ba3e1c0f541f1a462073405289d1068d07ae7fc840b0c9107362748ed28393212c7a3928e836b058c242419d85e2219418e419b8ab648aa0c6c5f9017e29aa0c0c21304c21a241a7417d8a1e144c746417189a247720b6c16d02e2059c3798e9482e33a7c0b681591aca090c15287c51d1105b612182a51d1246e4137806129221f8c9ba808d18da31ac49d808b1d4235942ae87c512f23a7c72d8ed3008e4ec48e284f707b2053c5184167848601848eb8dff02b2359409d82a51f9e3a22097c3ef23ae05fc00f80b5025e0e0c66f40a78bb6029a021c04303520c3c20080610fc64854a4880f90ea1010e0218cad02ce004c20c808b18fa08147ac4043a5ce059c0d4804307fa13946578cb5061e018431691b9127610249588cb30592171c34486351711010e18780131da632c43e28c7d2372010c1379345194d059e18781a900c20f6c3f1949126fe28fa07fc4e5016e2d9207bc611170d03b61ed801281c30e840ad8f17011213d40e940898742056c78b82b51f6e074c07280e11dfa02cc90492ae8027004c673893b04d1004e00988cd04d2004c0448ed319ca04d42cd808d19d217140768cab01ee01cc8dc84e30c5a1014144828b01fe00fc1be845d016e16d430f854914be2d9408ac6410a7a15b427f8b5c81ff194c9b487930f66022c7988c8481ef09a4918801281db4edc1c384c8811309a400984ed032a03da009c089002609a4044807319c6166c0468405045a17042b08ce90d12136c07f408999c60fdc134859b0112339432f85db1da6378c67491bd0d1200fc2ae80ed190a018422b84cf23ae02c44a7816f0376206c15140eda1ca45140dd90608113338c134859b011a0224202822d0b82158467480ed007e1e04655845b0d121564134811502a3135c736411580c209a2076c6890b8215641fb847108ae134c329887116de05b479d8b60811315646718269099e13d42798ce9007e1a242e2845701dd004e03982690aba03dc3f1818f174e2e94167900b02de46e4137806119c60fdc267859b011a054401f84f708ae177400983d90a62423c2da83f5024203b43dc85a90b86339481885f70b22335414086db011103b62ee8fa10e7e03b46728891268633548798cc881db2e9c5d29031008a33549f98cc8802709a467184570aba05bc1fb859b011a10b421a840f23a217d42fc83f50f321e742b6873f0116321408a83ed19aa004c076415184de09a403083f7099e02342788ce90d12171c81181478f76046207bc4cf00e609a465580f7007e13942788ce319d20fdc344937b0f3e1efc03091b90fc6102413780f91d4e15749e540f781ee166c1348143811a01848dc87e3097e12ec1ec9427238904d60cd9318822b0e7c879826f2756332207bccab011632140398ce30266133c1fb81730efe1cb43cc84b122564d4c1a840c590d6091490193c10e120fbc3b6890b0b21021e04582d080e703140348cbf010e330c03984050bae331434484d701ed01ce0628069197e021c66181150d1233141c08cbd00e6022c63f4115899e03de07b8087198601a465f83f705ba023403083db23721f8c65d826f02de04643cf879b0f7e1e1408a853107b210b420783f50aae16ac2e3853f198a112c973942e823312cc25a8455085a254208ac2dd237209bc0438cc300d232fc1fb855d0b5903de62480c59982031465e82dd054a01a465f8457010e330c2ac83f711de32ea062ccc1018a03dc20285dd010e330c03482dd197e0234662856114c903de0438cc300d232fc1fe84f102e23312062c069197e021c66182dd011a100427883b7198901a60438cc3011631fc0348cbd1cea170416e837d0aae139422e80c5026203dc65d8035022a330412893e1278104560438cc3011631fc0349473197903de0438cc3011631fc0348a57197903160438cc3011631fc0348cbd248639d42e082dd06fa3fe450b84150ca2161c6608f310f5e1db41ed8f93197502e693d86dc8137)) (q (ReplayFast.packedGroup 6 0x5bc089915b008501e60a1804100e60c0c10082f7010e176c97281e500250166973804100e6001402c825f00d60b845cf8b9d19a624ec76984e306e6139466683f70d1206e49bb87a326f501662ed807900b20bdc47c40598bb6001402c8b9f11f1016614983550bb60b3c847831900b243cc0fd806125fa1f8c755902480f3176c002807900e20bfc663893b1da633742728de3150a00e203cc5db000a022c03c8c8f19a6084c5dd841d012901e62ed8005011601e449d8ed309ca378c0618c8128a20dcc66686890b8e2b42061c0791da6139449d8de30bb6022c23d80c3012a32345408c888187108c2499096812b09340208073027e176c769801303f6189405c92fd0a16010ca2285990186149203cc04100e6176c002808705ee0b8409f824d083a138c009847b00f218b4312891b139501e623d88d880d7001412f8263198d01662ed841d086e2e8a020c041002e3b3c0098059010e098417f806b1f5a4a941268213264a0c0a035c059069e3b3c0098087006a010417f801704c20ec484c806a80b324ec02c806b8de600ba02cc0591d9e004c238893b0762010400b808b00d632346448c7d07ee043c20c80f480d7005c89b84710cbe3b3c00980410d6a01ac67b8117195d01ae01a817080b301040bf8149030e4b0a020c017000a022c0208c8904c233345d68baf1d9e197c046826702da004c0d38ceb0572106426e8313195e05fc8eb812b215a14b48e040418de6197c7678013000a01046698ccb09a6115c0458c8103920b82020cecf0026099c02080590b9a158c49d8b571d9a3b4c0438201060602a426781d880b3197c0208675002e1fcc02c865f002e062c2ed93cd21e618c484a818112a60d3a02cc2670cbe084c5dc8bbb0bb643cc99789208083099c23b85db0a16099c2ca91b70ace00bc02c8041010d01660308405025e02c498081bb03820d9a020cecf00260d3c0d78646800b01e40938033000a175c035804103c6016417f866f04c640c42bc850b04920d3c7b9809504421c34a088745239101662eb808d1276197c017807301de4d2c82d8059002503be167866f04c60bcc1d280ef180d049e00285d70082078c0458003190624ec337807904c60bcc1d28c07059e03be9978567046e0be482c4079919a001600280790116050c0014079811600146478003127632342e3806b190e322422b868909a6013e2ae80ee800b010400282ff009e098c2ed859b0426171c0f1862d141209244078ace800b001476982cf009e166c0a5400580d63b4c27b8ed3099e01ac027800500663b3c030801323ae253c89b91dc809f01ac02081e300f201cc00b8ecf0026013c49d8ed3005e33d422b81da809f0bfc1a782630af2013c0934079806601ac020807905fe0c0c109834f04c615e4328894b09c205047d7932304c243dc02140798352176c019806b0082078c046893b1da600bc5da8bb719ba0b3c0a0826325de0924137899f0132004c386874509ee41ac94488e280d701ac49d80411da6176c97384e51bc601e40eb807100721a242e389530eca3c140f341d780f201ac76984e525ce24ec6f185db01160a4c77981d7098e32220ebc5db00d60b3c0f1826325de09bc33c931d00f209249898eed0ec2039e152801280f301ac2ed893b00822edc47c8cdc80d7010417f82f70bb623e2020c1f104a607ac02080791f5a01cc09f899f0026212413083db03de01ac18140798082175c0f8825300f2005c03484eb027e267c172801280f307ac1a7804103e2094c019826100f201cc09f899f0026039c01794b30e1a1c2c770908304161054a4c81d681cf175c27882e480f301040f882531d9e004c28980e7005e13d43368079276501060f5821303e207cc2e68563040e01cc09f821f060645c4021947304c2067c26d89d722e20c642de83011432266c40f8040843f52cc25784e10cae1c2c1308ee121ee4c8c021420783d607c400b86f304c212bc18141f383d6084c0f885db03e60984257802f0de601cc0f881eb042607cc13084af005e0d3c10082f70d3206e20f9c1eb04260d3c2e381f1002e01a41ca84e30c5a07cc017820389ca02dc5b441f3a966195c366870c83af1d1439c81d726e107c6045800303d707ac767801283d707ac49d808b191a0184059826f048e1cf20a1ced31276050a0f5c93b03d6094c379802f028a267a0f5c073027e21020edc08b191a0d3c26784f3005e072691d81c88347022c0018017034601a20ecc457039107363208eda839300d44a791dc818b13c433680c4838702341fa41b9829e010a0d1c08b026204dc7fa8c7c830f0c440c98383016905ee8198012817300d404c83310e1a1c1413787451d7202e20afc415102905660a18ed282970234030860b0fc50436004808b000611c400b80d322c2080405392e50025034e8b080728013002403d80090116000c00b80d323224b9411c40d384be11c42ed80090116000c0168067002e04341dd87730e1e468c1b580d30cce439c4b4835d287e02a415c92f30765034e004804704be176c03380d2821b011c12f85db0012019c28580d38b264cac0ed91a92826022c0018471002e034c1b582d50d9e3f3c08681870766025a069c08b25ca000a004c0d30116000c00b82d723461c2c77087090f0a3c2c3828eb90e1a176c0a081cb068200b425280fd09be) (ReplayFast.packedGroup 6 0x1cc53088c9065102ae002808b000600b48d087090f0a0f542168077800a137c0808919089901d6045800300120cb402140738dee0e5a036c209002e08e202bc039002e0a0a00dc0430012022c00180050036115c26883f700ae1a241ed83d5136e05d202bc0570ab20f6c2528073259e1f9c036407387b61c148d1807304ae08cc9e8823880e71c147c54057894a16ca00dca6d07ee115c2ac84d100361c34382870b0f4a1dec9678ee100ae09dc32985c50d1210e202bc5dd0b861fea00dc457005a134408e8287067e11c4252856f23460b5c1d1800d05d6095c04c813b065202f499380770d42006c13b85dd09ea1bb4377866b28f1006e32980da801b056c1d1825b05721f349eb8211003500260398057001a098c2ed804300120fdc22b84a5000a022c001802d0aba01d4268810305ae050407e810522721b0a03ac07300ae003413185db000a010c0048153025a4b4c32f838b1e0a0fdc22b8103150209da039c3db1892015a006c08b0006015c0048043000a00b40399099076200340a2824d01321c24785870b1dc2234403a800308ae176c17284cf123247ca03ac005005a09dc32f8fed05ad01ce22b855d07ee3b3c081828680d7089427d8fd505ad0026004805680b705bc07e40098116000c00285db00d6313402d82250012042c12e406b8bb6022c0018043000a097c457800904ba45fc3b9870f2346099432f84a102cd016e004820880af00140458003005a015c11d805b0496005c1a291a10e121e14052834707b60f54203842d04361374080845080b7129400180a50b660d1a02bc08b0006010c0028057014a0d1c112802d07b6016c9e889bd0689016e1ea83db0496086c96387c324e5015e002808b000600b400b834523421c24785943a808701fc021829900ae0294034405780860a6400280570536016c034ce4504e1016e2ed8101005a07e406282a111f2138c19e813f072a243202bc04305321bcc0218299014a015a021c00500860904052827100b60a6c00b803a80b700b41ed891923421c2c7708141229a0d441508407054d010e021833d028a3f3c76782708087176c002802d04c63b3c138917f08321dcc38791a30536005c32f83a325a60a9c10a82a11e0a02ac346402f88ae05c2012c385024a0682010c5e313cd004e0a089ea800b00140108353002633b49738cfb011a018449d87e3237233e40b7826f0b8e15740128cf307ee1a2481184d7028d0096002802106a6004c67692e719f618b40309491237224ec046801700d239d4272845d06fa02dc27182890516187c2da854914be045407f4013800a00841a9802519e6005c03487e3032a0a940b78cb122b6004a012c0050042009467c8005004224ec1a9402587ee115c04580050042322c1a982cf17662ec43f191b902de09bc2ae82a5002608141d890990eee3f14079879906ea055467d85dd21e642548058073129e01d2010c08b0086016c012893b005e01ac6448c8d0042039a04dc4f70809025612880330a1e3abc1bd402580b64b9c0128043011601ac6448c8f09ae01e2035c06b00b5009602d809b012a0a1413e92e70116323467e82510c5a23b404a805b013609f4973804325620a141458cfd011632341288cf509ae18b404e83fd1de618341e08024813b2af495a86aa813746e402d409580b6010c045809500d6322204ac05b054a016c973893b0116016c00987c5191e10142678c8d00f31a241fb808d00c21f8c8dc816f04de04643dd814c80b701e41a7805b0116000c02185b3065a0b8203cc05b0116000c12880790bba010c1308fad00e60b94278830302be387a03cc08b00060094109804304c201e418180950f2624641824095842601e418186530b92022c9f3800280f3391402dc0130116000c00280a48087022c03c8003000a010c1ed805a8087022c03c800304a2010c1a7801700d2490c1818141012a004c2038213123204a204ac01700d2022c00192430606050404e407980d6005c0348079011a117497384e51cea02dc04581350c3e323c1be8005054a004c28691b904de0a2414584e30c5a4d142a48b5d190218fc47b900e810f27ec18b4079811601e44668c8e80f3010c01782a50346022c0218c8d002e01a4009850d08320692021c93b0116000c03c86a3002e01a42ea808709c643d402185c90c5a02541018302812b194c0749368810f15ac2b483f30116000c03c86a30baa0014043805b0606194c10082f70d46001402492c7208e0f242e4862d01ee026a043c08b000600142c4805a80f324ec064406b854a009202cc0c1053d01062b381c2800b01e412f804100e6001417080591996022c6408079048a3b4c131806b099e021c66684eb026a334c1888657276e010c08d9322810f001402080730bb6100c02c8ccb011632040a08aa901d901e603c800500820b842ed932f059e3b4c49d80591996021c06185930aca078404a40c380f201640028ccb00820b8449d8ed30bb60b3c043932f1202025604a815909ed02560208073000a0b84058808b1902050404687e5199a4dd455480290092004a043c00500c20b8203cc04100e6016403c8095010e0c0c130814108ae030c1a790ef02f5030e02c830308ae021c0208073028215741fb8075115e004a04ac05900f2010403985db12763b4c01788af002607ec03080b125fa))) (q (q (ReplayFast.packedGroup 6 0x138c1ca8005020206dc3968707120d004e722800c8003001c00985cd001a46f400d80050026003400080070b9a022c06280028003001c1aa856322e217340458003006a007401d80a70126439c386850b0ebe42242c8830d000208cc17486511141007600384a700f60d542e6856316ae45c4045800303be0a0c16c8139108218b411c8509154216f41b4883f215d004e00680091252010a006c009000e022c001800d00260a641388043021a00d428a8923054e025c0174013801a001c2b185cd003a004c00d8005004e06a400b8073011e134401982eb007a0ca4003808b000604ec112802d1fba48dc38486511e1616442ca8ed90a16091485c403d802e001c0a480a28067006c0028027000e142419f80070b9a158c5ab808b00063eb48448aa104be03547a280a9050e16f40e68329049a244a013c33f000e022c00185cd0ac62d5c16b84df23461c243858f0b0eda3b8403582eb21122a8412f865101524c8c1944013804e0074006808b0006004c019803d232208e201ec419000e158c00b808f007a19449d28131014500f600385cd0ac6022c0b280028067001449180328027001c045800308323e4c3b78ee10b9a004a013c01d001a009c0738419000e158c00b808f0352022c00180350b9a00f43288595048a099c074403d802e001c0458003006a4e94303814509a2137401c848102cd009e00e80070b9a022c00184191f261dbc77080270066004e26f81410026121c1228651236d00ce0698006804f001c045800308323e4c3b9870f0b9a158c5ab91a303664224550825f0a16194405481df012e060a00ec00d041a006c002801d04f600ec0138228803b0834003808b0006005c76980a30262056c0a481c7038a06ec183801d108242241144027839e001c2e6856316ae022c00190891542097c28580a900ee439a00dd161000d003600683db1d7e001a006c009000e0a6401980428013001c2b7859b001a006c01380090067043404240278b36001c0ff81cf007e038c1ea83db00ce17d42f9805707c9006e00d800d0b36022c001802703fe073c01f820d04f6019c080805704aa1364575834b006608a401dca2f09f500ce00385db00ce015c0458003008e097c022806d0e020d72013c59b000e15bc8b080088037001c2ed8017001a166c491801b0cbe09544aa82bc801b001c379859b004e001e0038e45001a00ec0028033000d00ee01e80510076001a028c00d00a209ec064800680a3003401e825500fe0d340e781ff000e136408083db1c3e108421494bd1f8214cc3f7834b026605cc128816a807b00f402b949d000d00f6006800700ce00ce1f092dd00e9001e05e8007001a083416b807302ba13cc8ef91bd25ce21bc0788276800f02f4006820d067e0d1c1ad800708ba1394019828702d21e5450b84270ce218bc13b84e30c5a21a42fd892900ad00ce045800304b213949738e75016e09dc271862d072a2af41488b14800f022c001800d041a0d1c0d4825d09b200cc143813f000e1b0c028803d1251014600282050202085a003c347001a0834003827102221f2417540338116000c1a3800d041a05a40d4803306521b0c0cf8133112d00ce003815704e20cb4175400d80fe018c00d949d00c6006c2ea8005005a00cc02887c5031606a4238807308ae134408e82870746003417580d9044a036c04a80c309ea4974a3c4063924600ca028c0331246014403240338066012403185852596020a031c03300a3527400d403380ca00cc05282d70682072c95580050036468c2cd870d0e12156c3a28f0b00a100ce3e282d705d60504019825701321c24785876d00c601ac002406385d600cc12b814101321c343d9803d00c503a607481451eae0a1a074c0990e121c2c3b68ee122fe41a403940e792460012047c45508ae11641fa808f061502f604580bc8187030c1a340c987b6310c82982bc8187194c13b40278116000c8b08026817b029400140538a1e1cec10c405184a200b47f68fd50016014c0288227239e08f41b88272815b025c7e740a7826604fc19c407782660d2a03ac03f053101ce16b801704b9009e72280050086015c2ed807300ee07d40808075004e05b431685c711f2020401c888d242229641ca8b1c80ef176c26c810100ea255413b81d515d60d5c0de814e80eb176c01680c505ea0bac12482251faa1bec3838735120e07a4118828680e7176c13282d7018a255416c405780fe006c02b8091008601cc1a680a50ab2170c0d5820d07b6101c7ff82bd1de649ba039c01b00ae073c04880a7041a015c00d8005232208a412f85db002e09ec0ff81cf008e01b4099835d0696023c19b943f032e02f40c883b31e2a285414b406da396439c38480ad1e1650a202bc05724860f6ca39806480af3914021832d000a00b400b87c505ae0bac9ef870d0e121d147858fd51fda0884005856f11ee0a1c3de825126660ca200dc0050116000c016805700360d2400b81fd23421c243c2862100121f1403b834080af006c004808b000601d43e28057041216cc12e405780ea001404580030012006c3e280430b8600b44ef801700e601b40ee805705ae256c04b83db080e0b64055c251033501ce021800500ea022c001802d23421c2c77087091e16050400487c513be15bc05582eb03960a1c07e82e71faa3fb41b78221044e) (ReplayFast.packedGroup 6 0x3e47538531211e504c29b85e50c66008c973840507ea133c22a80251aaa50f46b54025800246e413783f700f2355c2e183b12735008e0008013094a1f8c030840901f224ec753804b237100860008023004217542ee80d70b82022c167801300c20a943f191b929221024021826f25ea3a9c2989413038611540188d6b1aae15640124031800e000403182cf0baa0084009806108121f8c06b804329224bd47539413038648541fe886f25fa46e407d8035004617742b084d70a92123c21f4023800200842ee80d701160b3c0098055000a2f6c696816d00c21f8c8dc9491008603ec437862d25ea040427180c724290086003800100c617542ee84e5248611740bc802105120f34059402180c6490c1ed8007000215bc04585dd00c6139409a845d0c3e008401a91b91a52355c14284e30c5a027452187488043001c000856f00c60df42ea80550042004c09a808723720a1401a800500621774272845d02f210b430f80b70116019c0348d310a1a05dc01186511a4e126c1b14069800e001401884e50202138c7848549082a19043ca867c80cf00042ee80630baa022c2b78055000a35ac9ed92b3049e23dc038406380021774045801300aa00141528035237209bc142828900c6019c6918d332706355a033c00101160a9401a91b904de0a1414480630b82194c0328001011617541528035237209bc142828900c6004c02a80051a4234c413f836d1aa9019600086530116004c02a800502ee34a468c936909c2014c39287931a6e350c97087b3023d018e00085d500aa00146ae8d4f0ab23ba40bb93db049e4d143b886511a8a34e43a2810680bf00042ea85dd00aa00140b68d631ab2194c0bb82a51aa1017600380010c82124433e8021038501462b681c2809700048e2850311fe070a021c2c9223900f6000855900c21a242e28150807718d44ca403580020a2c8dc40339e7e06c2015ce610f8a3512013ce830f8a357a00ac001016202d400a82851ddd00961fb83b1207d004e00082a50002004c0048061004a52ac2f883d8804b000401a803d002600ec00491b90fc64bf4030923b0bba4b9c01982cf0f520b7c02883d9238a16d42f285f30096009417c886505021ba40e180430d05009600080092372018402883d9238a0b3c847803300be000401280610fc646e401a803d002600ec004805107b216d491d82cf25fa1ea401982df211e47142f992e705c6177414f805d0386048402585e50a6209bc02a8005004e194436d8683014200ac7128d531cfe050419d402b867600ac7408e7d1a9e391c1fb85c31fc100ae06d8e09028234da013c6e905de0bec0724025811600041d880610fc646e401a803d002600ec004805107b216d491d82cf25fa1ea401982df211e47142f992e705c6177414f805d0386048c2978989005600940908455099e0914137805f04da0ad41b286510c0e009c0318d5b1d2e3a4472983f71f89018e3e293890ab2357202ec00100961774973859d1f661bb417782fb06be0392028c001007a4bf401a801300a210d41e585e70bf2015c3f7405180020b3c90a9291186e10d2022c0511c6500ee004800100ce017401d80d70066004c34f803d006a0b3c91d92fd054a1f8c8dc82df05160a14032843500c6138c02240678002017401d80d70066004c34f803d006a0b3c0b6923b25fa0a943f191b905be0a2c1428065086a018c26c84d11c61019600092fd01ae179c2fa85f90ada1fba031c001000e13dc03083d9238a16d429783250bf2179417181c30bfa2a0c01282ed01960cba02ec001002600f401a82cf22e2504c02bc00100c250c41ec40519a5a1f14711404589ae1374715403d800201740c780b0807700043f18001007a05fc0c78013006a0b3c04d917122524cec01d8643233210d2020c5c70b9238da01ec001031e0b3c009817f211600f420284f708060efc7ec403d800200ec171853725d900ee000917128264bb201ac00100660b3c49d85db1da6004c01e818f02fe010401d803509ee45c414981ed122a1594a0982bf25d9010e090802506c10106000846d008100ee000803d02fe004c769803b0f7a13da01dc001007a3b4c2ed893b059e01848dc803b0386103c1ec908f0b26164414086db066500ee0008033007e4bf403092e7030e00f40bf818f02de004c49d82cf07de504c1ec94ab082210d43d48e65008a09d40458001000e179c2b2852b0262015403082cf1276504c1ec842d0ace012c8dc826f1da6133c2ed8005031a034406e80430076353c69580bb1aba35140808971132616844c7403b8076385c71088411c1500ee0008055000a015c71f803b1cc1010e000855712760154002804301fa014202bc07d0b160c8a028ca2d1a6e35446aa8d4327e60fdc3a1879d05610116000803d00263b4c2ed825f0225010e0008055000a20440218d29005e34b2021c0431c2a388c713824d08ae0fdc4c34043883200bc48885a2807f0a94000403d8fc6000201ac001127601540779057180e19bc1d28623018100ce0008279032602d2013c5410a1a144c729401d803a05f472f401d8a1a143c727401b800209f40374013832a0002006c001049a02e2004c93b0001001e0468000800745ec2c84001801200340008069001a4a94003800d0ac645c4000808b00060d5420d801305ae09dc143837922c2)) (q (ReplayFast.packedGroup 6 0x3a2c0d68ded001a389409980fd1cfe4b9c73a8e8d12aa3a12006c001001600fc0098ded00c23ec47459491059e4bf400a8017031600347428e7f00360fdc1f384f501e63c5ca3c401b800200340c59095002e0184a488fb1059e4bf4005801500263a2c6f68e851cfe0fdc1f3808901e5003600590e90669002e000801b0026009c6fa92e71c0601ec00580091c02305c1678055000a018484a91b90fc600348b681df256203ec34481011129006e000800b004e01ec03092fd212a45b400e92e71c5a006c748401d800201ec0059095001a007471c801b89b2006a00ec00100c2002ca48807b059e1f8c97a83d90a6246e4137909525fa45b400483b12436006c71b80410aba0dda00dc001002a015400d8004801b0004005807b212a46e4004806129220b3c3f192f507b247142f2863325fa03ec8b68055000a38cc1358e9e80170004013801500260154002800d0016007471684430202138c9cc8032803b0004006801d002639d402187e280170004006801d002a004c02a800500164b9c73a84051c72380c74f84cf00370404575400b8002003400e82c705960b2402a8005004e01ec00a80131c5a37d474c92190f521c3438487451e163f54975822100160a7414f801b04de091488c8e96801b000400e82c5058e0b2c013807b076a005400991bd1bea0384006401d804e177400e802f1d3200c62798030805f007400b8027005e133c26b8e91006305748ef402f800218b400a801d0baa177416280170d3e00bc16382cb00f60ed40098031011200360798391001900c600080070baa177416280170d3e0ea400a801309e601840598285010e02740da89e501e611ec09c854900ba1102017c0170bba175401380131bea38047018dfb09e6299200ec0010bba170402a8005002600740ef8e030202138c316808105f649e200ec0150122004c00e821d001a03ca00ec001002a01540028027076a007471691911c1e08bc47b401d8002177402a8005076a005409992190202439c384850b1e160acc975801d009a138c058816f0065009e0098015015a0004017803107360ea400a813b002e01ec01382cf18d24232017c001002e11c403d83b500aa001400a802d0026305c6fd803b005e0b3c1c880e1212900c600080150276116400b847100f60ed402a8005005a00ec167802718d245fc20c91dd274a423478b87690b46133c0708eb903a203cc0b7832b2091009e0008055000a0054016802e8043000402a8005002a00b412890130e1a1c143a28eb922a10056004808b002a008401392e71ad218b4018801709ca02dc9418d2e8063000400a8021004e4b9c6b48d670b8e004c68f8d6108b61a2426b804e804f00540108d5b000200540108d670026347c02a8005007e354c1d8917f0ed21f8c0b7915b226234bc00b8d60804300040ac80208047000403087e32372102400180f91d4d00860008ed30bb60b3c009806125fa1f8c8dc8c4d2922000c40383d901f2422c97a863908120ea42f3865f24aa18bc010825f00b100860008ed3002603e420481bf0bf2179c16785db0a56039444182ae8007001c84794130006012a00ac001054a0004010803b0ade009c0118161002a061401840238002008401d80270bba002400b801300aa00142ad80231aae35ac6918d6507624e9c77440238002014413780210012015400280230072014c329865500ae05343dc876b1dd2350c0b18d4e80af352c0b18d5c80a7000401c802300420144004855b04de00ec01385c100aa001402f815b00ad00e600080230042062c84a80510012156c137803b004e170402a80050072014c02f806324823552031c00100aa00140bb814d248e1ee441282b280bf3c4c2bf8d550f561df40a640538002008c01c80210316425401d802700a20a1414580170ade00242ee869f00260154002882b00a60c7c17782ed03a613cc02b86810879015e12780539a8605dc6a540398002008401d80270316425402882850012015400286510ca6195401c8d451a86352c1fb84f880730ad498f40238002001c010818b212a00ec0138051050a002400b801300aa0014011805f0caa13cc01c8087036901468dc8000807706240004027804246f42b78027059200c60008009002e004c03080b301d6012c02b81c2804f00042b780210012062c00b82cf00264234012c5eb0bda17bc2378050804735440bb8d628043000401d802303324bf4030808b004231344039025237209bc012800900620154002805327b605dc03180270caa4d146a290f31a71018e010808b0ade194c0fb90f32565014e00080210046002401885c30076066497e806101163134403902523721f8c0128055000a355c6948d4f00ca0404316820f05f2265201dc0010046066497e8061011600846268807204a00940048031059e004c02a800509d61ea42e1803b00a634dc8798d291a86353c26f87251a3100ee0008055000a4f6c0bb82450ca20a7c17c86f08063000401280210116004c02a80051a4234c46ae845904fe45d46268d548047000401280230042022c0098055000a356468e8d2d026e11648ba8c4d1aa10096000808b0046008473a8d2d00aa001408092e702da2f6c5ec82cf002618b40048d630b8600043f191b9008603ec01d40238002001c010808b059e004c2528061189a24ec3f184090086) (q (ReplayFast.packedGroup 5 0xc00082cf000a176c769893b0026008a001c0090cc2002c0008007059e001400985db237a4f64769893b00c200fc84a925523721f8c07582c9000606fc1fa83d90aca422c21a85e70a5618bc33480e521c20aba005c0010012198416780050bb63b4c49d801304be008c5029094801300040d482cf000a176c769893b002605640114005801a0014000818b059e00ec00481092119002697e8000800b0004006818b212a00c4000800d002e00ec0088009031642541d4800b002a1f140078091248e4bf41678055000a00b400980e10dca1a04136882b01321c2c770889b24aa006418e87d701be111200cc015012204f40154009800200340c5909507524bf400780090076005c167801501224b9c2ee84f5131603844784011801a4f6400c82b700210066000818b2129004602383a9045e0bf477986d500321cc2007c001001a00ec0c582cf27b24b1c00d908d1e2e0b241d4800f01824e52007c001000e004c006803b0316005c00d82cf1e2e021c84683a927b24b1c00880090ac2003c00f80bf016600747e48429019e03342fe82fd06ca0a041448538803b0004481930708de070a007c0070002003400b8011059e004c0c5801b00763c5c18a8087211a0ea416493d9258e0124004856100160054048800f00521a04128826d087a1514038819d063a226c14a829f01be02bc1e183fd03a1006e000800d0022002400b801300490046000800d09e600ec0c582cf02ba477c97e908c801b00fc00a800b0f8a000400692e7002a002c02a8005005a004c04f80111c4224ec8dc80931d0209bc38687090ab209443b340118026005400692e7013e002c00d81df08b2000400981df002246e43f1855904de05bc010401b8002004c00a800d25ce027c02a800500b61f8a006c00100260054006800b0036027c02a8005005a24ec3f1816f003a3884714804101550076000801500aa001401680930e163e8c08080fd0362138c741401b8f8a0052006c00b002a1f14000800700260154002800d1be2077c080801b1bd624ec3f18def0ac2397444c400d80024e64006401b8002001c22e81351cea139405b861f006a1aca006c0070002002c00a800d0036117409a8e7509ca02dc30f91b9006a09bc142801d1c5218b41288a95013a1adc56a401d8002005402a8005005a04cc049870d0e121d147858251273d006e000801500aa0014016809102da5064022400d801a006c26784d9006e389a00dc00100aa001400a802d002204cc08094168023000449d8e26801b116c2ac800d007a38a2006c00100aa001400a802d0021002e000801500260154002800b00c23ec43f1816f007e) (ReplayFast.packedGroup 0 0x600040a180048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31640 : (runProg 6 (evenMask 217) (s31640,get4 s31640 0) p31640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s31640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z5184,Z932,Z932⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z6157,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2947 57),Z7395,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z189 u72 72),Z4727,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1228 88),Z5431,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2351 u38 38),Z6717,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3208,Z7757,Z3208,Z3208⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4834 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u21 Z1455 21),Z5661,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2523 121),Z6886,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3357⟩,⟨⟨Z753,Z5022,Z753,Z753⟩,⟨(R u91 Z1586 91),Z5861,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2778 u38 38),Z7072,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4214 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z5299,Z989,Z989⟩,⟨(R u74 Z2152 74),Z6312,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7447,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4756 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5469 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2380 u102 102),Z6746,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3263,Z7848,Z3263,Z3263⟩⟩,⟨⟨Z648,(R (R Z4858 u8 8) u72 72),Z648,Z648⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨Z2586,Z6930,Z2586,Z2586⟩,Z3446⟩,⟨⟨Z773,Z5066,Z773,Z773⟩,⟨Z1644,Z5986,Z1644,Z1644⟩,⟨Z2811,Z7125,Z2811,Z2811⟩,Z3756⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4506,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5366,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2233 44),Z6512,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3137 121),Z7517,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4782 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),Z5493,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,Z6790,Z2418,Z2418⟩,Z3280⟩,⟨⟨Z686,(R (R Z4887 u8 8) u72 72),Z686,Z686⟩,⟨Z1521,Z5793,Z1521,Z1521⟩,⟨(R u52 Z2654 52),Z6958,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3521⟩,⟨⟨Z813,Z5093,Z813,Z813⟩,⟨(R (R Z1759 u97 97) u102 102),Z6038,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2859,Z7171,Z2859,Z2859⟩,Z3825⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4622,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u88 Z1135 88),Z5401,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u101 Z2310 101),Z6568,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3183,Z7691,Z3183,Z3183⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4802 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1395 27),Z5540,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2451,Z6842,Z2451,Z2451⟩,Z3306⟩,⟨⟨Z712,Z4925,Z712,Z712⟩,⟨Z1547,Z5842,Z1547,Z1547⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7028,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3613⟩,⟨⟨(R Z878 u85 85),(R Z5154 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u104 Z1857 104),Z6094,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2930 121),Z7348,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4110,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z5193,Z936,Z936⟩,⟨(R u57 Z2067 57),Z6164,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2973 121),Z7401,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z193 u72 72),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1234 88),Z5443,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2356,Z6726,Z2356,Z2356⟩,⟨Z3219,Z7762,Z3219,Z3219⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4842 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1476,Z5693,Z1476,Z1476⟩,⟨(R Z2537 u97 97),Z6895,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3375⟩,⟨⟨Z758,Z5029,Z758,Z758⟩,⟨(R u91 Z1596 91),Z5870,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2784,Z7080,Z2784,Z2784⟩,Z3732⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4278,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u88 Z1016 88),Z5318,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u74 Z2163 74),Z6344,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7452,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4760 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5474,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2389,Z6768,Z2389,Z2389⟩,Z3267⟩,⟨⟨Z666,(R (R (R Z4862 u8 8) u36 36) u72 72),Z666,Z666⟩,⟨Z1508,(R Z5768 u36 36),Z1508,Z1508⟩,⟨(R Z2590 u116 116),Z6936,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3463⟩,⟨⟨Z777,(R Z5078 u36 36),Z777,Z777⟩,⟨(R u88 Z1649 88),Z6006,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2829,Z7132,Z2829,Z2829⟩,Z3799⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4546,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1101 21),(R Z5375 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2242 44),Z6529,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3144 121),Z7526,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4786 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1381 91),Z5498,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2432 u103 103),Z6796,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3285⟩,⟨⟨(R u74 Z698 74),(R (R Z4891 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1529,Z5799,Z1529,Z1529⟩,⟨(R u52 Z2662 52),Z6989,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3539⟩,⟨⟨Z822,Z5098,Z822,Z822⟩,⟨(R (R Z1763 u97 97) u102 102),Z6046,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u52 Z2870 52),Z7297,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4662,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1140,Z5408,Z1140,Z1140⟩,⟨(R u101 Z2317 101),Z6680,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3196,Z7696,Z3196,Z3196⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4807 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1421 91),Z5584,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2465,Z6847,Z2465,Z2465⟩,Z3312⟩,⟨⟨(R u74 Z716 74),Z4954,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1551,Z5847,Z1551,Z1551⟩,⟨(R u101 Z2738 101),Z7035,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3632⟩,⟨⟨Z906,Z5165,Z906,Z906⟩,⟨(R u37 Z1883 37),Z6110,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2934 121),Z7356,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4150 u36 36),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),Z5215,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u121 Z2106 121),Z6236,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2977 121),Z7409,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z247,(R (R Z4748 u8 8) u72 72),Z247,Z247⟩,⟨(R u88 Z1242 88),Z5453,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2365,Z6732,Z2365,Z2365⟩,⟨Z3245,Z7834,Z3245,Z3245⟩⟩,⟨⟨Z621,(R (R Z4847 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1495 u85 85),Z5705,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2555 52),Z6900,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3382⟩,⟨⟨Z763,Z5044,Z763,Z763⟩,⟨Z1609,Z5956,Z1609,Z1609⟩,⟨(R Z2800 u102 102),Z7089,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4322,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1027 88),Z5324,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u99 Z2207 99),Z6364,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R Z3100 u116 116),Z7478,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4764 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1331 u10 10),Z5481,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2404,Z6776,Z2404,Z2404⟩,Z3271⟩,⟨⟨Z671,(R (R (R Z4867 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨Z1512,(R Z5774 u36 36),Z1512,Z1512⟩,⟨Z2594,Z6944,Z2594,Z2594⟩,Z3475⟩,⟨⟨(R Z799 u8 8),Z5083,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6018,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2839,Z7158,Z2839,Z2839⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4578 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1105 21),(R Z5379 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6546,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3158,Z7552,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4792 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1385 91),Z5505,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),Z6804,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3293⟩,⟨⟨(R u74 Z703 74),(R (R Z4895 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1536,Z5807,Z1536,Z1536⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6996,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3574⟩,⟨⟨(R Z828 u72 72),Z5116,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u99 Z1811 99),Z6062,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u104 Z2893 104),Z7305,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4671,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1164 21),Z5412,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2329,Z6702,Z2329,Z2329⟩,⟨Z3200,Z7722,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4812 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),Z5601,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 Z2475 104),Z6873,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3316⟩,⟨⟨Z726,Z4987,Z726,Z726⟩,⟨(R u27 Z1564 27),Z5853,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2754,Z7057,Z2754,Z2754⟩,Z3639⟩,⟨⟨Z914,Z5174,Z914,Z914⟩,⟨(R u101 Z1902 101),Z6129,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2938 121),Z7361,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4182,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z979 91),Z5251,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z2128 44),Z6294,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2981 121),Z7439,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4752 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z5463,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨Z2374,Z6738,Z2374,Z2374⟩,⟨Z3258,Z7841,Z3258,Z3258⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4854 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨Z2574,Z6922,Z2574,Z2574⟩,Z3388⟩,⟨⟨Z768,Z5055,Z768,Z768⟩,⟨(R u88 Z1634 88),Z5968,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R Z2805 u102 102),Z7094,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4362,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1044 21),Z5334,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2226 44),Z6394,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z3112 57),Z7487,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z406,(R (R (R Z4774 u8 8) u36 36) u72 72),Z406,Z406⟩,⟨(R u74 Z1350 74),Z5489,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2411,Z6782,Z2411,Z2411⟩,Z3275⟩,⟨⟨Z679,(R (R Z4883 u8 8) u72 72),Z679,Z679⟩,⟨Z1517,(R Z5783 u36 36),Z1517,Z1517⟩,⟨(R u52 Z2648 52),Z6953,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3495⟩,⟨⟨Z804,Z5088,Z804,Z804⟩,⟨(R (R Z1734 u36 36) u38 38),Z6026,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2853 u103 103),Z7164,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4594,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,Z5383,Z1115,Z1115⟩,⟨(R u37 Z2285 37),Z6560,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3175,Z7558,Z3175,Z3175⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4796 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1390 91),Z5516,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2442 44),Z6834,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3300⟩,⟨⟨(R u74 Z708 74),(R (R Z4900 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1542,Z5838,Z1542,Z1542⟩,⟨(R u37 Z2703 37),Z7022,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3593⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5135,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6082,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u88 Z2900 88),Z7317,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3881⟩⟩,⟨⟨⟨Z182,Z4715,Z182,Z182⟩,⟨(R u88 Z1182 88),Z5417,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2342,Z6710,Z2342,Z2342⟩,⟨Z3204,Z7731,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4826 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z5641,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2488,Z6881,Z2488,Z2488⟩,Z3351⟩,⟨⟨Z742,Z5008,Z742,Z742⟩,⟨(R u27 Z1571 27),Z5857,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2771,Z7065,Z2771,Z2771⟩,Z3665⟩,⟨⟨Z927,Z5179,Z927,Z927⟩,⟨(R u37 Z1973 37),Z6146,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),Z7387,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4074,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,Z5187,Z933,Z933⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),Z6158,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2950 57),Z7396,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z190 u72 72),Z4730,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1229 88),Z5432,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2353 u38 38),Z6720,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3209,Z7758,Z3209,Z3209⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4835 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u21 Z1461 21),(R Z5667 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u121 Z2525 121),Z6887,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3359⟩,⟨⟨Z754,Z5025,Z754,Z754⟩,⟨(R u91 Z1590 91),Z5863,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2779 u38 38),Z7076,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4222,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z999 52),Z5307,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2160,Z6326,Z2160,Z2160⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7448,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z300,(R (R Z4757 u8 8) u72 72),Z300,Z300⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5470 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2381 u102 102),Z6747,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3264,Z7852,Z3264,Z3264⟩⟩,⟨⟨Z657,(R (R (R Z4859 u8 8) u36 36) u72 72),Z657,Z657⟩,⟨Z1505,Z5752,Z1505,Z1505⟩,⟨Z2587,Z6931,Z2587,Z2587⟩,Z3447⟩,⟨⟨Z774,Z5067,Z774,Z774⟩,⟨(R u88 Z1646 88),Z5988,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2815,Z7126,Z2815,Z2815⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4526,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5370,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2235 44),Z6514,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z3138 121),Z7519,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4783 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1378 91),Z5494,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2421,Z6791,Z2421,Z2421⟩,Z3281⟩,⟨⟨Z687,(R (R Z4888 u8 8) u72 72),Z687,Z687⟩,⟨Z1524,Z5796,Z1524,Z1524⟩,⟨(R u52 Z2656 52),Z6982,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3522⟩,⟨⟨Z815,Z5095,Z815,Z815⟩,⟨(R (R Z1760 u97 97) u102 102),Z6040,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u52 Z2860 52),Z7172,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3835⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4638,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u88 Z1136 88),Z5403,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z2311 101),Z6654,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3188,Z7692,Z3188,Z3188⟩⟩,⟨⟨(R u74 Z507 74),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1401 27),(R Z5548 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2454 44),Z6843,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3308⟩,⟨⟨Z713,Z4945,Z713,Z713⟩,⟨Z1548,Z5843,Z1548,Z1548⟩,⟨(R u101 Z2729 101),Z7029,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3614⟩,⟨⟨Z883,Z5159,Z883,Z883⟩,⟨(R u37 Z1879 37),Z6096,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2931 121),Z7350,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4126,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),(R Z5212 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2093 121),Z6166,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2974 121),Z7405,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4744 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1236 88),Z5445,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2358,Z6728,Z2358,Z2358⟩,⟨Z3233,Z7766,Z3233,Z3233⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4843 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1477,Z5696,Z1477,Z1477⟩,⟨Z2541,Z6896,Z2541,Z2541⟩,Z3376⟩,⟨⟨Z759,Z5033,Z759,Z759⟩,⟨(R u91 Z1597 91),Z5871,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2788,Z7081,Z2788,Z2788⟩,Z3742⟩⟩,⟨⟨⟨Z35,Z4286,Z35,Z35⟩,⟨Z1018,Z5320,Z1018,Z1018⟩,⟨(R Z2164 u108 108),Z6348,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z3052,Z7474,Z3052,Z3052⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4761 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5476,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,Z6769,Z2392,Z2392⟩,Z3268⟩,⟨⟨Z668,(R (R (R Z4863 u8 8) u36 36) u72 72),Z668,Z668⟩,⟨Z1509,(R Z5770 u36 36),Z1509,Z1509⟩,⟨(R Z2591 u116 116),Z6940,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3469⟩,⟨⟨Z780,Z5079,Z780,Z780⟩,⟨(R u88 Z1650 88),Z6008,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2830,Z7134,Z2830,Z2830⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4550,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 Z1102 21),(R Z5376 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6530,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z3149 121),Z7528,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4787 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1382 91),Z5500,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2433 u103 103),Z6800,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3289⟩,⟨⟨Z700,(R (R Z4892 u8 8) u72 72),Z700,Z700⟩,⟨Z1531,Z5800,Z1531,Z1531⟩,⟨(R u52 Z2665 52),Z6990,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3563⟩,⟨⟨(R Z824 u72 72),Z5099,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u99 Z1799 99),Z6048,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2887,Z7301,Z2887,Z2887⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4666,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1141,Z5409,Z1141,Z1141⟩,⟨(R u101 Z2320 101),Z6686,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3197,Z7718,Z3197,Z3197⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4809 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1422 91),Z5587,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u104 Z2469 104),Z6869,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3313⟩,⟨⟨Z717,Z4957,Z717,Z717⟩,⟨Z1552,Z5850,Z1552,Z1552⟩,⟨(R u101 Z2740 101),Z7036,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3633⟩,⟨⟨Z908,Z5171,Z908,Z908⟩,⟨(R u37 Z1885 37),Z6111,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2935 121),Z7357,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4154,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z5218,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2112 u97 97),Z6254,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2978 121),Z7410,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4749 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1245 88),Z5457,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2367,Z6733,Z2367,Z2367⟩,⟨Z3246,Z7835,Z3246,Z3246⟩⟩,⟨⟨Z628,(R (R (R Z4849 u8 8) u36 36) u72 72),Z628,Z628⟩,⟨Z1496,Z5734,Z1496,Z1496⟩,⟨(R u52 Z2557 52),Z6917,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3384⟩,⟨⟨Z764,Z5046,Z764,Z764⟩,⟨Z1618,Z5958,Z1618,Z1618⟩,⟨(R Z2802 u102 102),Z7090,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z5325,Z1029,Z1029⟩,⟨(R u99 Z2214 99),Z6378,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7480,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4765 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1344,Z5484,Z1344,Z1344⟩,⟨Z2406,Z6777,Z2406,Z2406⟩,Z3272⟩,⟨⟨Z673,(R (R Z4869 u8 8) u72 72),Z673,Z673⟩,⟨Z1513,(R Z5775 u36 36),Z1513,Z1513⟩,⟨(R u99 Z2632 99),Z6945,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3488⟩,⟨⟨(R Z801 u8 8),Z5084,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6020,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2841,Z7160,Z2841,Z2841⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4582 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1112,(R Z5380 u36 36),Z1112,Z1112⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6550,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3172,Z7554,Z3172,Z3172⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4793 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1387 91),Z5506,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2438,Z6805,Z2438,Z2438⟩,Z3294⟩,⟨⟨(R u74 Z704 74),(R (R Z4896 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1537,Z5809,Z1537,Z1537⟩,⟨(R u52 (R Z2672 u36 36) 52),Z6998,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3575⟩,⟨⟨(R Z829 u72 72),Z5127,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6064,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u88 Z2894 88),Z7306,(R u88 Z2894 88),(R u88 Z2894 88)⟩,Z3875⟩⟩,⟨⟨⟨Z175,Z4679,Z175,Z175⟩,⟨(R Z1173 u24 24),Z5414,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2332,Z6704,Z2332,Z2332⟩,⟨Z3201,Z7724,Z3201,Z3201⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),Z5604,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 Z2476 104),Z6875,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3322⟩,⟨⟨Z728,Z4995,Z728,Z728⟩,⟨(R u27 Z1565 27),Z5854,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2755,Z7058,Z2755,Z2755⟩,Z3641⟩,⟨⟨Z918,Z5175,Z918,Z918⟩,⟨(R u101 Z1903 101),Z6130,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2939 121),Z7383,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4187,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z980 91),Z5279,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2142 u10 10),Z6296,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u121 Z2982 121),Z7441,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4753 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5465 u36 36),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R Z2376 u102 102),Z6742,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3259,Z7842,Z3259,Z3259⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4855 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z5740,Z1501,Z1501⟩,⟨Z2577,Z6926,Z2577,Z2577⟩,Z3390⟩,⟨⟨Z770,Z5061,Z770,Z770⟩,⟨(R u88 Z1640 88),Z5972,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2806,Z7118,Z2806,Z2806⟩,Z3753⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4366,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5338,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2227 44),Z6398,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z3118 57),Z7488,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4777 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1352 74),Z5490,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2412,Z6783,Z2412,Z2412⟩,Z3276⟩,⟨⟨Z680,(R (R Z4884 u8 8) u72 72),Z680,Z680⟩,⟨Z1518,(R Z5786 u36 36),Z1518,Z1518⟩,⟨(R u52 Z2649 52),Z6954,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3496⟩,⟨⟨Z807,Z5089,Z807,Z807⟩,⟨(R (R Z1735 u36 36) u38 38),Z6028,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2855 u103 103),Z7165,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3822⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4606,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u88 Z1132 88),Z5390,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z2291 37),Z6562,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3177,Z7560,Z3177,Z3177⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4797 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1391 91),Z5519,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2445,Z6836,Z2445,Z2445⟩,Z3302⟩,⟨⟨(R u74 Z709 74),(R (R Z4901 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1544,Z5839,Z1544,Z1544⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7024,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3596⟩,⟨⟨(R u65 Z859 65),Z5137,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6084,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7318,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3882⟩⟩,⟨⟨⟨Z183,Z4722,Z183,Z183⟩,⟨(R u88 Z1183 88),Z5420,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2345,Z6713,Z2345,Z2345⟩,⟨Z3205,Z7732,Z3205,Z3205⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4827 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z5648,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2511,Z6882,Z2511,Z2511⟩,Z3352⟩,⟨⟨Z750,(R Z5018 u36 36),Z750,Z750⟩,⟨(R u91 Z1580 91),Z5858,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2774 u38 38),Z7067,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3666⟩,⟨⟨Z929,Z5180,Z929,Z929⟩,⟨(R u37 Z1974 37),Z6148,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),Z7389,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4035 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4094,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,Z5190,Z934,Z934⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),Z6159,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u57 Z2952 57),Z7397,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z191,(R (R Z4735 u8 8) u72 72),Z191,Z191⟩,⟨(R u88 Z1231 88),Z5436,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2354 u38 38),Z6721,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3210,Z7760,Z3210,Z3210⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4836 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u21 Z1467 21),Z5674,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u121 Z2529 121),Z6890,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3372⟩,⟨⟨Z755,Z5026,Z755,Z755⟩,⟨(R u91 Z1591 91),Z5866,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2780,Z7077,Z2780,Z2780⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4226,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z1005 52),Z5315,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u74 Z2161 74),Z6328,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7450,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5472 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2382,Z6764,Z2382,Z2382⟩,Z3265⟩,⟨⟨Z660,(R (R (R Z4860 u8 8) u36 36) u72 72),Z660,Z660⟩,⟨Z1506,(R Z5755 u36 36),Z1506,Z1506⟩,⟨(R Z2588 u116 116),Z6932,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3449⟩,⟨⟨Z775,Z5072,Z775,Z775⟩,⟨(R u88 Z1647 88),Z5990,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2824,Z7127,Z2824,Z2824⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4538,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z5372,Z1095,Z1095⟩,⟨(R u44 Z2236 44),Z6516,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z3142 121),Z7521,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4784 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1379 91),Z5496,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2429 u103 103),Z6792,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3282⟩,⟨⟨Z691,(R (R Z4889 u8 8) u72 72),Z691,Z691⟩,⟨Z1525,Z5797,Z1525,Z1525⟩,⟨(R u52 Z2658 52),Z6986,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3524⟩,⟨⟨Z816,Z5096,Z816,Z816⟩,⟨(R (R Z1761 u97 97) u102 102),Z6042,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2861,Z7293,Z2861,Z2861⟩,Z3837⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4646,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1137 88),Z5404,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u101 Z2313 101),Z6656,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3193,Z7694,Z3193,Z3193⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4804 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1402 27),Z5578,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2463 104),Z6845,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3310⟩,⟨⟨(R u74 Z714 74),Z4946,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1549,Z5844,Z1549,Z1549⟩,⟨(R u101 Z2732 101),Z7030,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3615⟩,⟨⟨Z896,Z5160,Z896,Z896⟩,⟨(R u37 Z1880 37),Z6098,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2932 121),Z7351,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4130,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),Z5213,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2096 121),Z6168,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2975 121),Z7406,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4745 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1238 88),Z5451,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2359,Z6729,Z2359,Z2359⟩,⟨Z3234,Z7767,Z3234,Z3234⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4845 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1483,Z5700,Z1483,Z1483⟩,⟨(R u52 Z2553 52),Z6898,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3378⟩,⟨⟨Z760,Z5039,Z760,Z760⟩,⟨(R u91 Z1598 91),Z5872,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2790,Z7084,Z2790,Z2790⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4302,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1021 88),Z5321,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2170,Z6358,Z2170,Z2170⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7476,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4762 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1307,Z5478,Z1307,Z1307⟩,⟨Z2401,Z6773,Z2401,Z2401⟩,Z3269⟩,⟨⟨Z669,(R (R (R Z4865 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨Z1510,(R Z5771 u36 36),Z1510,Z1510⟩,⟨Z2592,Z6941,Z2592,Z2592⟩,Z3470⟩,⟨⟨Z789,Z5081,Z789,Z789⟩,⟨(R u88 Z1652 88),Z6010,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2832,Z7135,Z2832,Z2832⟩,Z3811⟩⟩,⟨⟨⟨Z88,(R Z4562 u36 36),Z88,Z88⟩,⟨(R u21 Z1103 21),(R Z5377 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6531,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3150 121),Z7529,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u74 Z492 74),(R (R Z4788 u8 8) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1383 91),Z5502,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2434 u103 103),Z6801,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3290⟩,⟨⟨Z701,(R (R Z4893 u8 8) u72 72),Z701,Z701⟩,⟨Z1533,Z5803,Z1533,Z1533⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6991,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3564⟩,⟨⟨(R Z825 u72 72),Z5100,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u99 Z1800 99),Z6058,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u104 Z2888 104),Z7302,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3868⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4667,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1146 u85 85),Z5410,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z2322 101),Z6688,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3198,Z7720,Z3198,Z3198⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4810 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),Z5594,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2470 104),Z6871,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3314⟩,⟨⟨Z721,Z4959,Z721,Z721⟩,⟨(R u27 Z1554 27),Z5851,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2748 u85 85),Z7053,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3635⟩,⟨⟨Z911,Z5172,Z911,Z911⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6112,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2936 121),Z7359,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4162,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z973 91),Z5219,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2117,Z6256,Z2117,Z2117⟩,⟨(R u121 Z2979 121),Z7434,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4750 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5461,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2368,Z6734,Z2368,Z2368⟩,⟨Z3251,Z7836,Z3251,Z3251⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4852 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),Z5735,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2560,Z6918,Z2560,Z2560⟩,Z3385⟩,⟨⟨Z765,Z5051,Z765,Z765⟩,⟨Z1622,Z5960,Z1622,Z1622⟩,⟨(R Z2803 u102 102),Z7092,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4342,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1032 88),Z5326,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z2219 u108 108),Z6390,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7481,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4766 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u74 Z1345 74),Z5485,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2407,Z6778,Z2407,Z2407⟩,Z3273⟩,⟨⟨Z674,(R (R Z4870 u8 8) u72 72),Z674,Z674⟩,⟨Z1514,(R Z5776 u36 36),Z1514,Z1514⟩,⟨(R u99 Z2639 99),Z6948,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3489⟩,⟨⟨(R Z802 u8 8),Z5085,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨Z2845,Z7161,Z2845,Z2845⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4583 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1113,(R Z5381 u36 36),Z1113,Z1113⟩,⟨Z2276,Z6557,Z2276,Z2276⟩,⟨Z3173,Z7555,Z3173,Z3173⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4794 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1388 91),Z5507,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2439,Z6829,Z2439,Z2439⟩,Z3298⟩,⟨⟨Z705,(R (R Z4898 u8 8) u72 72),Z705,Z705⟩,⟨Z1538,Z5812,Z1538,Z1538⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6999,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3589⟩,⟨⟨Z830,Z5131,Z830,Z830⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6078,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7309,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3879⟩⟩,⟨⟨⟨Z176,Z4710,Z176,Z176⟩,⟨(R u88 Z1180 88),Z5415,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2339,Z6706,Z2339,Z2339⟩,⟨Z3202,Z7726,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4820 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z5606,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 Z2481 104),Z6876,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3326⟩,⟨⟨Z733,Z4998,Z733,Z733⟩,⟨(R u27 Z1566 27),Z5855,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2764,Z7062,Z2764,Z2764⟩,Z3661⟩,⟨⟨Z920,Z5177,Z920,Z920⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z6131,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2940 121),Z7385,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4194,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z982 91),Z5294,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2148,Z6308,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7442,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4754 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u88 (R Z1252 u72 72) 88),(R Z5467 u36 36),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R Z2377 u102 102),Z6743,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3260,Z7846,Z3260,Z3260⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4856 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,Z5747,Z1502,Z1502⟩,⟨Z2584,Z6927,Z2584,Z2584⟩,Z3441⟩,⟨⟨Z771,(R Z5063 u36 36),Z771,Z771⟩,⟨(R u88 Z1641 88),Z5974,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2807,Z7122,Z2807,Z2807⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4410,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5353 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2229 44),Z6494,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3132 121),Z7512,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4780 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1353 74),Z5491,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2414,Z6787,Z2414,Z2414⟩,Z3277⟩,⟨⟨Z681,(R (R Z4885 u8 8) u72 72),Z681,Z681⟩,⟨Z1519,(R Z5787 u36 36),Z1519,Z1519⟩,⟨(R u52 Z2651 52),Z6956,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3517⟩,⟨⟨Z809,Z5090,Z809,Z809⟩,⟨(R Z1737 u38 38),Z6030,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2856 u103 103),Z7166,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4610,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1133 88),Z5397,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z2304 101),Z6564,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3178,Z7564,Z3178,Z3178⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4800 u8 8) u72 72),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u91 Z1392 91),Z5521,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2447 44),Z6837,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3303⟩,⟨⟨(R u74 Z710 74),(R (R Z4902 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1545,Z5840,Z1545,Z1545⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7025,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3602⟩,⟨⟨(R u65 Z866 65),Z5141,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u99 Z1848 99),Z6090,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7343,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3886⟩⟩,⟨⟨⟨Z187,Z4723,Z187,Z187⟩,⟨(R u88 Z1184 88),Z5428,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2348,Z6715,Z2348,Z2348⟩,⟨Z3206,Z7754,Z3206,Z3206⟩⟩,⟨⟨Z560,(R (R Z4831 u8 8) u72 72),Z560,Z560⟩,⟨Z1446,Z5649,Z1446,Z1446⟩,⟨(R u121 Z2516 121),Z6883,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3353⟩,⟨⟨Z751,(R Z5019 u36 36),Z751,Z751⟩,⟨(R u91 Z1584 91),Z5859,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2776 u38 38),Z7068,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3668⟩,⟨⟨Z930,Z5181,Z930,Z930⟩,⟨(R u104 Z2054 104),Z6151,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2944 121),Z7390,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4106,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z5191,Z935,Z935⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6160,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u57 Z2955 57),Z7400,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4738 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1232 88),Z5441,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2355 u38 38),Z6725,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3211,Z7761,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4838 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1470,Z5688,Z1470,Z1470⟩,⟨(R u121 Z2532 121),Z6891,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3373⟩,⟨⟨Z757,Z5027,Z757,Z757⟩,⟨(R u91 Z1592 91),Z5869,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2781,Z7079,Z2781,Z2781⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4250,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z1009 52),(R Z5317 u36 36),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u74 Z2162 74),Z6342,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7451,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4759 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5473,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,Z6765,Z2388,Z2388⟩,Z3266⟩,⟨⟨Z665,(R (R (R Z4861 u8 8) u36 36) u72 72),Z665,Z665⟩,⟨Z1507,(R Z5758 u36 36),Z1507,Z1507⟩,⟨(R Z2589 u116 116),Z6935,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3454⟩,⟨⟨Z776,Z5076,Z776,Z776⟩,⟨Z1648,Z5992,Z1648,Z1648⟩,⟨Z2827,Z7131,Z2827,Z2827⟩,Z3794⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4542,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1100 21),(R Z5373 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2239 44),Z6526,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3143 121),Z7525,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4785 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1380 91),Z5497,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2430 u103 103),Z6795,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3283⟩,⟨⟨(R Z692 u10 10),(R (R Z4890 u8 8) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1527,Z5798,Z1527,Z1527⟩,⟨(R u52 Z2660 52),Z6987,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3525⟩,⟨⟨Z819,Z5097,Z819,Z819⟩,⟨(R Z1762 u97 97),Z6044,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u52 Z2864 52),Z7296,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4659,Z141,Z141⟩,⟨Z1139,Z5405,Z1139,Z1139⟩,⟨(R u101 Z2316 101),Z6666,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3194,Z7695,Z3194,Z3194⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4806 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1403 27),Z5580,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2464,Z6846,Z2464,Z2464⟩,Z3311⟩,⟨⟨(R u74 Z715 74),Z4949,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1550,Z5845,Z1550,Z1550⟩,⟨(R u101 Z2734 101),Z7034,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3620⟩,⟨⟨Z898,Z5162,Z898,Z898⟩,⟨(R u37 Z1882 37),Z6100,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2933 121),Z7352,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z3935 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4142,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z5214,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2102 121),Z6234,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2976 121),Z7408,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4747 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1240 88),Z5452,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2361,Z6730,Z2361,Z2361⟩,⟨Z3239,Z7768,Z3239,Z3239⟩⟩,⟨⟨Z618,(R (R Z4846 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1494 u85 85),Z5703,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2554 52),Z6899,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3380⟩,⟨⟨Z761,Z5042,Z761,Z761⟩,⟨Z1606,Z5954,Z1606,Z1606⟩,⟨Z2797,Z7085,Z2797,Z2797⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4318,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1026 88),Z5322,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u44 Z2171 44),Z6362,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7477,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z343,(R (R Z4763 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1330 u10 10),Z5480,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2403,Z6774,Z2403,Z2403⟩,Z3270⟩,⟨⟨Z670,(R (R (R Z4866 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨Z1511,(R Z5772 u36 36),Z1511,Z1511⟩,⟨(R Z2593 u116 116),Z6943,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3472⟩,⟨⟨Z796,Z5082,Z796,Z796⟩,⟨Z1655,Z6012,Z1655,Z1655⟩,⟨Z2834,Z7136,Z2834,Z2834⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4574 u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1104 21),(R Z5378 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6532,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨Z3155,Z7530,Z3155,Z3155⟩⟩,⟨⟨(R u74 Z495 74),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1384 91),Z5503,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,Z6803,Z2435,Z2435⟩,Z3292⟩,⟨⟨(R u74 Z702 74),(R (R Z4894 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1535,Z5805,Z1535,Z1535⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6995,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3572⟩,⟨⟨(R Z827 u72 72),Z5115,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u99 Z1801 99),Z6060,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u88 Z2889 88),Z7304,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4670,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1148,Z5411,Z1148,Z1148⟩,⟨Z2325,Z6701,Z2325,Z2325⟩,⟨Z3199,Z7721,Z3199,Z3199⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4811 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z5596,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2471,Z6872,Z2471,Z2471⟩,Z3315⟩,⟨⟨Z724,Z4963,Z724,Z724⟩,⟨(R u27 Z1559 27),Z5852,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2753,Z7054,Z2753,Z2753⟩,Z3637⟩,⟨⟨Z913,Z5173,Z913,Z913⟩,⟨(R u101 Z1901 101),Z6126,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2937 121),Z7360,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4178,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z977 91),Z5221,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u44 Z2118 44),Z6284,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2980 121),Z7438,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4751 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1249 88),Z5462,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2371,Z6737,Z2371,Z2371⟩,⟨Z3257,Z7840,Z3257,Z3257⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4853 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z5736,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2573,Z6921,Z2573,Z2573⟩,Z3386⟩,⟨⟨Z766,Z5053,Z766,Z766⟩,⟨(R Z1628 u24 24),Z5966,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2804 u102 102),Z7093,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4358,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1039 u116 116),(R Z5330 u36 36),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 Z2224 44),Z6392,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z3106 57),Z7486,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4769 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u74 Z1347 74),Z5487,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2409,Z6779,Z2409,Z2409⟩,Z3274⟩,⟨⟨Z675,(R (R Z4874 u8 8) u72 72),Z675,Z675⟩,⟨Z1515,(R Z5780 u36 36),Z1515,Z1515⟩,⟨(R Z2642 u116 116),Z6949,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3491⟩,⟨⟨(R Z803 u8 8),Z5086,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6024,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2850,Z7162,Z2850,Z2850⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4587 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5382,Z1114,Z1114⟩,⟨(R u37 Z2278 37),Z6558,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3174,Z7556,Z3174,Z3174⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4795 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1389 91),Z5508,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2441 44),Z6833,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3299⟩,⟨⟨Z707,(R (R Z4899 u8 8) u72 72),Z707,Z707⟩,⟨Z1539,Z5820,Z1539,Z1539⟩,⟨Z2700,Z7000,Z2700,Z2700⟩,Z3591⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5132,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6080,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u104 Z2899 104),Z7310,(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3880⟩⟩,⟨⟨⟨Z181,Z4714,Z181,Z181⟩,⟨(R u88 Z1181 88),Z5416,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2341,Z6708,Z2341,Z2341⟩,⟨Z3203,Z7730,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4823 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),Z5636,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2484 u108 108),Z6877,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3341⟩,⟨⟨Z739,Z5003,Z739,Z739⟩,⟨(R u27 Z1570 27),Z5856,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2768,Z7063,Z2768,Z2768⟩,Z3663⟩,⟨⟨Z924,Z5178,Z924,Z924⟩,⟨(R u37 Z1972 37),Z6132,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),Z7386,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4018 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z5295,Z985,Z985⟩,⟨(R u74 Z2150 74),Z6310,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7443,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4755 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u88 (R Z1253 u72 72) 88),(R Z5468 u36 36),(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R Z2379 u102 102),Z6745,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3262,Z7847,Z3262,Z3262⟩⟩,⟨⟨Z647,(R (R Z4857 u8 8) u72 72),Z647,Z647⟩,⟨Z1503,Z5748,Z1503,Z1503⟩,⟨Z2585,Z6929,Z2585,Z2585⟩,Z3443⟩,⟨⟨Z772,Z5065,Z772,Z772⟩,⟨(R u88 Z1643 88),Z5976,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2810,Z7123,Z2810,Z2810⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4502,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5361,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2230 44),Z6496,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3136 121),Z7516,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4781 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1355,Z5492,Z1355,Z1355⟩,⟨Z2415,Z6788,Z2415,Z2415⟩,Z3279⟩,⟨⟨Z685,(R (R Z4886 u8 8) u72 72),Z685,Z685⟩,⟨Z1520,Z5789,Z1520,Z1520⟩,⟨(R u52 Z2652 52),Z6957,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3519⟩,⟨⟨Z810,Z5091,Z810,Z810⟩,⟨Z1752,Z6032,Z1752,Z1752⟩,⟨(R Z2857 u103 103),Z7170,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1134 88),Z5400,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z2307 101),Z6566,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3181,Z7565,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z504 74),(R (R Z4801 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1393 91),Z5530,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2448 44),Z6838,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3305⟩,⟨⟨Z711,(R (R Z4903 u8 8) u72 72),Z711,Z711⟩,⟨Z1546,Z5841,Z1546,Z1546⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7026,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3603⟩,⟨⟨(R u65 Z872 65),(R Z5152 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6092,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u57 Z2929 57),Z7347,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3887⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4726,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1200 u85 85),Z5430,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2350 u38 38),Z6716,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3207,Z7756,Z3207,Z3207⟩⟩,⟨⟨Z565,(R (R Z4832 u8 8) u72 72),Z565,Z565⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨(R u121 Z2519 121),Z6885,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3355⟩,⟨⟨Z752,Z5021,Z752,Z752⟩,⟨(R u91 Z1585 91),Z5860,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2777 u38 38),Z7071,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3670⟩,⟨⟨Z931,Z5183,Z931,Z931⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z6152,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 Z2945 121),Z7391,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4042 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31640 ok31640)
